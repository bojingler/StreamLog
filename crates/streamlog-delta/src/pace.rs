//! What work costs on a device, and on which of several devices it would be finished first:
//! how the composite device `xpu` places batches and the rounds of `ext(p)`.
//!
//! A GPU asks a price for every launch, whatever it computes, and then takes little for each
//! row; the cores ask nothing and take more for each row. So one number per device, a speed,
//! says nothing: which of two devices is faster depends on the rows. A [`Pace`] is a curve,
//! the seconds a device took at a few sizes, with straight lines between them: each line a
//! fixed part and a part per row.
//!
//! **Corrected by real work.** What was measured once is not what the work of a program
//! takes. A pace that learns ([`Pace::learning`]) compares the time of each piece of work with
//! what it expected, for sizes of about the same magnitude, and multiplies what it expects by
//! the median of the last ratios. The machine is busy with other things too, so a single time
//! says little: the median of five does not move for one that is far off, and below three
//! nothing changes. A device that was passed over [`FORGET`] times in a row because of what
//! was seen on it is looked at as at the beginning: it may have been slow for a while only.
//!
//! **What is in flight.** Work that is started while other work is on the same device waits
//! for some of it. How much, the pace learns in the same way: nothing at first (batches spend
//! most of their time on the threads that asked), up to all of it.
//!
//! **Trials.** The products of dense matrices need no measuring beforehand: they come in many pieces of
//! about one size, and each device can be tried with one of them ([`Trials`]).
//!
//! Placement never changes a result: every device computes the same rows. What depends on
//! times here is where work is done, and nothing else.

use std::collections::BTreeMap;
use std::sync::{Mutex, MutexGuard, PoisonError};
use std::time::Instant;

/// The work of a batch or of a round, in rows.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct Work {
    /// The rows that are gathered and sorted: those that a batch is expected to find, or those
    /// that the rules of a round derive.
    pub rows: usize,
    /// The rows that are looked at besides, and are expected not to fit.
    pub looked_at: usize,
}

impl Work {
    pub fn rows(rows: usize) -> Work {
        Work { rows, looked_at: 0 }
    }

    /// The class of sizes it belongs to: a factor of four in the rows.
    fn class(self) -> usize {
        (self.rows.saturating_add(self.looked_at / 16).max(1).ilog2() / 2).min(CLASSES as u32 - 1) as usize
    }
}

const CLASSES: usize = 16;
/// The last observations that count, and how many there must be.
const SEEN: usize = 5;
const ENOUGH: usize = 3;
/// How often a device is passed over before what was seen on it is forgotten.
pub const FORGET: usize = 64;

/// The last observations of one quantity.
#[derive(Clone, Copy, Debug, Default)]
struct Last {
    values: [f64; SEEN],
    count: usize,
    passed: usize,
}

impl Last {
    fn see(&mut self, value: f64) {
        self.values[self.count % SEEN] = value;
        self.count += 1;
        self.passed = 0;
    }

    /// The median (of four, the lower one of the two in the middle), if there are enough.
    fn median(&self) -> Option<f64> {
        let count = self.count.min(SEEN);
        let mut values = self.values;
        values[..count].sort_by(f64::total_cmp);
        (count >= ENOUGH).then(|| values[(count - 1) / 2])
    }

    fn pass(&mut self) {
        self.passed += 1;
        if self.passed >= FORGET {
            *self = Last::default();
        }
    }
}

#[derive(Debug, Default)]
struct State {
    /// The seconds that what is in flight was expected to take, how much of it there is, and
    /// how often work was started.
    busy: f64,
    in_flight: usize,
    started: usize,
    /// Per class of sizes, what work took alone on the device, by what was expected.
    ratios: [Last; CLASSES],
    /// How much of what was in flight a piece of work waited for: from 0 to 1.
    share: Last,
    /// The device failed. It gets no more work.
    failed: bool,
}

/// What work costs on a device (see the module documentation).
#[derive(Debug)]
pub struct Pace {
    /// Rows and seconds, both ascending; two points at least.
    curve: Vec<(f64, f64)>,
    /// Seconds per row that is only looked at.
    look: f64,
    /// Seconds per element that is brought to the device or fetched from it.
    carry: f64,
    learns: bool,
    state: Mutex<State>,
}

impl Pace {
    /// A device that took these seconds for these numbers of rows: two sizes at least. A larger
    /// size that took less time than a smaller one is taken to need as much as that one.
    pub fn measured(points: &[(usize, f64)]) -> Pace {
        let mut points: Vec<(f64, f64)> = points.iter().map(|(rows, s)| (*rows as f64, *s)).collect();
        points.sort_by(|a, b| a.0.total_cmp(&b.0));
        points.dedup_by(|a, b| a.0 == b.0);
        assert!(points.len() >= 2, "a line needs two sizes");
        for i in 1..points.len() {
            points[i].1 = points[i].1.max(points[i - 1].1);
        }
        Pace { curve: points, look: 0.0, carry: 0.0, learns: false, state: Mutex::default() }
    }

    /// A device without a fixed part that does `speed` rows in a second: for a choice by speeds
    /// alone. A speed that is not a positive number counts as the smallest one.
    pub fn of_speed(speed: f64) -> Pace {
        let speed = if speed.is_finite() && speed > 0.0 { speed } else { f64::MIN_POSITIVE };
        Pace::measured(&[(0, 0.0), (1, 1.0 / speed)])
    }

    /// The same device, which takes `seconds` for every row that it only looks at.
    pub fn looking(self, seconds: f64) -> Pace {
        Pace { look: seconds.max(0.0), ..self }
    }

    /// The same device, to or from which an element takes `seconds`.
    pub fn carrying(self, seconds: f64) -> Pace {
        Pace { carry: seconds.max(0.0), ..self }
    }

    /// The same device, whose times are corrected by those of its work.
    pub fn learning(self) -> Pace {
        Pace { learns: true, ..self }
    }

    fn state(&self) -> MutexGuard<'_, State> {
        self.state.lock().unwrap_or_else(PoisonError::into_inner)
    }

    /// The seconds on the curve: on the line through the two sizes around the rows, or through
    /// the two nearest ones beyond the ends.
    fn on_curve(&self, work: Work) -> f64 {
        let rows = work.rows as f64;
        let above = self.curve.partition_point(|(r, _)| *r < rows).clamp(1, self.curve.len() - 1);
        let ((r0, s0), (r1, s1)) = (self.curve[above - 1], self.curve[above]);
        (s0 + (rows - r0) * ((s1 - s0) / (r1 - r0))).max(0.0) + work.looked_at as f64 * self.look
    }

    fn expected(&self, state: &State, work: Work) -> f64 {
        if state.failed {
            return f64::INFINITY;
        }
        self.on_curve(work) * state.ratios[work.class()].median().unwrap_or(1.0)
    }

    /// The seconds that the work takes if nothing else is in flight.
    pub fn alone(&self, work: Work) -> f64 {
        self.expected(&self.state(), work)
    }

    /// The seconds after which the work would be finished if it were started now, with work of
    /// `ahead` seconds to be started before it.
    pub fn finish(&self, work: Work, ahead: f64) -> f64 {
        let state = self.state();
        let share = state.share.median().unwrap_or(if self.learns { 0.0 } else { 1.0 });
        self.expected(&state, work) + share * (state.busy + ahead)
    }

    /// The seconds that `elements` take to the device or from it.
    pub fn carries(&self, elements: usize) -> f64 {
        self.carry * elements as f64
    }

    /// Notes that work was given to another device.
    pub fn pass(&self, work: Work) {
        let mut state = self.state();
        state.ratios[work.class()].pass();
        state.share.pass();
    }

    /// The device failed at its work: it would never finish more of it.
    pub fn fail(&self) {
        self.state().failed = true;
    }

    /// Work that is started now, and is in flight until the [`Flight`] ends.
    pub fn start(&self, work: Work) -> Flight<'_> {
        let mut state = self.state();
        let expected = self.expected(&state, work);
        let expected = if expected.is_finite() { expected } else { 0.0 };
        let flight = Flight {
            pace: self,
            since: Instant::now(),
            expected,
            before: state.busy,
            alone: state.in_flight == 0,
            started: state.started + 1,
        };
        state.busy += expected;
        state.in_flight += 1;
        state.started += 1;
        flight
    }

    /// Notes that `work` took `seconds`: alone on the device, or with work of `before` seconds
    /// in flight when it began.
    fn observe(&self, state: &mut State, work: Work, seconds: f64, before: Option<f64>) {
        if !self.learns {
            return;
        }
        match before {
            None => {
                let expected = self.on_curve(work);
                if expected > 0.0 {
                    state.ratios[work.class()].see(seconds / expected);
                }
            }
            Some(before) if before > 0.0 => {
                let waited = seconds - self.expected(state, work);
                state.share.see((waited / before).clamp(0.0, 1.0));
            }
            Some(_) => {}
        }
    }
}

/// Work in flight on a device, until this value is dropped, also by a panic.
#[derive(Debug)]
pub struct Flight<'a> {
    pace: &'a Pace,
    since: Instant,
    expected: f64,
    /// The seconds that were in flight when it began, and whether nothing was.
    before: f64,
    alone: bool,
    /// The number of the pieces of work started so far, this one included.
    started: usize,
}

impl Flight<'_> {
    /// The work is done, and was as large as `work` says.
    pub fn done(self, work: Work) {
        let seconds = self.since.elapsed().as_secs_f64();
        let mut state = self.pace.state();
        if !self.alone {
            self.pace.observe(&mut state, work, seconds, Some(self.before));
        } else if state.started == self.started {
            // Nothing came after it either: the time is its own.
            self.pace.observe(&mut state, work, seconds, None);
        }
    }
}

impl Drop for Flight<'_> {
    fn drop(&mut self) {
        let mut state = self.pace.state();
        state.in_flight -= 1;
        state.busy = if state.in_flight == 0 { 0.0 } else { (state.busy - self.expected).max(0.0) };
    }
}

/// The first of the least of some seconds; 0 if there are none.
pub fn soonest(seconds: impl IntoIterator<Item = f64>) -> usize {
    let least =
        seconds.into_iter().enumerate().fold((0, f64::INFINITY), |a, b| if b.1 < a.1 { b } else { a });
    least.0
}

/// The devices that a component of `ext(p)` visits. How large its rounds become is not known
/// before they are computed, the closure of 6,500 rows may have five million, so a component
/// begins where its first round is cheap and goes on elsewhere once that pays.
///
/// To move costs time too: what the component holds is fetched from one device and brought to
/// the other. So the journey keeps account of what each other device would have saved since
/// the last move, and moves when that, with what the next round would save if it were as large
/// as the last one, is more than the move costs. Whatever the rounds to come are, then, not
/// much more is lost than a move costs, by staying too long or by moving in vain.
#[derive(Debug)]
pub struct Journey<'a> {
    paces: Vec<&'a Pace>,
    at: usize,
    owed: Vec<f64>,
    flight: Option<Flight<'a>>,
}

impl<'a> Journey<'a> {
    /// A component that begins on device `at`, with a first round of about `rows` rows.
    pub fn new(paces: Vec<&'a Pace>, at: usize, rows: usize) -> Journey<'a> {
        let owed = vec![0.0; paces.len()];
        let mut journey = Journey { paces, at, owed, flight: None };
        journey.fly(at, rows);
        journey
    }

    fn fly(&mut self, at: usize, rows: usize) {
        self.at = at;
        self.flight = None;
        if self.paces.len() > 1 {
            self.flight = Some(self.paces[at].start(Work::rows(rows)));
        }
    }

    /// Where it is.
    pub fn at(&self) -> usize {
        self.at
    }

    /// A round of `rows` rows is over, and the component holds `held` elements: where it goes
    /// on, and there its next round is in flight from now on.
    pub fn next(&mut self, rows: usize, held: usize) -> usize {
        let work = Work::rows(rows);
        if let Some(flight) = self.flight.take() {
            flight.done(work);
        }
        if self.paces.len() == 1 {
            return self.at;
        }
        let here = self.paces[self.at].finish(work, 0.0);
        let (mut to, mut most) = (self.at, 0.0);
        for (j, pace) in self.paces.iter().enumerate().filter(|(j, _)| *j != self.at) {
            let saving = here - pace.finish(work, 0.0);
            self.owed[j] = (self.owed[j] + saving).max(0.0);
            let move_costs = self.paces[self.at].carries(held) + pace.carries(held);
            let gain = self.owed[j] + saving - move_costs;
            if saving > 0.0 && gain > most {
                (to, most) = (j, gain);
            }
        }
        for (_, pace) in self.paces.iter().enumerate().filter(|(j, _)| *j != to) {
            pace.pass(work);
        }
        if to != self.at {
            self.owed.fill(0.0);
        }
        self.fly(to, rows);
        to
    }
}

/// How much of the time goes into trials at most: a device is tried again when others have worked this
/// many times as long as it is expected to take.
const TRY: f64 = 32.0;
/// The last times of a device that count. The least of them does, so one that the machine disturbed
/// does not.
const KEPT: usize = 3;

/// What is known of one device for pieces of one class.
#[derive(Clone, Debug, Default)]
struct Trial {
    /// The last seconds by the work they took.
    last: [f64; KEPT],
    count: usize,
    /// How long others worked on this class since the device last did.
    elsewhere: f64,
    /// The device does not take pieces of this class.
    refused: bool,
}

impl Trial {
    fn expected(&self, offer: Offer) -> f64 {
        let last = &self.last[..self.count.min(KEPT)];
        if last.is_empty() {
            return offer.opening;
        }
        last.iter().fold(f64::INFINITY, |least, rate| least.min(*rate)) * offer.work
    }
}

/// What a piece of work would be to a device.
#[derive(Clone, Copy, Debug)]
pub struct Offer {
    /// How much work it is there, in a measure of the device's own.
    pub work: f64,
    /// The seconds that the first piece is expected to cost, before anything is known.
    pub opening: f64,
}

/// Which of several devices takes a piece of work that comes in many pieces of about one size: the one
/// on which such pieces took the least time. Nothing is measured beforehand: the first device of the
/// list begins, and each other one is tried with a piece when the time spent so far is worth it, and
/// again from time to time. So a wrong guess costs one piece, and trials cost about one part in
/// [`TRY`] for each device that is slower.
#[derive(Debug, Default)]
pub struct Trials {
    classes: Mutex<BTreeMap<u32, Vec<Trial>>>,
}

impl Trials {
    pub const fn new() -> Trials {
        Trials { classes: Mutex::new(BTreeMap::new()) }
    }

    /// Calls `f` with what is known of `devices` devices for a class.
    fn with<R>(&self, class: u32, devices: usize, f: impl FnOnce(&mut [Trial]) -> R) -> R {
        let mut classes = self.classes.lock().unwrap_or_else(PoisonError::into_inner);
        let trials = classes.entry(class).or_default();
        trials.resize(devices.max(trials.len()), Trial::default());
        f(trials)
    }

    /// The device for the next piece of a class, by what the piece would be to each; `takes` is asked
    /// before a device is tried for the first time. `None` if no device takes it.
    pub fn choose(&self, class: u32, offers: &[Offer], takes: impl Fn(usize) -> bool) -> Option<usize> {
        loop {
            let (chosen, tried) = self.with(class, offers.len(), |trials| Trials::next(trials, offers))?;
            // Outside the lock: to answer may take long.
            if tried || takes(chosen) {
                return Some(chosen);
            }
            self.with(class, offers.len(), |trials| trials[chosen].refused = true);
        }
    }

    /// The device that is due for a trial, or else the best one known, or else the first to begin
    /// with; and whether it has been tried.
    fn next(trials: &[Trial], offers: &[Offer]) -> Option<(usize, bool)> {
        let least = |of: &dyn Fn(&Trial, f64) -> bool| {
            let open = trials.iter().zip(offers).enumerate().filter(|(_, (t, _))| !t.refused);
            let expected = open.map(|(i, (t, offer))| (i, t, t.expected(*offer)));
            let fold = |a: Option<(usize, f64)>, (i, _, s): (usize, &Trial, f64)| match a {
                Some((_, least)) if least <= s => a,
                _ => Some((i, s)),
            };
            expected.filter(|(_, t, s)| of(t, *s)).fold(None, fold).map(|(i, _)| i)
        };
        let best = least(&|t, _| t.count > 0);
        let due = least(&|t, s| best.is_some() && t.elsewhere > TRY * s);
        let chosen = due.or(best).or_else(|| least(&|_, _| true))?;
        Some((chosen, trials[chosen].count > 0))
    }

    /// Notes that a piece took `seconds` on the device `chosen`, for which it was `work`.
    pub fn took(&self, class: u32, devices: usize, chosen: usize, work: f64, seconds: f64) {
        self.with(class, devices, |trials| {
            for trial in trials.iter_mut() {
                trial.elsewhere += seconds;
            }
            let trial = &mut trials[chosen];
            trial.last[trial.count % KEPT] = seconds / work.max(1.0);
            trial.count += 1;
            trial.elsewhere = 0.0;
        });
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// `rounds` pieces of a class on devices that take these seconds, each a piece of one unit; how
    /// many each device got.
    fn pieces(trials: &Trials, rounds: usize, seconds: &[f64], opening: f64) -> Vec<usize> {
        let mut got = vec![0; seconds.len()];
        for _ in 0..rounds {
            let offers = vec![Offer { work: 1.0, opening }; seconds.len()];
            let chosen = trials.choose(7, &offers, |_| true).unwrap();
            trials.took(7, seconds.len(), chosen, 1.0, seconds[chosen]);
            got[chosen] += 1;
        }
        got
    }

    #[test]
    fn the_fastest_device_gets_the_work_and_the_others_a_trial_now_and_then() {
        // The second one is found after the first has worked for 32 openings.
        let trials = Trials::new();
        assert_eq!(pieces(&trials, 4, &[1.0, 0.5, 4.0], 0.125), [4, 0, 0]);
        assert_eq!(pieces(&trials, 1, &[1.0, 0.5, 4.0], 0.125), [1, 0, 0]);
        assert_eq!(
            pieces(&trials, 3, &[1.0, 0.5, 4.0], 0.125),
            [0, 2, 1],
            "both are tried, and the best goes on"
        );
        let got = pieces(&trials, 1000, &[1.0, 0.5, 4.0], 0.125);
        // 500 s of work are worth 15 trials of a second and 3 of four seconds.
        assert!((12..=16).contains(&got[0]) && (3..=4).contains(&got[2]), "{got:?}");
        // The best one becomes slow: the first is the best then.
        let got = pieces(&trials, 1000, &[1.0, 9.0, 4.0], 0.125);
        assert!(got[1] <= 10 && got[0] > 950, "{got:?}");
        // Another class knows nothing of this one.
        let offers = [Offer { work: 1.0, opening: 0.0 }; 3];
        assert_eq!(trials.choose(8, &offers, |_| true), Some(0));
    }

    #[test]
    fn a_device_is_asked_once_whether_it_takes_a_class_and_one_time_far_off_does_not_count() {
        let trials = Trials::new();
        let asked = std::cell::Cell::new([0; 3]);
        let takes = |i: usize| {
            let mut a = asked.get();
            a[i] += 1;
            asked.set(a);
            i == 1
        };
        let offers = [Offer { work: 2.0, opening: 0.0 }; 3];
        for seconds in [1.0, 1.0, 1.0, 50.0, 1.0] {
            assert_eq!(trials.choose(1, &offers, takes), Some(1));
            trials.took(1, 3, 1, 2.0, seconds);
        }
        assert_eq!(asked.get(), [1, 1, 1]);
        // Twice the work is expected to take twice as long: a second a unit was the least of the last.
        let double = Offer { work: 4.0, opening: 0.0 };
        assert_eq!(trials.with(1, 3, |t| t[1].expected(double)), 2.0);
        assert_eq!(Trials::new().choose(1, &offers, |_| false), None);
        assert_eq!(Trials::new().choose(1, &[], |_| true), None);
    }

    /// Work alone on the device that took `seconds`.
    fn took(pace: &Pace, work: Work, seconds: f64) {
        pace.observe(&mut pace.state(), work, seconds, None);
    }

    fn near(a: f64, b: f64) -> bool {
        (a - b).abs() < 1e-9 * a.abs().max(b.abs()).max(1.0)
    }

    #[test]
    fn a_curve_has_a_fixed_part_and_a_part_per_row() {
        // 2 s and 0.01 s a row up to 1,000 rows, then 0.001 s a row.
        let pace = Pace::measured(&[(1000, 12.0), (100, 3.0), (11_000, 22.0)]).looking(0.5);
        let at = |rows| pace.finish(Work::rows(rows), 0.0);
        assert!(near(at(0), 2.0) && near(at(100), 3.0) && near(at(500), 7.0) && near(at(1000), 12.0));
        assert!(near(at(2000), 13.0) && near(at(11_000), 22.0) && near(at(21_000), 32.0));
        assert!(near(pace.finish(Work { rows: 100, looked_at: 4 }, 0.0), 5.0));
        // A larger size that took less time, by an outlier: never a line that falls.
        let pace = Pace::measured(&[(10, 5.0), (20, 3.0)]);
        assert!(near(pace.finish(Work::rows(1_000_000), 0.0), 5.0));
        // A line that would cross zero.
        let pace = Pace::measured(&[(10, 1.0), (20, 20.0)]);
        assert_eq!(pace.finish(Work::rows(0), 0.0), 0.0);
        assert!(Pace::of_speed(f64::NAN).finish(Work::rows(1), 0.0) > 1e300);
    }

    #[test]
    fn one_time_far_off_changes_nothing_and_a_median_does() {
        let line = [(0, 1.0), (1000, 2.0)];
        let pace = Pace::measured(&line).learning();
        let at = |rows| pace.finish(Work::rows(rows), 0.0);
        let work = Work::rows(1000);
        took(&pace, work, 200.0);
        assert!(near(at(1000), 2.0), "one time");
        took(&pace, work, 6.0);
        assert!(near(at(1000), 2.0), "two times");
        took(&pace, work, 6.0);
        assert!(near(at(1000), 6.0), "the median of three, not the 200 s");
        assert!(near(at(10), 1.01), "work of another magnitude");
        // Five count: the median moves once three of them are others.
        for _ in 0..4 {
            took(&pace, work, 2.0);
        }
        assert!(near(at(1000), 2.0));
        took(&pace, work, 90.0);
        assert!(near(at(1000), 2.0), "the last one is far off");
        // Passed over often enough, it is what was measured.
        for _ in 0..3 {
            took(&pace, work, 40.0);
        }
        (1..FORGET).for_each(|_| pace.pass(work));
        assert!(near(at(1000), 40.0));
        pace.pass(work);
        assert!(near(at(1000), 2.0));
        // Without `learning`, times change nothing.
        let fixed = Pace::measured(&line);
        (0..5).for_each(|_| took(&fixed, work, 40.0));
        assert!(near(fixed.finish(work, 0.0), 2.0));
    }

    #[test]
    fn what_is_in_flight_counts_as_much_as_was_waited_for_it() {
        let pace = Pace::measured(&[(0, 1.0), (1000, 2.0)]).learning();
        let work = Work::rows(1000);
        let first = pace.start(work);
        assert!(near(pace.finish(work, 0.0), 2.0), "nothing is known: as if alone");
        let second = pace.start(work);
        for _ in 0..ENOUGH {
            pace.observe(&mut pace.state(), work, 4.0, Some(4.0));
        }
        assert!(near(pace.finish(work, 0.0), 2.0 + 0.5 * 4.0), "half of the four seconds in flight");
        drop(first);
        assert!(near(pace.finish(work, 0.0), 2.0 + 0.5 * 2.0));
        drop(second);
        assert!(near(pace.finish(work, 0.0), 2.0));
        // By speeds alone everything in flight, and everything ahead, counts whole.
        let fixed = Pace::of_speed(0.5);
        let _flight = fixed.start(Work::rows(3));
        assert!(near(fixed.finish(Work::rows(1), 4.0), 2.0 + 6.0 + 4.0));
    }

    #[test]
    fn only_work_that_was_alone_says_what_work_takes() {
        let pace = Pace::measured(&[(0, 0.0), (1000, 1e-9)]).learning();
        let work = Work::rows(1000);
        for _ in 0..SEEN {
            let first = pace.start(work);
            let second = pace.start(work);
            first.done(work);
            second.done(work);
        }
        assert_eq!(pace.state().ratios[work.class()].count, 0, "something came after it");
        assert_eq!(pace.state().share.count, SEEN);
        (0..SEEN).for_each(|_| pace.start(work).done(work));
        assert_eq!(pace.state().ratios[work.class()].count, SEEN);
        assert_eq!(pace.state().in_flight, 0);
        assert_eq!(pace.state().busy, 0.0);
        drop(pace.start(work));
        assert_eq!(pace.state().ratios[work.class()].count, SEEN, "dropped, not done");
    }

    #[test]
    fn work_goes_where_it_would_be_finished_first() {
        let speeds = [Pace::of_speed(1.0), Pace::of_speed(1.0), Pace::of_speed(0.1)];
        let to = |rows: usize, ahead: [f64; 3]| {
            soonest(speeds.iter().zip(ahead).map(|(p, a)| p.finish(Work::rows(rows), a)))
        };
        assert_eq!(to(1, [0.0, 0.0, 0.0]), 0, "the first of equals");
        assert_eq!(to(1, [1.0, 0.0, 0.0]), 1);
        assert_eq!(to(1, [9.0, 9.0, 0.0]), 0, "10 against 10");
        assert_eq!(to(1, [10.0, 10.0, 0.0]), 2, "11 against 10");
        // A device with a fixed part gets the large work, and none once it has failed.
        let (cores, gpu) =
            (Pace::measured(&[(0, 0.0), (1000, 1.0)]), Pace::measured(&[(0, 5.0), (1000, 5.0)]));
        let to = |rows| soonest([&cores, &gpu].map(|p| p.finish(Work::rows(rows), 0.0)));
        assert_eq!((to(0), to(5000), to(5001)), (0, 0, 1));
        gpu.fail();
        assert_eq!(to(1 << 40), 0);
    }

    #[test]
    fn a_component_moves_once_that_pays() {
        // Even at 5,000 rows: at 10,000 the second device saves 5 s, at none it loses 5 s.
        let paces = |carry: f64| {
            [
                Pace::measured(&[(0, 0.0), (1000, 1.0)]).carrying(carry),
                Pace::measured(&[(0, 5.0), (1000, 5.0)]).carrying(carry),
            ]
        };
        let steps = |carry: f64, rounds: &[usize]| -> Vec<usize> {
            let paces = paces(carry);
            let mut journey = Journey::new(paces.iter().collect(), 0, 1);
            rounds.iter().map(|rows| journey.next(*rows, 1)).collect()
        };
        assert_eq!(steps(0.0, &[10, 4999, 5001, 9000, 10]), [0, 0, 1, 1, 0]);
        // A move costs 11 s. The first round of 10,000 rows owes 5 s and promises 5 s, the
        // second owes 10 s and promises 5 s.
        assert_eq!(steps(5.5, &[10_000, 10_000, 10_000]), [0, 1, 1]);
        // Back when the small rounds have lost as much; a large one between them pays it back.
        assert_eq!(steps(5.5, &[10_000, 10_000, 0, 0, 0]), [0, 1, 1, 0, 0]);
        assert_eq!(steps(5.5, &[10_000, 10_000, 0, 15_000, 0, 0]), [0, 1, 1, 1, 1, 0]);
        // Each move has to pay for itself: what was owed before the last one is settled.
        assert_eq!(steps(5.5, &[10_000, 10_000, 0, 0, 10_000, 10_000]), [0, 1, 1, 0, 0, 1]);
        // A round that saves nothing does not move the component, whatever is owed.
        assert_eq!(steps(5.5, &[10_000, 5000, 5000]), [0, 0, 0]);

        // One device: nowhere to go, and nothing to keep account of.
        let alone = Pace::of_speed(1.0);
        let mut journey = Journey::new(vec![&alone], 0, 1);
        assert_eq!((journey.next(1 << 40, 1), alone.state().started), (0, 0));
        // A failed device is not visited.
        let paces = paces(0.0);
        paces[1].fail();
        let mut journey = Journey::new(paces.iter().collect(), 0, 1);
        assert_eq!(journey.next(20_000, 1), 0);
    }
}
