//! `xpu`: every device of the machine at once (Stage 4; CHANGELOG, Gate 4).
//!
//! A composite engine. It holds an engine on each of its members and evaluates every batch,
//! whole, on one of them. A batch is never split between devices: the batch record names
//! the device of each physical evaluation (§5.1), and a shared batch must be one
//! evaluation. Every member is a conforming device, so no answer depends on the route
//! (Theorem 4(a), and the backend obligation of §3.6); the batch record names the member
//! that evaluated the batch, never `xpu`.
//!
//! **The route.** The first member, `cores`, says how much work a batch is
//! ([`Engine::work`]): the rows its requests look at, and how many of them are expected to
//! fit. Each member has a [`Pace`], what so much work takes there: measured at a few sizes
//! ([`crate::xpu_batches`]), then corrected by the batches themselves. A batch goes to the
//! member where it would be finished first.
//!
//! **What waits.** A program with small batches needs no GPU, and to open one, to measure it
//! and to bring it the extensions takes longer than many of them. So up to [`SMALL`] rows a
//! batch is evaluated by the first member and nothing else happens. The first larger batch
//! opens and measures the others. A member gets the extensions once the batches that it did not
//! get would have saved as much time there as that takes: whatever the program does next, not
//! much more than that is lost by waiting or by not waiting.
//!
//! **Relation instances.** A batch that names a relation instance (specification v0.12, §3.6)
//! goes to the first member: an instance is kept where it was computed, and elsewhere it would
//! be computed again.
//!
//! **Failure.** A batch that a member fails on is reported as failed, as on any device, and is
//! evaluated again by the engine that stands in; the member gets no more work.
//!
//! [`Route::Each`] sends the batches to the members in turn, for tests that must reach every
//! member.

use std::sync::atomic::{AtomicBool, AtomicUsize, Ordering};
use std::sync::{Arc, Mutex, OnceLock, PoisonError};
use streamlog_delta::pace::soonest;
use streamlog_delta::{Answer, Engine, Pace, Request, Work};

/// The rows up to which a batch goes to the first member without a question: `cores` finds and
/// sorts this many in less time than a GPU takes (0.3 ms, against 1 ms on an RTX 4090 and 5 ms on
/// an M4 Max).
pub const SMALL: usize = 4096;

/// How a batch is given to a member.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Route {
    /// Where it would be finished first, by the paces of the members.
    Finish,
    /// The members in turn, whatever they are doing.
    Each,
}

/// Makes the engine of a member, with the extensions on its device.
pub type Make = Box<dyn Fn() -> Result<Arc<dyn Engine>, String> + Send + Sync>;

/// A member of `xpu`: a device, what work costs there, and its engine, made when it is needed.
pub struct Member {
    name: String,
    pace: Arc<Pace>,
    engine: OnceLock<Result<Arc<dyn Engine>, String>>,
    make: Make,
    /// The seconds that it takes to make the engine, and those that the batches so far would have
    /// saved here.
    price: f64,
    owed: Mutex<f64>,
    making: AtomicBool,
}

impl Member {
    /// A member whose engine is there.
    pub fn new(engine: Arc<dyn Engine>, pace: Arc<Pace>) -> Member {
        let made = engine.clone();
        let member = Member::later(engine.device(), pace, 0.0, Box::new(move || Ok(made.clone())));
        let _ = member.engine.set(Ok(engine));
        member
    }

    /// A member whose engine takes `price` seconds to make.
    pub fn later(name: &str, pace: Arc<Pace>, price: f64, make: Make) -> Member {
        Member {
            name: name.to_string(),
            pace,
            engine: OnceLock::new(),
            make,
            price,
            owed: Mutex::new(0.0),
            making: AtomicBool::new(false),
        }
    }

    fn made(&self) -> Option<&Arc<dyn Engine>> {
        self.engine.get().and_then(|e| e.as_ref().ok())
    }

    /// The engine, made now if it is not there. If it cannot be made, the member gets no work.
    fn engine(&self) -> Result<&Arc<dyn Engine>, String> {
        let made = self.engine.get_or_init(|| {
            let made = (self.make)();
            if made.is_err() {
                self.pace.fail();
            }
            made
        });
        made.as_ref().map_err(|why| format!("the member `{}` of `xpu`: {why}", self.name))
    }

    /// A batch would have taken `saving` seconds less here: whether these are now as many as
    /// the engine takes to make, and nobody else is making it.
    fn pays(&self, saving: f64) -> bool {
        let mut owed = self.owed.lock().unwrap_or_else(PoisonError::into_inner);
        *owed += saving;
        *owed >= self.price && !self.making.swap(true, Ordering::Relaxed)
    }
}

/// Gives all the members, the first one among them, in front.
pub type Open = Box<dyn Fn() -> Vec<Member> + Send + Sync>;

pub struct Xpu {
    first: Arc<dyn Engine>,
    /// The members, once a batch asked for them.
    members: OnceLock<Vec<Member>>,
    open: Open,
    route: Route,
    /// The rows up to which a batch is the first member's.
    small: usize,
    /// The next member of [`Route::Each`].
    turn: AtomicUsize,
}

impl Xpu {
    /// A composite of `members`; the first is taken among equals.
    pub fn new(members: Vec<Member>, route: Route) -> Result<Xpu, String> {
        let first = members.first().ok_or("`xpu` needs at least one member")?.engine()?.clone();
        let members = OnceLock::from(members);
        Ok(Xpu { first, members, open: Box::new(Vec::new), route, small: 0, turn: AtomicUsize::new(0) })
    }

    /// A composite of `first` and of others, which are opened when a batch is large enough.
    pub fn opening(first: Arc<dyn Engine>, open: Open, route: Route) -> Xpu {
        Xpu { first, members: OnceLock::new(), open, route, small: SMALL, turn: AtomicUsize::new(0) }
    }

    fn all(&self) -> &[Member] {
        self.members.get_or_init(&self.open)
    }

    /// The devices of the members, in the order of preference.
    pub fn members(&self) -> Vec<&str> {
        self.all().iter().map(|m| m.name.as_str()).collect()
    }

    /// The member for the batch, and the work that the batch is; `None`: the first member,
    /// without an account of it.
    fn choose(&self, batch: &[Request]) -> Option<(&Member, Work)> {
        let work = self.first.work(batch);
        if self.route == Route::Each {
            let members = self.all();
            let turn = self.turn.fetch_add(1, Ordering::Relaxed);
            return Some((members.get(turn % members.len().max(1))?, work.unwrap_or_default()));
        }
        let work = work.filter(|w| w.rows.saturating_add(w.looked_at / 16) > self.small)?;
        let members = self.all();
        let finish: Vec<f64> = members.iter().map(|m| m.pace.finish(work, 0.0)).collect();
        let there = |i: usize| if members[i].made().is_some() { finish[i] } else { f64::INFINITY };
        let (best, now) = (soonest(finish.iter().copied()), soonest((0..members.len()).map(there)));
        let wanted = members.get(best)?;
        let gets = || wanted.pays(finish[now] - finish[best]) && wanted.engine().is_ok();
        let to = if wanted.made().is_some() || gets() { best } else { now };
        members.iter().enumerate().filter(|(i, _)| *i != to).for_each(|(_, m)| m.pace.pass(work));
        Some((&members[to], work))
    }
}

impl Engine for Xpu {
    fn device(&self) -> &str {
        "xpu"
    }

    fn evaluate(&self, batch: &[Request]) -> Result<Vec<Answer>, String> {
        self.evaluate_on(batch).1
    }

    fn evaluate_on(&self, batch: &[Request]) -> (String, Result<Vec<Answer>, String>) {
        let Some((member, work)) = self.choose(batch) else { return self.first.evaluate_on(batch) };
        let engine = match member.engine() {
            Ok(engine) => engine,
            Err(why) => return (member.name.clone(), Err(why)),
        };
        let flight = member.pace.start(work);
        let (device, answers) = engine.evaluate_on(batch);
        match &answers {
            Ok(_) => flight.done(work),
            // The first member is the one that is left when the others have failed.
            Err(_) if !Arc::ptr_eq(engine, &self.first) => member.pace.fail(),
            Err(_) => {}
        }
        (device, answers)
    }

    fn work(&self, batch: &[Request]) -> Option<Work> {
        self.first.work(batch)
    }

    fn spare(&self) {
        let members = self.members.get().map_or(&[][..], |m| m);
        members.iter().filter_map(Member::made).chain([&self.first]).for_each(|engine| engine.spare());
    }

    fn instances_computed(&self) -> streamlog_delta::Computed {
        let members = self.members.get().map_or(&[][..], |m| m);
        let others = members.iter().filter_map(Member::made).filter(|e| !Arc::ptr_eq(e, &self.first));
        others.chain([&self.first]).map(|e| e.instances_computed()).fold(Default::default(), |a, b| a + b)
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use streamlog_core::Symbol;

    /// An engine whose batches are as much work as they have requests, each of a thousand rows;
    /// a batch with no request names an instance. It counts its batches, and may fail.
    #[derive(Default)]
    struct Stub {
        name: &'static str,
        fails: bool,
        batches: AtomicUsize,
    }

    impl Engine for Stub {
        fn device(&self) -> &str {
            self.name
        }

        fn evaluate(&self, batch: &[Request]) -> Result<Vec<Answer>, String> {
            self.batches.fetch_add(1, Ordering::Relaxed);
            if self.fails {
                Err("an injected failure".into())
            } else {
                Ok(vec![Answer::default(); batch.len()])
            }
        }

        fn work(&self, batch: &[Request]) -> Option<Work> {
            (!batch.is_empty()).then(|| Work::rows(1000 * batch.len()))
        }
    }

    fn batch(requests: usize) -> Vec<Request> {
        vec![Request { pred: Symbol::new("p"), args: vec![], project: vec![], template: None }; requests]
    }

    /// The seconds of a batch of 1,000 rows and of 101,000.
    fn pace(small: f64, large: f64) -> Arc<Pace> {
        Arc::new(Pace::measured(&[(1000, small), (101_000, large)]))
    }

    fn ran(xpu: &Xpu, requests: usize) -> String {
        xpu.evaluate_on(&batch(requests)).0
    }

    #[test]
    fn a_batch_goes_where_it_takes_least_and_a_failed_member_gets_no_more() {
        let stub = |name, fails| Arc::new(Stub { name, fails, ..Stub::default() });
        let (cores, gpu, broken) = (stub("cores", false), stub("gpu", false), stub("broken", true));
        let members = vec![
            Member::new(cores.clone(), pace(0.0, 100.0)),
            Member::new(gpu.clone(), pace(9.0, 19.0)),
            Member::new(broken.clone(), pace(20.0, 20.0)),
        ];
        let xpu = Xpu::new(members, Route::Finish).unwrap();
        assert_eq!(xpu.members(), ["cores", "gpu", "broken"]);
        // 1 s a thousand rows against 9 s and 0.1 s: even at 11,000 rows.
        assert_eq!([1, 10, 11, 12, 90].map(|n| ran(&xpu, n)), ["cores", "cores", "cores", "gpu", "gpu"]);
        assert_eq!(ran(&xpu, 0), "cores", "a relation instance");
        // From 111,000 rows on the third member is the fastest, until it fails.
        let (device, answers) = xpu.evaluate_on(&batch(200));
        assert_eq!((device.as_str(), answers.is_err()), ("broken", true));
        assert_eq!([200, 201].map(|n| ran(&xpu, n)), ["gpu", "gpu"]);
        assert_eq!(broken.batches.load(Ordering::Relaxed), 1);
    }

    #[test]
    fn members_are_opened_for_a_large_batch_and_made_once_that_has_paid() {
        let opened = Arc::new(AtomicUsize::new(0));
        let made = Arc::new(AtomicUsize::new(0));
        let engine = |name| -> Arc<dyn Engine> { Arc::new(Stub { name, ..Stub::default() }) };
        let cores = engine("cores");
        let (first, opens, makes) = (cores.clone(), opened.clone(), made.clone());
        let open = move || {
            opens.fetch_add(1, Ordering::Relaxed);
            let makes = makes.clone();
            let make = move || -> Result<Arc<dyn Engine>, String> {
                makes.fetch_add(1, Ordering::Relaxed);
                Ok(Arc::new(Stub { name: "gpu", ..Stub::default() }))
            };
            let none = || Err("it is not there".to_string());
            vec![
                Member::new(first.clone(), pace(0.0, 100.0)),
                Member::later("gpu", pace(10.0, 10.0), 100.0, Box::new(make)),
                Member::later("absent", pace(500.0, 500.0), 0.0, Box::new(none)),
            ]
        };
        let xpu = Xpu::opening(cores, Box::new(open), Route::Finish);
        let counts = || (opened.load(Ordering::Relaxed), made.load(Ordering::Relaxed));
        assert_eq!([0, 1, 4].map(|n| ran(&xpu, n)), ["cores", "cores", "cores"]);
        assert_eq!(counts(), (0, 0), "nothing was opened for up to 4,096 rows");
        // 51,000 rows: 50 s on `cores`, 10 s on the GPU, whose engine takes 100 s to make: the
        // third such batch pays for it.
        assert_eq!([51, 51].map(|n| ran(&xpu, n)), ["cores", "cores"]);
        assert_eq!(counts(), (1, 0));
        assert_eq!([5, 51, 51, 5].map(|n| ran(&xpu, n)), ["cores", "gpu", "gpu", "cores"]);
        assert_eq!(counts(), (1, 1));
        assert_eq!(xpu.members(), ["cores", "gpu", "absent"]);

        // A member that cannot be made: the batch goes on where it can.
        let none = || Err("it is not there".to_string());
        let members = vec![
            Member::new(engine("cores"), pace(0.0, 100.0)),
            Member::later("absent", pace(1.0, 1.0), 0.0, Box::new(none)),
        ];
        let xpu = Xpu::new(members, Route::Finish).unwrap();
        assert_eq!([90, 90].map(|n| ran(&xpu, n)), ["cores", "cores"]);
        assert!(Xpu::new(Vec::new(), Route::Finish).is_err());
    }
}
