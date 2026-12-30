//! Which instances are followed from one set to the next, and when that pays.
//!
//! Knowledge that changes is one set value after the other. If a program asks a predicate about sets that differ in a few elements each time, its
//! relations are kept as [`Live`] holds them, and every new set is a small change of them. A [`Line`] is such a row of sets. It begins with any set that is asked
//! about; with the fourth small change its relations are made, which takes several times as long as to compute them once.
//!
//! What is made follows the questions. Those that name a constant need only the part of a recursion that begins there: the constants
//! are one more table, which changes with every question ([`mod@crate::restrict`]). For all others, and if so much is asked about each set
//! that the parts take longer than the whole, the instance is held as a whole.
//!
//! Following may not cost more than it saves. What the last evaluation read and derived says how long it took ([`Cost`]), and how many steps it takes at least
//! to make the relations: if these are too many, nobody tries. Each change and each question has a limit of steps that take less time than the evaluation
//! which they are to save, and an account: what the sets before have saved, one that takes long may take. What goes beyond is left to the evaluation, and
//! the next attempt waits longer. A set that comes back is computed and kept, as it would be without all this.
//!
//! A line holds its last sets, though the program may have let go of them: only so the next one can be compared. There are a few lines for each predicate,
//! and none for sets that are small, or too large for the memory that is left.

use crate::datalog::Rules;
use crate::demand::{facts, lock};
use crate::elements::Elements;
use crate::engine::Instance;
use crate::live::{Change, Live, closures, listening};
use crate::request::{Answer, Arg, Request};
use std::collections::{BTreeMap, BTreeSet};
use std::sync::atomic::{AtomicU64, Ordering::Relaxed};
use std::sync::{Arc, Mutex, TryLockError};
use streamlog_core::{Difference, Elems, Symbol, Term, WeakElems, difference};

/// Whether an engine follows the sets that a predicate is asked about. The answers are the same.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub enum Follow {
    /// If they differ little, and are large enough.
    #[default]
    Auto,
    Never,
    /// From the first set on, whatever the next ones are (tests).
    Always,
}

/// With fewer facts an evaluation is as quick.
const LEAST: usize = 256;

/// So many small changes in a row have to be seen before the relations are made for the next one.
const IN_A_ROW: usize = 4;

/// So many sets in a row with too many questions, and the whole is held.
const TOO_MANY: usize = 2;

/// To make the relations may take so many times as long as an evaluation, and more in a long row, where it matters less: one part in
/// [`OF_ALL`] of what all its evaluations would have taken.
const MAKING: u64 = 8;
const OF_ALL: u64 = 16;

/// A step of [`Live`] takes about so many nanoseconds.
const STEP: u64 = 40;

/// So many of the last sets of a row are remembered, as long as the program holds them.
const RECENT: usize = 16;

/// What an evaluation took.
#[derive(Clone, Debug, Default)]
pub(crate) struct Cost {
    pub nanoseconds: u64,
    pub facts: u64,
    pub derived: BTreeMap<Symbol, Derived>,
}

/// The inferences for a relation, and its rows.
#[derive(Clone, Copy, Debug, Default)]
pub(crate) struct Derived {
    pub inferences: u64,
    pub rows: u64,
}

impl Cost {
    /// The machine's own evaluation, from terms. It says nothing of its steps, and takes longer than any other: a second stands for that.
    pub fn on_the_cpu() -> Cost {
        Cost { nanoseconds: 1_000_000_000, ..Cost::default() }
    }

    /// Adds what a further evaluation took for the same sets.
    fn add(&mut self, other: Cost) {
        self.nanoseconds = self.nanoseconds.saturating_add(other.nanoseconds);
        self.facts = self.facts.max(other.facts);
        self.derived.extend(other.derived);
    }

    /// The steps that it takes at least to make the relations of these rules, by what the evaluation found: one for each inference, but for a
    /// sixteenth of one in a closure; and three for each row that an aggregate ranges over. Nothing is known of what is held only in part.
    fn making(&self, rules: &Rules) -> u64 {
        // An instance has another number in other rules: `reach#2`.
        let name = |p: &Symbol| p.as_str().split('#').next().unwrap_or_default().to_string();
        let mut known: BTreeMap<String, Derived> = BTreeMap::new();
        for (p, found) in &self.derived {
            let least = known.entry(name(p)).or_insert(*found);
            let Derived { inferences, rows } = *found;
            *least = Derived { inferences: least.inferences.min(inferences), rows: least.rows.min(rows) };
        }
        let closures = closures(rules);
        let atoms = || rules.rules.iter().flat_map(|rule| &rule.body);
        let mut steps = 2 * self.facts;
        // The names of parts have a mark that is in no other ([`names`](crate::restrict::names)).
        let whole = |p: &&Symbol| !p.as_str().contains(['=', '>', '?']);
        for p in
            rules.rules.iter().map(|rule| &rule.head.pred).collect::<BTreeSet<_>>().into_iter().filter(whole)
        {
            let Derived { inferences, rows } = known.get(&name(p)).copied().unwrap_or_default();
            let grouped = atoms().any(|atom| atom.pred == *p && atom.aggregate.is_some());
            steps +=
                inferences / if closures.contains(p) { 16 } else { 1 } + if grouped { 3 * rows } else { 0 };
        }
        steps
    }
}

/// So many rows of sets are followed for each predicate.
const LINES: usize = 4;

/// So many constants more than twice those at first may be known.
const SPARE: usize = 1 << 12;

/// An answer with more rows is left to the evaluation, which has them as columns; but one that is held from set to set may have more.
const MANY: usize = 1 << 16;
const HELD: usize = 1 << 20;

/// The rules of an instance that is to be followed.
pub(crate) struct Made {
    pub rules: Rules,
    pub root: Symbol,
    pub sets: BTreeMap<Symbol, Elements>,
    /// The table of the constants asked for.
    pub asked: Option<Symbol>,
}

/// Why there are no rules to follow an instance by.
pub(crate) enum No {
    /// They cannot be given for this predicate and this way of asking, whatever the sets are.
    Never,
    /// Not for these sets, or not at the moment.
    Now,
}

/// Gives the rules of an instance, for requests that name these constants at an argument or for all.
type Make<'a> = dyn FnMut(Option<(usize, &[Term])>) -> Result<Made, No> + 'a;

/// A table of a set: which of the sets of the instance, and what it takes of the elements.
struct Table {
    name: Symbol,
    set: usize,
    elements: Elements,
}

/// The relations of a line, for one way of asking.
struct Followed {
    /// The argument at which all requests name a constant; `None` if everything is held.
    argument: Option<usize>,
    live: Live,
    /// How many constants it had at first. It forgets none, so it is made anew when it knows far more.
    constants_at_first: usize,
    root: Symbol,
    tables: Vec<Table>,
    /// The table of the constants asked for, and for each the last set that it was asked about.
    asked: Option<Symbol>,
    constants: BTreeMap<Term, u64>,
}

/// A row of sets of which each differs little from the one before.
struct Line {
    last: Instance,
    /// How many there were since it began, or since it was given up last.
    row: usize,
    /// How many there have to be before the next attempt.
    wait: usize,
    /// What the evaluation took, in nanoseconds, when the relations were given up last.
    given_up_at: u64,
    /// The steps that it took to make the relations, and those that following has saved since.
    made: u64,
    saved: u64,
    /// What it took to compute what was asked about the last set that was computed; and about this one so far.
    cost: Cost,
    now: Cost,
    /// Sets before the last ones.
    recent: Vec<Vec<WeakElems>>,
    turn: u64,
    /// One for each way of asking.
    followed: Vec<Followed>,
    /// The steps that the change to this set took, and the questions about it; whether these were too many, and how many sets in a row had too many.
    changed: u64,
    spent: u64,
    too_many: bool,
    heavy: usize,
}

/// The rows of sets that a predicate is asked about.
struct Rows {
    lines: Vec<Line>,
    /// How many sets a new row has to have before the first attempt: more, if the relations of the last one have not paid. So a program that goes
    /// through many short rows does not pay for each of them.
    wait: usize,
    /// When it was asked about last, by the clock of [`Followers`].
    used: u64,
}

impl Default for Rows {
    fn default() -> Rows {
        Rows { lines: Vec::new(), wait: IN_A_ROW, used: 0 }
    }
}

type Lines = Arc<Mutex<Rows>>;

/// So many batches later a row goes whose last sets nobody holds any more.
const IDLE: u64 = 64;

#[derive(Default)]
pub(crate) struct Followers {
    lines: Mutex<BTreeMap<Symbol, Lines>>,
    /// What cannot be followed, whatever the sets are: by the predicate and the argument.
    unfit: Mutex<BTreeSet<(Symbol, Option<usize>)>>,
    /// Counts the batches that ask about instances.
    clock: AtomicU64,
}

/// The sets of an instance; `None` if one of its values is none.
fn sets(inst: &Instance) -> Option<Vec<&Elems>> {
    inst.1.iter().map(|v| if let Term::Set(set) = v { Some(set) } else { None }).collect()
}

/// Which of the sets are equal: the rules of an instance make one relation of these.
fn equal(sets: &[&Elems]) -> Vec<bool> {
    let pairs = (0..sets.len()).flat_map(|i| (0..i).map(move |j| (i, j)));
    pairs.map(|(i, j)| difference(sets[i], sets[j], 0).is_some()).collect()
}

/// How the sets of an instance differ from those of another one, if in so few elements.
fn differences(old: &Instance, new: &Instance, most: usize) -> Option<Vec<Difference>> {
    let (old, new) = (sets(old)?, sets(new)?);
    let mut left = most;
    let found = old.iter().zip(&new).map(|(old, new)| {
        let found = difference(old, new, left)?;
        left -= found.gone.len() + found.come.len();
        Some(found)
    });
    let found = found.collect::<Option<Vec<_>>>()?;
    (equal(&old) == equal(&new)).then_some(found)
}

/// Whether there is room for relations over so many facts, some hundred bytes for each, and for much else.
fn fits(facts: usize) -> bool {
    streamlog_memory::room().is_none_or(|room| facts.saturating_mul(2_000) < room)
}

impl Followed {
    /// Brings the relations to the next sets. A constant that was not asked for about the last set goes.
    fn advance(&mut self, changes: &[Difference], turn: u64, limit: u64) -> bool {
        let mut all = Vec::new();
        for Table { name, set, elements } in &self.tables {
            let Difference { gone, come } = &changes[*set];
            let rows =
                |of: &[Term]| of.iter().filter_map(|element| elements.row(element)).collect::<Vec<_>>();
            let (gone, come) = (rows(gone), rows(come));
            if !gone.is_empty() || !come.is_empty() {
                all.push(Change { table: name.clone(), gone, come });
            }
        }
        if let Some(asked) = &self.asked {
            let old: Vec<Term> =
                self.constants.iter().filter(|(_, last)| **last + 1 < turn).map(|(c, _)| c.clone()).collect();
            self.constants.retain(|_, last| *last + 1 >= turn);
            let gone = old.into_iter().map(|c| vec![c]).collect();
            all.push(Change { table: asked.clone(), gone, come: Vec::new() });
        }
        self.live.change(&all, limit).is_ok()
    }
}

impl Followers {
    /// The answers to the requests, all about this instance, if it is followed; and whether it is new. `make` gives the rules of the instance
    /// for requests that name constants at the argument, or for all; `None` if they cannot be followed. `size` is the
    /// most that relations may take, in numbers.
    pub fn answer(
        &self,
        inst: &Instance,
        requests: &[&Request],
        (follow, size): (Follow, usize),
        make: &mut Make<'_>,
    ) -> Option<(Vec<Answer>, bool)> {
        let always = follow == Follow::Always;
        let facts = facts(inst);
        let small = !always && facts < LEAST;
        if follow == Follow::Never || small || sets(inst).is_none_or(|sets| sets.is_empty()) {
            return None;
        }
        if !always && !fits(facts) {
            // Others need the memory more.
            self.clear();
            return None;
        }
        let lines = lock(&self.lines).entry(inst.0.clone()).or_default().clone();
        // Another thread is at it: this one computes the instance, and nobody waits.
        let mut rows = match lines.try_lock() {
            Ok(rows) => rows,
            Err(TryLockError::Poisoned(rows)) => {
                let mut rows = rows.into_inner();
                rows.lines.clear();
                rows
            }
            Err(TryLockError::WouldBlock) => return None,
        };
        rows.used = self.clock.load(Relaxed);
        let Rows { lines, wait, .. } = &mut *rows;
        let most = if always { usize::MAX } else { 8 + facts / 64 };
        // A program that comes back to a set may do so again: that one is computed and kept, and the row stays where it is.
        if !always && lines.iter().any(|line| line.had(inst)) {
            return None;
        }
        let mut new = false;
        let at = lines.iter().position(|line| line.has(inst)).or_else(|| {
            new = true;
            let near = |(i, line): (usize, &Line)| Some((i, differences(&line.last, inst, most)?));
            let (at, changes) = lines.iter().enumerate().find_map(near)?;
            lines[at].advance(inst, &changes, wait, always, size);
            Some(at)
        });
        // The one asked about last is the first.
        match at {
            Some(at) => lines[..=at].rotate_right(1),
            None => {
                lines.truncate(LINES - 1);
                lines.insert(0, Line::new(inst));
            }
        }
        let line = &mut lines[0];
        let answers = line.answer(requests, wait, (always, size), &self.unfit, make)?;
        Some((answers, new))
    }

    /// Something that was asked about the instance was computed, and this is what it took: what following is to save.
    pub fn computed(&self, inst: &Instance, cost: Cost) {
        let Some(lines) = lock(&self.lines).get(&inst.0).cloned() else { return };
        if let Ok(mut rows) = lines.try_lock() {
            if let Some(line) = rows.lines.iter_mut().find(|line| line.has(inst)) {
                line.now.add(cost);
            }
        }
    }

    /// Lets go of all that is held. What somebody works with at the moment stays with them.
    pub fn clear(&self) {
        lock(&self.lines).clear();
    }

    /// A batch asks about instances. Now and then the rows go that were not asked about for some time, if nobody else holds their last
    /// sets any more.
    pub fn tick(&self) {
        let clock = self.clock.fetch_add(1, Relaxed) + 1;
        if clock % IDLE != 0 {
            return;
        }
        let all: Vec<Lines> = lock(&self.lines).values().cloned().collect();
        for lines in all {
            if let Ok(mut rows) = lines.try_lock() {
                if rows.used + IDLE <= clock {
                    rows.lines.retain(Line::is_held);
                }
            }
        }
    }

    /// The number of sets in a row that are followed.
    pub fn len(&self) -> usize {
        // Who holds the lines of a predicate may ask for the others: so nobody waits for these with all of them in hand.
        let all: Vec<Lines> = lock(&self.lines).values().cloned().collect();
        let followed =
            |lines: &Lines| lock(lines).lines.iter().filter(|line| !line.followed.is_empty()).count();
        all.iter().map(followed).sum()
    }
}

impl Line {
    fn new(inst: &Instance) -> Line {
        Line {
            last: inst.clone(),
            row: 0,
            wait: IN_A_ROW,
            given_up_at: 0,
            made: 0,
            saved: 0,
            // Until something was computed, by the facts alone.
            cost: Cost { nanoseconds: 100_000 + 35 * facts(inst) as u64, ..Cost::default() },
            now: Cost::default(),
            recent: Vec::new(),
            turn: 0,
            followed: Vec::new(),
            changed: 0,
            spent: 0,
            too_many: false,
            heavy: 0,
        }
    }

    /// Whether the program still has the last sets.
    fn is_held(&self) -> bool {
        sets(&self.last).is_some_and(|sets| sets.iter().all(|set| set.has_other_owners()))
    }

    /// Whether these are its last sets.
    fn has(&self, inst: &Instance) -> bool {
        let (last, sets) = (sets(&self.last), sets(inst));
        last.zip(sets).is_some_and(|(last, sets)| last.iter().zip(&sets).all(|(a, b)| a.same(b)))
    }

    /// Whether these are among the sets before.
    fn had(&self, inst: &Instance) -> bool {
        let Some(sets) = sets(inst) else { return false };
        let same = |a: &WeakElems, b: &&Elems| a.is_of(b);
        !self.has(inst) && self.recent.iter().any(|old| old.iter().zip(&sets).all(|(a, b)| same(a, b)))
    }

    /// The steps that take as long as the evaluation, times `n / d`, and some that take no time to speak of.
    fn steps(&self, always: bool, some: u64, (n, d): (u64, u64)) -> u64 {
        if always { u64::MAX } else { some + self.cost.nanoseconds / STEP * n / d }
    }

    /// The relations are of no use any more; the next attempt comes later than this one, unless this one has paid.
    fn give_up(&mut self) {
        self.followed.clear();
        let paid = std::mem::take(&mut self.saved) > std::mem::take(&mut self.made);
        (self.row, self.wait) = (0, if paid { IN_A_ROW } else { (8 * self.wait).min(1 << 10) });
        self.given_up_at = self.cost.nanoseconds;
    }

    fn advance(
        &mut self,
        inst: &Instance,
        changes: &[Difference],
        wait: &mut usize,
        always: bool,
        size: usize,
    ) {
        let last = std::mem::replace(&mut self.last, inst.clone());
        // Those that the program holds: of the others not even the memory is to stay.
        self.recent.retain(|sets| sets.iter().all(WeakElems::is_held));
        self.recent.truncate(RECENT - 1);
        self.recent.insert(0, sets(&last).into_iter().flatten().map(Elems::downgrade).collect());
        self.heavy = if self.too_many { self.heavy + 1 } else { 0 };
        if self.now.nanoseconds > 0 {
            self.cost = std::mem::take(&mut self.now);
            // It takes far longer than it did: what it read ready-made is not there any more, since that one is followed.
            if self.wait > IN_A_ROW && self.cost.nanoseconds > 2 * self.given_up_at {
                (self.row, self.wait, self.given_up_at) = (0, IN_A_ROW, self.cost.nanoseconds);
            }
        } else if !self.followed.is_empty() {
            let used = self.changed.saturating_add(self.spent);
            self.saved = (self.saved + self.steps(false, 0, (1, 1))).saturating_sub(used);
            if self.saved > self.made {
                *wait = IN_A_ROW;
            }
        }
        (self.row, self.turn, self.spent, self.too_many) = (self.row + 1, self.turn + 1, 0, false);
        // Half of what the evaluation takes: what gains less is not worth the memory. But one that takes long may take what the others
        // have saved, since the relations would have to be made once more.
        let limit = self.steps(always, 2048, (1, 2)).saturating_add(self.saved.min(self.made));
        let turn = self.turn;
        if !self.followed.iter_mut().all(|followed| followed.advance(changes, turn, limit)) {
            self.give_up();
        }
        self.changed = self.followed.iter().map(|followed| followed.live.steps()).sum();
        self.followed.retain(|f| f.live.constants() < 2 * f.constants_at_first + SPARE);
        // To count what they take would cost as much as many a change.
        if turn % 64 == 0 && self.followed.iter().any(|f| f.live.size() > size) {
            self.give_up();
        }
    }

    fn answer(
        &mut self,
        requests: &[&Request],
        wait: &mut usize,
        (always, size): (bool, usize),
        unfit: &Mutex<BTreeSet<(Symbol, Option<usize>)>>,
        make: &mut Make<'_>,
    ) -> Option<Vec<Answer>> {
        if self.too_many {
            return None;
        }
        // The constants at an argument, each once, if every request has one there.
        let constants = |g: usize| -> Option<Vec<Term>> {
            let at = |request: &&Request| {
                if let Arg::Const(c) = &request.args[g] { Some(c.clone()) } else { None }
            };
            let found: BTreeMap<Term, ()> =
                requests.iter().map(|r| Some((at(r)?, ()))).collect::<Option<_>>()?;
            Some(found.into_keys().collect())
        };
        let fit = |g: Option<usize>| !lock(unfit).contains(&(self.last.0.clone(), g));
        let whole = self.heavy >= TOO_MANY;
        // With all that is held, or else in a way that fits the requests, best one that is there.
        let named = |g: usize| constants(g).map(|constants| (g, constants));
        let held = |argument: Option<usize>| self.followed.iter().position(|f| f.argument == argument);
        let by = if whole || held(None).is_some() {
            None
        } else {
            let there = self.followed.iter().filter_map(|followed| followed.argument).find_map(named);
            there.or_else(|| (0..requests[0].args.len()).filter(|g| fit(Some(*g))).find_map(named))
        };
        let argument = by.as_ref().map(|(g, _)| *g);
        if held(argument).is_none() {
            // In a row that is followed already for other questions, the rows before do not matter.
            let least = if self.followed.is_empty() { self.wait.max(*wait) } else { self.wait };
            if !always && self.row < least || !fit(argument) {
                return None;
            }
            if whole {
                self.followed.clear();
            }
            let made = match make(by.as_ref().map(|(g, constants)| (*g, &constants[..]))) {
                Ok(made) => made,
                Err(No::Never) => {
                    lock(unfit).insert((self.last.0.clone(), argument));
                    return None;
                }
                Err(No::Now) => {
                    self.give_up();
                    return None;
                }
            };
            let limit = self.steps(always, 1 << 14, (MAKING.max(self.turn / OF_ALL), 1));
            if !always && self.cost.making(&made.rules) > limit {
                self.give_up();
                return None;
            }
            let sets = sets(&self.last)?;
            // A clause reads no other sets than those passed to it (§3.6).
            let tables = made.sets.into_iter().map(|(name, elements)| {
                let set = sets.iter().position(|set| set.same(&elements.set))?;
                Some(Table { name, set, elements: Elements { set: Elems::default(), ..elements } })
            });
            let tables = tables.collect::<Option<Vec<_>>>()?;
            let live = match Live::new(&made.rules, limit) {
                None => {
                    lock(unfit).insert((self.last.0.clone(), argument));
                    return None;
                }
                Some(Ok(live)) if live.size() <= size => live,
                Some(_) => {
                    self.give_up();
                    return None;
                }
            };
            let constants =
                by.iter().flat_map(|(_, constants)| constants.iter().map(|c| (c.clone(), self.turn)));
            let constants = constants.collect();
            self.made = self.made.saturating_add(live.steps());
            // Until it has paid.
            *wait = (8 * least).min(1 << 10);
            self.followed.push(Followed {
                argument,
                constants_at_first: live.constants(),
                live,
                root: made.root,
                tables,
                asked: made.asked,
                constants,
            });
        }
        let budget = self.steps(always, 2048, (1, 1));
        let at = self.followed.iter().position(|f| f.argument == argument)?;
        let followed = &mut self.followed[at];
        if let (Some((_, constants)), Some(asked)) = (by, &followed.asked) {
            let turn = self.turn;
            let come: Vec<Vec<Term>> = constants
                .into_iter()
                .filter(|c| followed.constants.insert(c.clone(), turn).is_none())
                .map(|c| vec![c])
                .collect();
            if !come.is_empty() {
                let change = Change { table: asked.clone(), gone: Vec::new(), come };
                if followed.live.change(&[change], budget.saturating_sub(self.spent)).is_err() {
                    // What is held is of no use, but that is because of the questions, not of the sets.
                    self.followed.remove(at);
                    self.too_many = true;
                    return None;
                }
                self.spent = self.spent.saturating_add(followed.live.steps());
            }
        }
        let most = |request: &&Request| match request.args.iter().any(|arg| matches!(arg, Arg::Const(_))) {
            true => usize::MAX,
            false if listening(request).is_some() => HELD,
            false => MANY,
        };
        let most = requests.iter().map(most).min().unwrap_or(usize::MAX);
        if most < usize::MAX && followed.live.count_of(&followed.root) > most {
            // And nobody would read what is held.
            self.give_up();
            return None;
        }
        Some(requests.iter().map(|request| followed.live.answer(&followed.root, request)).collect())
    }
}
