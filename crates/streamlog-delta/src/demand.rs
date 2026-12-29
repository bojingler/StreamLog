//! When an engine computes only a part of a relation instance.
//!
//! The extension of a relation instance `p[V̄]` is computed when a query asks (specification §5, *Extensions*),
//! and a query mostly asks about one constant: where one node leads to, not every node. How the rules of the
//! instance are rewritten for that is the matter of [`restrict`](mod@crate::restrict). The predicates whose extensions belong to the load
//! are computed there, and whole.
//!
//! A part costs the coding of the facts, as the whole does, and then little. So the part is computed for
//! few constants, and the whole for many, or as soon as the parts of an instance have taken as long as the whole would: a program that goes on
//! asking about the same sets never waits for more than twice what the better way takes, as far as the estimates hold. The facts
//! stay on the device from the second part on, so that further ones need not code them again.
//!
//! The same account is kept for a recursion that the rules of another instance read, and of which they need a part only: how
//! often that happens is not known before either.
//!
//! **What the last sets tell.** Knowledge that changes is one set after the other, and a program mostly asks about each what it asked about
//! the one before. If two instances of a predicate in a row have needed the whole, the next one begins with it, provided that it has
//! about as many facts, and the parts are saved. Of an instance that began so it is counted what it is asked for: if parts would
//! have done, the next one begins with parts again. So a program whose questions change all the time loses one whole
//! for every two that it needed.

use crate::engine::Instance;
use std::collections::{BTreeMap, BTreeSet};
use std::sync::{Arc, Mutex, MutexGuard, PoisonError, Weak};
use streamlog_core::{Elems, Symbol, Term};

/// Whether an engine that computes instances on its device may compute a part of one. The answers are the
/// same.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub enum Demand {
    /// By how many constants are asked for, and by what the parts have taken so far.
    #[default]
    Auto,
    /// Never: always the whole.
    Never,
    /// Wherever the recursion and the requests allow it (tests).
    Always,
}

/// For one constant that is asked for, an instance has so many facts at least that a part of it pays: by then it
/// takes less than the whole (M4 Max, 2026-12-27: with 5,000 nodes and 10,000 links up to about 100 constants).
pub(crate) const FACTS: usize = 128;

/// What it takes to code a fact, in nanoseconds: the whole and every part do it.
const CODED: u64 = 100;

/// So many parts are computed of an instance whose whole nobody can estimate.
const UNWEIGHED: usize = 4;

/// So many instances in a row have to need the whole before the next one begins with it.
const IN_A_ROW: usize = 2;

/// What was computed of an instance for the constants that requests named. `S` is where the rows are, and `F` the
/// rules of the instance with its facts as they are on the device.
pub(crate) struct Parts<S, F> {
    /// By the argument and the constant.
    found: BTreeMap<(usize, Term), S>,
    /// The elements of all of them.
    elements: usize,
    computed: usize,
    /// What they took, in nanoseconds, estimated by what they found: the same on every run.
    spent: u64,
    /// What the whole would take; `u64::MAX` if it has more rows than a table may have.
    whole: Option<u64>,
    /// From the second part on, if the instance reads nothing but its facts.
    facts: Option<F>,
    /// How many values the parts were computed for.
    values: usize,
    /// The whole was, or is to be, computed for what was asked.
    needed: bool,
    /// The instance began with the whole, because the ones before it needed that: what is asked of it since.
    begun: Option<Begun>,
}

/// What is asked of an instance that began with the whole.
struct Begun {
    /// What a part and the whole took of the instance before it.
    before: Verdict,
    /// The constants, each once.
    asked: BTreeSet<(usize, Term)>,
}

/// What an instance has shown about the way in which its predicate is asked.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
struct Verdict {
    /// The parts have taken, or would have taken, as long as the whole.
    needed: bool,
    /// The facts of the instance.
    facts: usize,
    /// What a part takes for each value, and what the whole takes, in nanoseconds, if that is known.
    each: Option<u64>,
    whole: Option<u64>,
}

impl Verdict {
    /// Whether parts for so many values take as long as the whole.
    fn exceeded(&self, values: usize) -> bool {
        let taken = self.each.map(|each| each.saturating_mul(values as u64));
        values.saturating_mul(FACTS) > self.facts
            || taken.zip(self.whole).is_some_and(|(taken, whole)| taken >= whole)
    }

    /// Whether an instance with so many facts is like the one that this is about.
    fn is_like(&self, facts: usize) -> bool {
        (self.facts / 2..=self.facts.saturating_mul(2)).contains(&facts)
    }
}

impl<S, F> Default for Parts<S, F> {
    fn default() -> Parts<S, F> {
        Parts {
            found: BTreeMap::new(),
            elements: 0,
            computed: 0,
            spent: 0,
            whole: None,
            facts: None,
            values: 0,
            needed: false,
            begun: None,
        }
    }
}

impl<S: Clone, F: Clone> Parts<S, F> {
    /// Where the rows with the constant at the argument are, if they were computed.
    pub fn with(&self, g: usize, c: &Term) -> Option<S> {
        // A key to look for would be a copy; there are few.
        self.found.get(&(g, c.clone())).cloned()
    }

    /// Whether to compute the rows with `asked` further constants alone, rather than all; the instance has so
    /// many facts.
    pub fn pay(&mut self, asked: usize, facts: usize) -> bool {
        let pays = match self.whole {
            Some(u64::MAX) => true,
            _ if self.begun.is_some() || asked.saturating_mul(FACTS) > facts => false,
            Some(whole) => self.spent < whole,
            None => self.computed < UNWEIGHED,
        };
        self.needed |= !pays && self.begun.is_none();
        pays
    }

    /// Whether the instance began with the whole, and it is not known yet whether it needed it.
    pub fn counts(&self) -> bool {
        self.begun.is_some() && !self.needed
    }

    /// The whole was asked for its rows with these constants at the argument; `None`: for all rows.
    pub fn count(&mut self, constants: Option<(usize, &[&Term])>) {
        let Some(begun) = self.begun.as_mut().filter(|_| !self.needed) else { return };
        match constants {
            None => self.needed = true,
            Some((g, constants)) => {
                begun.asked.extend(constants.iter().map(|c| (g, (*c).clone())));
                self.needed = begun.before.exceeded(self.values + begun.asked.len());
            }
        }
        if self.needed {
            begun.asked.clear();
        }
    }

    /// The rules of another instance read the whole, and only for so many values.
    pub fn count_values(&mut self, values: usize) {
        let Some(begun) = self.begun.as_mut().filter(|_| !self.needed) else { return };
        self.values = self.values.saturating_add(values);
        self.needed = begun.before.exceeded(self.values.saturating_add(begun.asked.len()));
    }

    /// What the instance, with so many facts, says about the next one.
    fn verdict(&self, facts: usize) -> Verdict {
        match &self.begun {
            Some(begun) => Verdict { needed: self.needed, facts, ..begun.before },
            None => {
                let whole = self.whole.filter(|whole| *whole < u64::MAX);
                Verdict {
                    needed: self.needed || whole.is_some_and(|whole| self.spent >= whole),
                    facts,
                    each: (self.values > 0).then(|| self.spent / self.values as u64),
                    whole,
                }
            }
        }
    }

    /// What the next part begins with. The first one is not to look further than to itself: most sets are asked about once.
    pub fn next(&self) -> Next<F> {
        match &self.facts {
            Some(facts) => Next { facts: Some(facts.clone()), weigh: self.whole.is_none(), keep: false },
            None => Next {
                facts: None,
                weigh: self.computed > 0 && self.whole.is_none(),
                keep: self.computed > 0,
            },
        }
    }

    /// The facts, as a part has left them on the device.
    pub fn keep(&mut self, facts: Option<F>) {
        self.facts = self.facts.take().or(facts);
    }

    /// Enters a part with `elements` elements, for which so many `facts` were coded. `took` is the estimate of its
    /// evaluation, and `whole` that of the whole one, whose facts will be coded, all of them. All parts together have at most
    /// `limit` elements: with more the ones before are forgotten.
    pub fn enter(
        &mut self,
        (g, asked, store): (usize, &[Term], S),
        elements: usize,
        (coded, facts): (usize, usize),
        (took, whole): (u64, Option<u64>),
        limit: usize,
    ) {
        if self.elements + elements > limit {
            self.found.clear();
            self.elements = 0;
        }
        self.elements += elements;
        self.found.extend(asked.iter().map(|c| ((g, c.clone()), store.clone())));
        self.charge(asked.len(), (coded, facts), (took, whole));
    }

    /// Enters what a part took, for so many values, that is not kept.
    pub fn charge(
        &mut self,
        values: usize,
        (coded, facts): (usize, usize),
        (took, whole): (u64, Option<u64>),
    ) {
        self.values = self.values.saturating_add(values);
        self.computed += 1;
        self.spent = self.spent.saturating_add(took).saturating_add(CODED * coded as u64);
        self.whole = whole.map(|whole| whole.saturating_add(CODED * facts as u64)).or(self.whole);
    }

    /// The whole has turned out to have too many rows. That says nothing for beginning the next one with it.
    pub fn too_large(&mut self) {
        (self.whole, self.needed, self.begun) = (Some(u64::MAX), false, None);
    }
}

/// What a part begins with.
pub(crate) struct Next<F> {
    /// The facts on the device; otherwise they are coded.
    pub facts: Option<F>,
    /// Whether it says what the whole would take.
    pub weigh: bool,
    /// Whether it leaves the facts on the device.
    pub keep: bool,
}

/// The instances of which parts were computed, each by the addresses of its sets. While a weak reference to a set is
/// there no other one has its address. Two sets that are equal and not one in memory count as different here, which is
/// quickly decided and changes no answer.
pub(crate) struct Shares<S, F>(Mutex<Known<S, F>>);

struct Known<S, F> {
    shares: BTreeMap<Address, Share<S, F>>,
    /// By the predicate.
    habits: BTreeMap<Symbol, Habit>,
}

/// The predicate of an instance and where its sets are.
type Address = (Symbol, Vec<usize>);

struct Share<S, F> {
    sets: Vec<Weak<Vec<Term>>>,
    facts: usize,
    parts: Shared<Parts<S, F>>,
}

/// How a predicate is asked, one instance after the other.
struct Habit {
    /// How many instances in a row needed the whole, without the last one.
    row: usize,
    last: Last,
}

/// The last instance: still there, or what it has shown.
enum Last {
    There(Address),
    Gone(Verdict),
}

type Shared<T> = Arc<Mutex<T>>;

pub(crate) fn lock<T>(m: &Mutex<T>) -> MutexGuard<'_, T> {
    m.lock().unwrap_or_else(PoisonError::into_inner)
}

impl<S, F> Default for Shares<S, F> {
    fn default() -> Shares<S, F> {
        Shares(Mutex::new(Known { shares: BTreeMap::new(), habits: BTreeMap::new() }))
    }
}

/// The sets of an instance; `None` if one of its values is none.
fn sets(inst: &Instance) -> Option<Vec<&Elems>> {
    inst.1.iter().map(|v| if let Term::Set(set) = v { Some(set) } else { None }).collect()
}

/// The facts of an instance: the elements of its sets.
pub(crate) fn facts(inst: &Instance) -> usize {
    sets(inst).map_or(0, |sets| sets.iter().map(|set| set.len()).sum())
}

/// An instance as somebody remembers it who does not hold its sets.
pub(crate) struct Remembered(Symbol, Vec<Weak<Vec<Term>>>);

impl Remembered {
    /// `None` if one of the values of the instance is no set.
    pub fn of(inst: &Instance) -> Option<Remembered> {
        Some(Remembered(inst.0.clone(), sets(inst)?.into_iter().map(Arc::downgrade).collect()))
    }

    /// The instance, if its sets are still there.
    pub fn there(&self) -> Option<Instance> {
        let sets = self.1.iter().map(|set| Some(Term::Set(set.upgrade()?)));
        Some((self.0.clone(), sets.collect::<Option<_>>()?))
    }
}

fn address(p: &Symbol, sets: &[&Elems]) -> Address {
    (p.clone(), sets.iter().map(|set| Arc::as_ptr(set).cast::<Term>().addr()).collect())
}

impl<S: Clone, F: Clone> Known<S, F> {
    /// Takes the share out. What it says about the next instance stays, if it is of the last one.
    fn take(&mut self, key: &Address) -> Option<Share<S, F>> {
        let share = self.shares.remove(key)?;
        if let Some(Habit { last, .. }) = self.habits.get_mut(&key.0) {
            if matches!(last, Last::There(address) if address == key) {
                *last = Last::Gone(lock(&share.parts).verdict(share.facts));
            }
        }
        Some(share)
    }

    /// What a new instance of the predicate, with so many facts, is to begin with, by the ones before it.
    fn begin(&mut self, key: &Address, facts: usize) -> Parts<S, F> {
        let verdict = self.habits.get(&key.0).and_then(|habit| match &habit.last {
            Last::Gone(verdict) => Some(*verdict),
            Last::There(last) => self.shares.get(last).map(|share| lock(&share.parts).verdict(share.facts)),
        });
        let before = self.habits.get(&key.0).map_or(0, |habit| habit.row);
        let row = if verdict.is_some_and(|v| v.needed) { before + 1 } else { 0 };
        self.habits.insert(key.0.clone(), Habit { row, last: Last::There(key.clone()) });
        let likely = verdict.filter(|verdict| row >= IN_A_ROW && verdict.is_like(facts));
        let begun =
            likely.map(|verdict| Begun { before: Verdict { facts, ..verdict }, asked: BTreeSet::new() });
        Parts { begun, ..Parts::default() }
    }
}

impl<S: Clone, F: Clone> Shares<S, F> {
    /// The parts of the instance, and the facts it has: the elements of its sets. If it is new, those of sets that no
    /// task holds any more go first. `None` for an instance without sets, or with fewer facts than `least`. If `expect`, a new one begins
    /// with what the ones before it needed.
    pub fn of(&self, inst: &Instance, least: usize, expect: bool) -> Option<(Shared<Parts<S, F>>, usize)> {
        let sets = sets(inst).filter(|sets| !sets.is_empty())?;
        let facts = sets.iter().map(|set| set.len()).sum();
        if facts < least {
            return None;
        }
        let key = address(&inst.0, &sets);
        let mut known = lock(&self.0);
        if let Some(share) = known.shares.get(&key) {
            return Some((share.parts.clone(), facts));
        }
        let held = |share: &Share<S, F>| share.sets.iter().all(|set| set.strong_count() > 0);
        let gone: Vec<Address> =
            known.shares.iter().filter(|(_, share)| !held(share)).map(|(key, _)| key.clone()).collect();
        let gone: Vec<Option<Share<S, F>>> = gone.iter().map(|key| known.take(key)).collect();
        let parts = if expect { known.begin(&key, facts) } else { Parts::default() };
        let parts = Arc::new(Mutex::new(parts));
        let sets = sets.into_iter().map(Arc::downgrade).collect();
        known.shares.insert(key, Share { sets, facts, parts: parts.clone() });
        drop(known);
        // They may be large: not under the lock.
        drop(gone);
        Some((parts, facts))
    }

    /// The parts of an instance that is there as a whole, if it is counted what is asked of it.
    pub fn counting(&self, inst: &Instance) -> Option<Shared<Parts<S, F>>> {
        let key = address(&inst.0, &sets(inst)?);
        let parts = lock(&self.0).shares.get(&key)?.parts.clone();
        let counts = lock(&parts).counts();
        counts.then_some(parts)
    }

    /// The whole instance is wanted, so its parts are not needed any more.
    pub fn forget(&self, inst: &Instance) {
        let Some(sets) = sets(inst) else { return };
        let key = address(&inst.0, &sets);
        let mut known = lock(&self.0);
        let begun = known.shares.get(&key).is_some_and(|share| {
            let mut parts = lock(&share.parts);
            parts.needed |= parts.begun.is_none();
            parts.begun.is_some()
        });
        let gone = if begun { None } else { known.take(&key) };
        drop(known);
        drop(gone);
    }

    /// The number of instances of which there are parts.
    pub fn len(&self) -> usize {
        lock(&self.0).shares.values().filter(|share| lock(&share.parts).computed > 0).count()
    }
}
