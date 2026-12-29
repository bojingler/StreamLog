//! An engine evaluates batches of requests against `ext(p)`. It is the backend of the
//! obligation of specification §3.6, parts 1 to 3; part 4, the destination, is the task's.
//!
//! Evaluation is not a transition: it produces no event and changes nothing a program can
//! observe (§5.1, *Staging and commitment*, rule 2).

use crate::pace::Work;
use crate::request::{Answer, Request, answer};
use crate::tuples::Extensions;
use std::collections::{BTreeMap, BTreeSet};
use std::sync::{Arc, Condvar, Mutex, MutexGuard, PoisonError};
use streamlog_core::{Symbol, Term};

/// `ext(p)` as rows of terms, ascending in the canonical order and without repetition.
pub use streamlog_core::Rows;

pub trait Engine: Send + Sync {
    /// The device this engine evaluates on, as the batch record names it.
    fn device(&self) -> &str;

    /// Evaluates the requests together, as one physical batch: one answer per request, in
    /// the order of the requests. An answer does not depend on the other requests of the
    /// batch. `Err` reports a failure of the device; it never stands for an empty answer.
    fn evaluate(&self, batch: &[Request]) -> Result<Vec<Answer>, String>;

    /// [`evaluate`](Engine::evaluate), and the device the batch was evaluated on, as the
    /// batch record names it (§5.1): `device()` for an engine on one device; an engine
    /// that chooses among several devices per batch names the one it chose.
    fn evaluate_on(&self, batch: &[Request]) -> (String, Result<Vec<Answer>, String>) {
        (self.device().to_string(), self.evaluate(batch))
    }

    /// How much work the batch is on this engine, if it can say so without evaluating it: not
    /// for a batch that names a relation instance, whose rows may have to be computed first.
    fn work(&self, _batch: &[Request]) -> Option<Work> {
        None
    }

    /// How the relation instances (specification v0.12, §3.6) that the engine asked for so
    /// far were computed.
    fn instances_computed(&self) -> Computed {
        Computed::default()
    }

    /// Memory is short: gives back what is only held to be quicker next time.
    fn spare(&self) {}
}

/// Whether an evaluation ended because a program has numbers, or more rows, than the 32 bits of a
/// device's columns hold (`docs/device-abi.md`, *Typed columns*). That is a limit, which the engine over
/// rows of terms does not have, and no failure of the device.
pub fn is_a_limit(why: &str) -> bool {
    ["32 bits", "has no code", "too large for the device"].iter().any(|limit| why.contains(limit))
}

/// How an engine's relation instances were computed.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct Computed {
    /// On the engine's device(s), from rules.
    pub on_device: usize,
    /// Of those, the ones with a component that took the dense plan.
    pub dense: usize,
    /// Of those on the device, the ones of which only the rows that requests asked for were computed ([`crate::demand`]).
    pub in_part: usize,
    /// Of those on the device, the ones that read only a part of a recursion below them, which was computed for that.
    pub through: usize,
    /// Those that were not computed, but followed from the one before, which had almost the same sets ([`crate::follow`]).
    pub followed: usize,
    /// On the CPU, by the machine that runs the program.
    pub on_cpu: usize,
}

impl std::ops::Add for Computed {
    type Output = Computed;
    fn add(self, other: Computed) -> Computed {
        Computed {
            on_device: self.on_device + other.on_device,
            dense: self.dense + other.dense,
            in_part: self.in_part + other.in_part,
            through: self.through + other.through,
            followed: self.followed + other.followed,
            on_cpu: self.on_cpu + other.on_cpu,
        }
    }
}

/// A relation instance `p[V̄]` (specification v0.12, §3.6): the predicate and the values at
/// its relation positions, in order.
pub type Instance = (Symbol, Vec<Term>);

/// The relation instances `p[V̄]` of specification v0.12 (§3.6). A predicate with
/// relation positions, or one that reaches such a predicate, has no extension at load:
/// its extension depends on the sets a query passes, and is computed when a request asks.
/// The machine that runs the program supplies them; an engine keeps what it made of them.
pub trait Instances: Send + Sync {
    /// The relation positions of `p`, ascending, if its extension is computed at the
    /// request (none for a predicate that only reaches relation positions); `None` if `p`
    /// is not such a predicate.
    fn inputs(&self, p: &Symbol) -> Option<Vec<usize>>;

    /// `ext(p)(V̄)` at the values `vs` of its relation positions: the tuples at its other
    /// positions, distinct and ascending in the canonical order.
    fn rows(&self, p: &Symbol, vs: &[Term]) -> Result<Rows, String>;

    /// The rules whose evaluation computes an instance on a device: every instance it uses is
    /// a predicate of its own, and the sets it reads with `member` are tables. An instance
    /// that `known` says is there (another evaluation left its rows on the device) is read and
    /// not computed; it is asked once about each instance that several others may use. `None`
    /// if the instance needs what the rules cannot say (a value that the device does not
    /// compute, say); then [`rows`](Instances::rows) computes it.
    fn rules(
        &self,
        _inst: &Instance,
        _known: &mut dyn FnMut(&Instance) -> bool,
    ) -> Result<Option<InstanceRules>, String> {
        Ok(None)
    }
}

/// A relation instance as rules ([`Instances::rules`]).
#[derive(Clone, Debug, Default)]
pub struct InstanceRules {
    /// The rules; [`Rules::given`](crate::datalog::Rules::given) names the instances that are
    /// known.
    pub rules: crate::datalog::Rules,
    /// The instances that the rules compute and that are worth keeping, each with the
    /// predicate of the rules that stands for it: first the one asked for, then those that
    /// other instances may use too.
    pub made: Vec<(Symbol, Instance)>,
    /// The known instances, each with the predicate of the rules that stands for it, in the
    /// order in which `known` was asked about them.
    pub given: Vec<(Symbol, Instance)>,
    /// The predicates of the rules whose extensions belong to the load: they are not computed in part.
    pub at_load: BTreeSet<Symbol>,
    /// The tables that the rules have of set values, each with its set and what it takes of the elements.
    pub sets: BTreeMap<Symbol, crate::elements::Elements>,
}

/// What is kept for relation instances `p[V̄]` (`ext(p)(V̄)`, a store on a device), for as
/// long as the sets `V̄` are alive: while some task holds a set that asked for an instance, a
/// later request of it reads what is kept; once none does, it is released, before the next
/// instance is computed. A set equal to a released one is computed again when it is asked:
/// what is kept is a cache, and no answer depends on it. The key holds copies of the sets,
/// and the instance the sets of the tasks that asked through weak references only, so that
/// keeping an instance does not keep its sets alive.
///
/// An instance that no request asked for, but the computation of another one, is kept *aside*:
/// all of these together only up to a size, and beyond it the ones that were not read for
/// the longest time go first. They may be far larger than what was asked for (a closure, of
/// which the request wanted one number), and a program that holds many sets has no other
/// bound on them.
pub struct Kept<V> {
    entries: BTreeMap<Instance, Held<V>>,
    /// Counts the reads, to tell which instance was read last.
    clock: u64,
}

struct Held<V> {
    value: V,
    /// Per argument, the sets that asked for the instance with it.
    askers: Vec<Vec<std::sync::Weak<Vec<Term>>>>,
    /// Of an instance kept aside, its size.
    aside: Option<usize>,
    /// When it was read last, by the clock.
    read: u64,
}

/// Whether the entry was asked for with the sets of `inst` themselves.
fn known<V>((key, held): (&Instance, &Held<V>), inst: &Instance) -> bool {
    let same = |(askers, v): (&Vec<std::sync::Weak<Vec<Term>>>, &Term)| match v {
        Term::Set(set) => askers.iter().any(|w| std::ptr::eq(w.as_ptr(), Arc::as_ptr(set))),
        _ => false,
    };
    !inst.1.is_empty()
        && key.0 == inst.0
        && held.askers.len() == inst.1.len()
        && held.askers.iter().zip(&inst.1).all(same)
}

impl<V> Default for Kept<V> {
    fn default() -> Kept<V> {
        Kept { entries: BTreeMap::new(), clock: 0 }
    }
}

impl<V> Kept<V> {
    pub fn contains(&self, inst: &Instance) -> bool {
        self.entries.contains_key(inst)
    }

    /// Whether it was asked for with these very sets, not only with equal ones: quick to see, where to compare two sets takes a look at each element.
    pub fn knows(&self, inst: &Instance) -> bool {
        self.entries.iter().any(|entry| known(entry, inst))
    }

    fn held(&mut self, inst: &Instance) -> Option<&mut Held<V>> {
        if self.knows(inst) {
            self.entries.iter_mut().find(|(key, held)| known((key, held), inst)).map(|(_, held)| held)
        } else {
            self.entries.get_mut(inst)
        }
    }

    /// What is kept for the instance, read with the sets of `inst`: they keep it alive too.
    pub fn read(&mut self, inst: &Instance) -> Option<&V> {
        self.clock += 1;
        let clock = self.clock;
        let held = self.held(inst)?;
        held.read = clock;
        for (askers, v) in held.askers.iter_mut().zip(&inst.1) {
            if let Term::Set(set) = v {
                if !askers.iter().any(|w| std::ptr::eq(w.as_ptr(), Arc::as_ptr(set))) {
                    askers.retain(|w| w.strong_count() > 0);
                    askers.push(Arc::downgrade(set));
                }
            }
        }
        Some(&held.value)
    }

    /// As [`read`](Kept::read), by a request: the instance is not aside any more.
    pub fn ask(&mut self, inst: &Instance) -> Option<&V> {
        if let Some(held) = self.held(inst) {
            held.aside = None;
        }
        self.read(inst)
    }

    /// Keeps `value` for the instance, alive while its sets are; `aside` with a size if no
    /// request asked for it.
    pub fn insert(&mut self, inst: &Instance, value: V, aside: Option<usize>) {
        let (p, vs) = inst;
        let askers = vs
            .iter()
            .map(|v| match v {
                Term::Set(set) => vec![Arc::downgrade(set)],
                _ => Vec::new(),
            })
            .collect();
        let copies = vs
            .iter()
            .map(|v| if let Term::Set(set) = v { Term::Set(Arc::new(set.to_vec())) } else { v.clone() });
        self.clock += 1;
        let held = Held { value, askers, aside, read: self.clock };
        self.entries.insert((p.clone(), copies.collect()), held);
    }

    /// Takes out every instance one of whose sets no task holds.
    pub fn release(&mut self) -> Vec<V> {
        self.take(|(_, vs), held| {
            held.askers
                .iter()
                .zip(vs)
                .any(|(askers, v)| matches!(v, Term::Set(_)) && askers.iter().all(|w| w.strong_count() == 0))
        })
    }

    /// Takes out instances kept aside, those read the longest time ago first, until the
    /// others of them have `limit` elements at most.
    pub fn trim(&mut self, limit: usize) -> Vec<V> {
        let mut aside: Vec<(u64, usize)> =
            self.entries.values().filter_map(|held| Some((held.read, held.aside?))).collect();
        aside.sort_unstable();
        let mut size: usize = aside.iter().map(|(_, size)| size).sum();
        let mut before = 0;
        for (read, of) in aside {
            if size <= limit {
                break;
            }
            size -= of;
            before = read;
        }
        self.take(|_, held| held.aside.is_some() && held.read <= before)
    }

    fn take(&mut self, gone: impl Fn(&Instance, &Held<V>) -> bool) -> Vec<V> {
        let gone: Vec<Instance> = self
            .entries
            .iter()
            .filter(|(inst, held)| gone(inst, held))
            .map(|(inst, _)| inst.clone())
            .collect();
        gone.iter().filter_map(|inst| self.entries.remove(inst)).map(|held| held.value).collect()
    }

    /// The number of instances kept.
    pub fn len(&self) -> usize {
        self.entries.len()
    }

    pub fn is_empty(&self) -> bool {
        self.entries.is_empty()
    }
}

/// The instances that several threads ask for ([`Kept`]). One is computed outside the lock,
/// by the first thread that asks; whoever asks for the same one meanwhile, or for one that
/// needs it, waits for it, and everybody else goes on.
pub struct Cache<V> {
    state: Mutex<State<V>>,
    /// Something was kept, or a computation ended.
    changed: Condvar,
    /// The size of the instances kept aside, at most.
    limit: usize,
}

struct State<V> {
    kept: Kept<V>,
    /// The instances that a thread is computing.
    computing: BTreeSet<Instance>,
    /// How many instances were kept so far.
    made: u64,
}

impl<V: Clone> Cache<V> {
    pub fn new(limit: usize) -> Cache<V> {
        let state = State { kept: Kept::default(), computing: BTreeSet::new(), made: 0 };
        Cache { state: Mutex::new(state), changed: Condvar::new(), limit }
    }

    fn lock(&self) -> MutexGuard<'_, State<V>> {
        self.state.lock().unwrap_or_else(PoisonError::into_inner)
    }

    /// The number of instances kept.
    pub fn len(&self) -> usize {
        self.lock().kept.len()
    }

    pub fn is_empty(&self) -> bool {
        self.len() == 0
    }

    /// What is kept for the instance, for the computation of another one.
    pub fn read(&self, inst: &Instance) -> Option<V> {
        self.lock().kept.read(inst).cloned()
    }

    /// Whether it is kept, and was asked for with these very sets.
    pub fn knows(&self, inst: &Instance) -> bool {
        self.lock().kept.knows(inst)
    }

    /// What is kept for the instance, for a request.
    pub fn there(&self, inst: &Instance) -> Option<V> {
        self.lock().kept.ask(inst).cloned()
    }

    /// What is kept for the instance, for a request; if nothing is, it is computed now, by what
    /// [`claim`](Cache::claim) plans.
    pub fn ask<T>(
        &self,
        inst: &Instance,
        plan: impl Fn() -> Result<(T, Vec<Instance>), String>,
        compute: impl FnOnce(T, &Claim<'_, V>) -> Result<V, String>,
    ) -> Result<V, String> {
        match self.claim(inst, plan)? {
            Claimed::Kept(value) => Ok(value),
            Claimed::Planned(planned, claim) => compute(planned, &claim),
        }
    }

    /// What is kept for the instance, for a request; or if nothing is, the plan of its computation, and
    /// the claim on what that makes. What belongs to sets that no task holds any more goes first.
    ///
    /// `plan` says what is to be done, given what is kept ([`read`](Cache::read)), and which
    /// instances that makes; it may be asked again if they have changed. The caller computes them, on
    /// this thread, and keeps what it makes through the [`Claim`]. The lock is held during
    /// neither. No thread waits while it has a
    /// claim, so none waits for ever; a computation that fails or panics gives its claim back,
    /// and those who waited try for themselves.
    pub fn claim<T>(
        &self,
        inst: &Instance,
        plan: impl Fn() -> Result<(T, Vec<Instance>), String>,
    ) -> Result<Claimed<'_, V, T>, String> {
        loop {
            let mut state = self.lock();
            loop {
                if let Some(value) = state.kept.ask(inst) {
                    return Ok(Claimed::Kept(value.clone()));
                }
                if !state.computing.contains(inst) {
                    break;
                }
                state = self.changed.wait(state).unwrap_or_else(PoisonError::into_inner);
            }
            let made = state.made;
            drop(state);
            let (planned, makes) = plan()?;
            let mut state = self.lock();
            if state.made != made && makes.iter().any(|i| state.kept.contains(i)) {
                // Kept since the plan was made: a plan that reads it does less.
                continue;
            }
            let in_work = |state: &State<V>| makes.iter().any(|i| state.computing.contains(i));
            if in_work(&state) {
                drop(self.changed.wait_while(state, |state| in_work(state)));
                continue;
            }
            let released = state.kept.release();
            state.computing.extend(makes.iter().cloned());
            drop(state);
            // What is released may be large: not under the lock.
            drop(released);
            return Ok(Claimed::Planned(planned, Claim { cache: self, makes }));
        }
    }
}

/// What a [`Cache`] says to a request.
pub enum Claimed<'c, V: Clone, T> {
    Kept(V),
    /// It is to be computed, by this plan.
    Planned(T, Claim<'c, V>),
}

/// The instances that a thread is computing for a [`Cache`].
pub struct Claim<'c, V: Clone> {
    cache: &'c Cache<V>,
    makes: Vec<Instance>,
}

impl<V: Clone> Claim<'_, V> {
    /// Keeps what was computed for an instance; `aside` with a size if no request asked for
    /// it. Whoever waits for it goes on.
    pub fn keep(&self, inst: &Instance, value: V, aside: Option<usize>) {
        let mut state = self.cache.lock();
        state.kept.insert(inst, value, aside);
        state.made += 1;
        state.computing.remove(inst);
        let trimmed = if aside.is_some() { state.kept.trim(self.cache.limit) } else { Vec::new() };
        drop(state);
        self.cache.changed.notify_all();
        drop(trimmed);
    }
}

impl<V: Clone> Drop for Claim<'_, V> {
    fn drop(&mut self) {
        let mut state = self.cache.lock();
        for inst in &self.makes {
            state.computing.remove(inst);
        }
        drop(state);
        self.cache.changed.notify_all();
    }
}

/// Where a request reads its rows: an extension computed at load, or an instance computed
/// at the request (`Some` with its values and the request over its own columns).
pub(crate) fn instance_of(
    request: &Request,
    at_load: bool,
    instances: Option<&Arc<dyn Instances>>,
) -> Result<Option<(Vec<Term>, Request)>, String> {
    if at_load {
        return Ok(None);
    }
    match instances.and_then(|i| i.inputs(&request.pred)) {
        Some(inputs) => request.at_instance(&inputs).map(Some),
        None => Err(format!("`{}` has no extension: it is not GPU-eligible", request.pred)),
    }
}

impl std::fmt::Debug for dyn Engine {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(f, "the engine on `{}`", self.device())
    }
}

/// The engine that reads `ext(p)` as rows of terms on the CPU, request by request. It
/// follows the definition directly and is the oracle for the engines that run on a device.
pub struct RowEngine {
    ext: BTreeMap<Symbol, Rows>,
    instances: Option<Arc<dyn Instances>>,
}

impl RowEngine {
    /// `ext` maps every GPU-eligible predicate to its extension.
    pub fn new(ext: Extensions) -> RowEngine {
        RowEngine { ext: ext.iter().map(|(p, t)| (p.clone(), t.terms())).collect(), instances: None }
    }

    /// The engine that also answers requests on the relation instances of `instances`.
    pub fn with_instances(mut self, instances: Option<Arc<dyn Instances>>) -> RowEngine {
        self.instances = instances;
        self
    }
}

impl Engine for RowEngine {
    fn device(&self) -> &str {
        "rows"
    }

    fn evaluate(&self, batch: &[Request]) -> Result<Vec<Answer>, String> {
        batch
            .iter()
            .map(|request| {
                let rows = self.ext.get(&request.pred);
                match instance_of(request, rows.is_some(), self.instances.as_ref())? {
                    None => Ok(answer(request, rows.expect("an extension at load"))),
                    Some((vs, at)) => {
                        let instances = self.instances.as_ref().expect("instances");
                        Ok(answer(&at, &instances.rows(&request.pred, &vs)?))
                    }
                }
            })
            .collect()
    }
}
