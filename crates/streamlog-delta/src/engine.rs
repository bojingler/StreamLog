//! An engine evaluates batches of requests against `ext(p)`. It is the backend of the
//! obligation of specification §3.6, parts 1 to 3; part 4, the destination, is the task's.
//!
//! Evaluation is not a transition: it produces no event and changes nothing a program can
//! observe (§5.1, *Staging and commitment*, rule 2).

use crate::request::{Answer, Request, answer};
use std::collections::BTreeMap;
use std::sync::Arc;
use streamlog_core::{Symbol, Term};

/// `ext(p)` as rows of terms, ascending in the canonical order and without repetition.
pub type Rows = Arc<Vec<Vec<Term>>>;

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

    /// How the relation instances (specification v0.12, §3.6) that the engine asked for so
    /// far were computed.
    fn instances_computed(&self) -> Computed {
        Computed::default()
    }
}

/// How an engine's relation instances were computed.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct Computed {
    /// On the engine's device(s), from rules.
    pub on_device: usize,
    /// Of those, the ones with a component that took the dense plan.
    pub dense: usize,
    /// On the CPU, by the machine that runs the program.
    pub on_cpu: usize,
}

impl std::ops::Add for Computed {
    type Output = Computed;
    fn add(self, other: Computed) -> Computed {
        Computed {
            on_device: self.on_device + other.on_device,
            dense: self.dense + other.dense,
            on_cpu: self.on_cpu + other.on_cpu,
        }
    }
}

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

    /// The rules whose evaluation computes `ext(p)(V̄)` on a device, and the predicate of
    /// the rules that stands for `p[V̄]`: every instance it uses is a predicate of its own,
    /// and the sets it reads with `member` are tables. `None` if the instance needs what
    /// the rules cannot say (a value that the device does not compute, say); then
    /// [`rows`](Instances::rows) computes it.
    fn rules(&self, _p: &Symbol, _vs: &[Term]) -> Result<Option<(crate::datalog::Rules, Symbol)>, String> {
        Ok(None)
    }
}

/// What is kept for relation instances `p[V̄]` (`ext(p)(V̄)`, a store on a device), for as
/// long as the sets `V̄` are alive: while some task holds a set that asked for an instance, a
/// later request of it reads what is kept; once none does, it is released, before the next
/// instance is computed. A set equal to a released one is computed again when it is asked:
/// what is kept is a cache, and no answer depends on it. The key holds copies of the sets,
/// and the instance the sets of the tasks that asked through weak references only, so that
/// keeping an instance does not keep its sets alive.
pub struct Kept<V> {
    entries: BTreeMap<(Symbol, Vec<Term>), Held<V>>,
}

struct Held<V> {
    value: V,
    /// Per argument, the sets that asked for the instance with it.
    askers: Vec<Vec<std::sync::Weak<[Term]>>>,
}

impl<V> Default for Kept<V> {
    fn default() -> Kept<V> {
        Kept { entries: BTreeMap::new() }
    }
}

impl<V> Kept<V> {
    /// What is kept for `p[vs]`, if anything.
    pub fn get(&self, p: &Symbol, vs: &[Term]) -> Option<&V> {
        self.entries.get(&(p.clone(), vs.to_vec())).map(|h| &h.value)
    }

    pub fn contains(&self, p: &Symbol, vs: &[Term]) -> bool {
        self.get(p, vs).is_some()
    }

    /// What is kept for `p[vs]`, asked for with the sets `vs`: they keep it alive too.
    pub fn ask(&mut self, p: &Symbol, vs: &[Term]) -> Option<&V> {
        let held = self.entries.get_mut(&(p.clone(), vs.to_vec()))?;
        for (askers, v) in held.askers.iter_mut().zip(vs) {
            if let Term::Set(set) = v {
                if !askers.iter().any(|w| std::ptr::eq(w.as_ptr(), Arc::as_ptr(set))) {
                    askers.retain(|w| w.strong_count() > 0);
                    askers.push(Arc::downgrade(set));
                }
            }
        }
        Some(&held.value)
    }

    /// Keeps `value` for `p[vs]`, alive while the sets `vs` are.
    pub fn insert(&mut self, p: Symbol, vs: Vec<Term>, value: V) {
        let askers = vs
            .iter()
            .map(|v| match v {
                Term::Set(set) => vec![Arc::downgrade(set)],
                _ => Vec::new(),
            })
            .collect();
        let copies = vs
            .iter()
            .map(|v| if let Term::Set(set) = v { Term::Set(Arc::from(&set[..])) } else { v.clone() });
        self.entries.insert((p, copies.collect()), Held { value, askers });
    }

    /// Releases every instance one of whose sets no task holds; returns how many.
    pub fn release(&mut self) -> usize {
        let before = self.entries.len();
        self.entries.retain(|(_, vs), held| {
            held.askers
                .iter()
                .zip(vs)
                .all(|(askers, v)| !matches!(v, Term::Set(_)) || askers.iter().any(|w| w.strong_count() > 0))
        });
        before - self.entries.len()
    }

    /// The number of instances kept.
    pub fn len(&self) -> usize {
        self.entries.len()
    }

    pub fn is_empty(&self) -> bool {
        self.entries.is_empty()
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

/// Of several devices, the one on which `work` more units would be finished first:
/// `loads[i]` units are in flight on device `i`, which does `speeds[i]` units in the time
/// the first does one. The first of equals; with equal speeds and loads, the devices in
/// turn. Used by `xpu` for batches and by `datalog::evaluate_spread` for components.
pub fn earliest(loads: &[usize], speeds: &[f64], work: usize) -> usize {
    let finish = |i: usize| (loads[i] + work) as f64 / speeds[i];
    (1..loads.len().min(speeds.len())).fold(0, |best, i| if finish(i) < finish(best) { i } else { best })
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
    pub fn new(ext: BTreeMap<Symbol, Rows>) -> RowEngine {
        RowEngine { ext, instances: None }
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
