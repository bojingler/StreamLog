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
