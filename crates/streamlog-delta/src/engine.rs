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
}

impl RowEngine {
    /// `ext` maps every GPU-eligible predicate to its extension.
    pub fn new(ext: BTreeMap<Symbol, Rows>) -> RowEngine {
        RowEngine { ext }
    }
}

impl Engine for RowEngine {
    fn device(&self) -> &str {
        "rows"
    }

    fn evaluate(&self, batch: &[Request]) -> Result<Vec<Answer>, String> {
        batch
            .iter()
            .map(|request| match self.ext.get(&request.pred) {
                Some(rows) => Ok(answer(request, rows)),
                None => Err(format!("`{}` has no extension: it is not GPU-eligible", request.pred)),
            })
            .collect()
    }
}
