//! `xpu`: every device of the machine at once (Stage 4; CHANGELOG, Gate 4).
//!
//! A composite engine. It holds an engine on each of its members and evaluates every batch,
//! whole, on one of them. A batch is never split between devices: the batch record names
//! the device of each physical evaluation (§5.1), and a shared batch must be one
//! evaluation. Every member is a conforming device, so no answer depends on the route
//! (Theorem 4(a), and the backend obligation of §3.6); the batch record names the member
//! that evaluated the batch, never `xpu`.
//!
//! **The route.** Each member has a speed: how much work it does in the time `cores`, the
//! first member, does as much ([`crate::xpu_speeds`] measures them once per process). A
//! batch goes to the member where it would be finished first, counting the requests
//! already in flight there ([`streamlog_delta::engine::earliest`]). So a slow member gets
//! a batch only while the fast ones have enough work in flight; on the development
//! machine, where `cores` was the fastest device at every size measured, that means
//! rarely. [`Route::Each`] sends the batches to the members in turn, for tests that must
//! reach every member.

use std::sync::atomic::{AtomicUsize, Ordering};
use std::sync::{Arc, Mutex, PoisonError};
use streamlog_delta::engine::earliest;
use streamlog_delta::{Answer, Engine, Request};

/// How a batch is given to a member.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Route {
    /// Where it would be finished first, by the speeds and the requests in flight.
    Finish,
    /// The members in turn, whatever they are doing.
    Each,
}

pub struct Xpu {
    engines: Vec<Arc<dyn Engine>>,
    speeds: Vec<f64>,
    /// The requests in flight on each member.
    loads: Mutex<Vec<usize>>,
    route: Route,
    /// The next member of [`Route::Each`].
    turn: AtomicUsize,
}

/// Counts the requests of a batch in flight on a member until it is dropped, also when the
/// member panics.
struct Flight<'a> {
    loads: &'a Mutex<Vec<usize>>,
    member: usize,
    work: usize,
}

impl Drop for Flight<'_> {
    fn drop(&mut self) {
        self.loads.lock().unwrap_or_else(PoisonError::into_inner)[self.member] -= self.work;
    }
}

impl Xpu {
    /// A composite of `members`, each with its speed relative to the first; the first is
    /// taken among equals. A speed that is not a positive number counts as the smallest one.
    pub fn new(members: Vec<(Arc<dyn Engine>, f64)>, route: Route) -> Result<Xpu, String> {
        if members.is_empty() {
            return Err("`xpu` needs at least one member".into());
        }
        let (engines, speeds): (Vec<_>, Vec<_>) = members
            .into_iter()
            .map(|(engine, speed)| {
                (engine, if speed.is_finite() && speed > 0.0 { speed } else { f64::MIN_POSITIVE })
            })
            .unzip();
        let loads = Mutex::new(vec![0; engines.len()]);
        Ok(Xpu { engines, speeds, loads, route, turn: AtomicUsize::new(0) })
    }

    /// The devices of the members, in the order of preference.
    pub fn members(&self) -> Vec<&str> {
        self.engines.iter().map(|e| e.device()).collect()
    }

    /// The member for a batch of `work` requests, already counted as busy with it.
    fn take(&self, work: usize) -> Flight<'_> {
        let mut loads = self.loads.lock().unwrap_or_else(PoisonError::into_inner);
        let member = match self.route {
            Route::Each => self.turn.fetch_add(1, Ordering::Relaxed) % self.engines.len(),
            Route::Finish => earliest(&loads, &self.speeds, work),
        };
        loads[member] += work;
        Flight { loads: &self.loads, member, work }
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
        let flight = self.take(batch.len().max(1));
        self.engines[flight.member].evaluate_on(batch)
    }

    fn instances_computed(&self) -> streamlog_delta::Computed {
        self.engines.iter().map(|e| e.instances_computed()).fold(Default::default(), |a, b| a + b)
    }
}
