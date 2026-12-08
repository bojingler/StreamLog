//! `xpu`: every device of the machine at once (ROADMAP, Stage 4).
//!
//! A composite engine. It holds an engine on each of its members and evaluates every batch,
//! whole, on one of them. A batch is never split between devices: the batch record names
//! the device of each physical evaluation (§5.1), and a shared batch must be one
//! evaluation. Every member is a conforming device, so no answer depends on the route
//! (Theorem 4(a), and the backend obligation of §3.6); the batch record names the member
//! that evaluated the batch, never `xpu`.
//!
//! **The route.** The members are kept in an order of preference: `cores`, then the GPUs
//! that open on this machine (`metal`, `opencl`, `cuda`). A batch goes to the first member
//! with no batch in flight; when every member has one, to the member with the fewest. So
//! a stream of batches one after the other runs on `cores`, the fastest device of the
//! development machine at every size measured, and a GPU takes a batch while `cores` is
//! busy with another. [`Route::Each`] sends the batches to the members in turn, for tests
//! that must reach every member.

use std::sync::Arc;
use std::sync::atomic::{AtomicUsize, Ordering};
use streamlog_delta::{Answer, Engine, Request};

/// How a batch is given to a member.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Route {
    /// The first member that is free, else the least busy.
    Free,
    /// The members in turn, whatever they are doing.
    Each,
}

pub struct Xpu {
    members: Vec<Member>,
    route: Route,
    /// The next member of [`Route::Each`].
    turn: AtomicUsize,
}

struct Member {
    engine: Arc<dyn Engine>,
    /// The batches it is evaluating.
    in_flight: AtomicUsize,
}

/// Counts a batch in flight on a member until it is dropped, also when the member panics.
struct Flight<'a>(&'a AtomicUsize);

impl Drop for Flight<'_> {
    fn drop(&mut self) {
        self.0.fetch_sub(1, Ordering::SeqCst);
    }
}

impl Xpu {
    /// A composite of `members`, in the order of preference.
    pub fn new(members: Vec<Arc<dyn Engine>>, route: Route) -> Result<Xpu, String> {
        if members.is_empty() {
            return Err("`xpu` needs at least one member".into());
        }
        let members =
            members.into_iter().map(|engine| Member { engine, in_flight: AtomicUsize::new(0) }).collect();
        Ok(Xpu { members, route, turn: AtomicUsize::new(0) })
    }

    /// The devices of the members, in the order of preference.
    pub fn members(&self) -> Vec<&str> {
        self.members.iter().map(|m| m.engine.device()).collect()
    }

    /// The member for the next batch, already counted as busy: the caller holds a
    /// [`Flight`] on it while the batch is evaluated.
    fn take(&self) -> &Member {
        let member = match self.route {
            Route::Each => &self.members[self.turn.fetch_add(1, Ordering::Relaxed) % self.members.len()],
            Route::Free => {
                // Claiming a free member is one atomic step: two batches never both take it.
                let claimed = |m: &&Member| {
                    m.in_flight.compare_exchange(0, 1, Ordering::SeqCst, Ordering::SeqCst).is_ok()
                };
                if let Some(free) = self.members.iter().find(claimed) {
                    return free;
                }
                // The first of the least busy (`min_by_key` keeps the first of equals).
                self.members.iter().min_by_key(|m| m.in_flight.load(Ordering::SeqCst)).expect("a member")
            }
        };
        member.in_flight.fetch_add(1, Ordering::SeqCst);
        member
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
        let member = self.take();
        let _flight = Flight(&member.in_flight);
        member.engine.evaluate_on(batch)
    }
}
