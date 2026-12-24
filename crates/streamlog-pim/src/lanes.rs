//! The run queues of the workers.
//!
//! Every worker has a queue of its own, a *lane*. The tasks that its turns make runnable
//! (spawned, or woken by a message or a value) go to the back of it, and it takes its next
//! task from the front, so that workers that all have work do not meet at one lock. What
//! other threads make runnable (an input, an answer of a device) goes to the shared queue of
//! [`crate::rt`], which also keeps the jobs of or-parallel searches and what is needed to
//! sleep, to pause and to collect.
//!
//! **Fairness** (§5, F2: every runnable task is eventually scheduled). Each queue is first-in
//! first-out, and a worker serves its own at every turn. A worker whose own queue is empty takes
//! from the shared one and then from the others, always from the front. And every worker serves
//! another queue first now and then ([`elsewhere`]), so that the tasks of a worker that is
//! held up in a long step are reached although no other worker runs out of work.
//!
//! **Waking.** A worker that finds nothing sleeps (`Shared::next_work`). One that queues a
//! task calls a sleeper, but not at once if it is the only task in its lane: most often the
//! task that sent the message or the value is about to wait, and its worker takes the new one
//! itself, sooner than a thread wakes up. The worker calls after a few more transitions,
//! or before one that may take long or may itself wait ([`overdue`]).

use crate::rt::lock;
use crate::sync::{AtomicU64, Latch, Ordering};
use crate::task::Task;
use std::cell::Cell;
use std::collections::VecDeque;

/// A worker's queue. On a cache line of its own, since each is written by another worker.
#[repr(align(128))]
pub struct Lane {
    tasks: Latch<VecDeque<Box<Task>>>,
    /// The number of tasks: written under the lock, read without it.
    len: AtomicU64,
}

impl Lane {
    pub fn new() -> Lane {
        Lane { tasks: Latch::new(VecDeque::new()), len: AtomicU64::new(0) }
    }

    pub fn is_empty(&self) -> bool {
        self.len.load(Ordering::SeqCst) == 0
    }

    /// Puts `task` at the back; how many tasks there are now.
    pub fn push(&self, task: Box<Task>) -> usize {
        self.with(|tasks| {
            tasks.push_back(task);
            tasks.len()
        })
    }

    /// The task at the front.
    pub fn pop(&self) -> Option<Box<Task>> {
        if self.is_empty() { None } else { self.with(VecDeque::pop_front) }
    }

    /// Puts `task` at the back and takes the one at the front, which is `task` if there is no
    /// other; and whether tasks are left.
    pub fn exchange(&self, task: Box<Task>) -> (Option<Box<Task>>, bool) {
        self.with(|tasks| {
            tasks.push_back(task);
            (tasks.pop_front(), !tasks.is_empty())
        })
    }

    /// The front half of the tasks, at least one if there is any and at most `most`.
    pub fn half(&self, most: usize) -> VecDeque<Box<Task>> {
        if self.is_empty() {
            return VecDeque::new();
        }
        self.with(|tasks| {
            let n = tasks.len().div_ceil(2).min(most);
            tasks.drain(..n).collect()
        })
    }

    /// Puts `more` at the back.
    pub fn append(&self, mut more: VecDeque<Box<Task>>) {
        if !more.is_empty() {
            self.with(|tasks| tasks.append(&mut more));
        }
    }

    /// Something done with the tasks under the lock.
    pub fn with<T>(&self, f: impl FnOnce(&mut VecDeque<Box<Task>>) -> T) -> T {
        let mut tasks = lock(&self.tasks);
        let result = f(&mut tasks);
        self.len.store(tasks.len() as u64, Ordering::SeqCst);
        result
    }
}

/// What a thread knows of itself.
struct Here {
    /// The number of its lane, if it is a worker.
    lane: Cell<Option<usize>>,
    /// It is in a turn of a task.
    turn: Cell<bool>,
    /// The transitions it may still take before it calls a sleeper for the task that it has
    /// queued; 0 when no call is due.
    grace: Cell<u32>,
    /// The turns it has taken work for, to serve another queue now and then.
    ticks: Cell<usize>,
}

crate::sync::thread_local! {
    // Loom's macro takes no `const` block.
    #[allow(clippy::missing_const_for_thread_local)]
    static HERE: Here = Here {
        lane: Cell::new(None),
        turn: Cell::new(false),
        grace: Cell::new(0),
        ticks: Cell::new(0),
    }
}

/// How many transitions a worker takes before it calls a sleeper for a task it queued.
const GRACE: u32 = 8;

/// Every how many turns a worker serves another queue first.
const ROUND: usize = 16;

/// The calling thread is the worker with this number.
pub fn enter(number: usize) {
    HERE.with(|here| here.lane.set(Some(number)));
}

/// The lane of the calling thread, if it is a worker.
pub fn mine() -> Option<usize> {
    HERE.with(|here| here.lane.get())
}

/// A turn of a task begins or ends. No call is due at either end: the worker looks at its lane
/// itself.
pub fn turn(on: bool) {
    HERE.with(|here| {
        here.turn.set(on);
        here.grace.set(0);
    });
}

/// The calling worker has queued the only task of its lane: whether it need not call a
/// sleeper now, because it is in a turn and will (`overdue`).
pub fn may_defer() -> bool {
    HERE.with(|here| {
        let turn = here.turn.get();
        if turn && here.grace.get() == 0 {
            here.grace.set(GRACE);
        }
        turn
    })
}

/// Before a transition, which is `short` if it surely neither takes long nor waits: whether a
/// call that was put off is due now.
#[inline]
pub fn overdue(short: bool) -> bool {
    HERE.with(|here| {
        let left = here.grace.get();
        if left == 0 {
            return false;
        }
        here.grace.set(if short { left - 1 } else { 0 });
        !short || left == 1
    })
}

/// Which queue to serve before one's own at this turn, if any.
pub enum Elsewhere {
    Shared,
    Lane(usize),
}

/// Counts a turn of the worker `me` of `lanes`: every [`ROUND`] turns it serves the shared queue
/// first, and halfway between one of the other lanes, each in its turn.
pub fn elsewhere(me: usize, lanes: usize) -> Option<Elsewhere> {
    let tick = HERE.with(|here| {
        here.ticks.set(here.ticks.get().wrapping_add(1));
        here.ticks.get()
    });
    match tick % ROUND {
        0 => Some(Elsewhere::Shared),
        n if n == ROUND / 2 && lanes > 1 => {
            Some(Elsewhere::Lane((me + 1 + (tick / ROUND) % (lanes - 1)) % lanes))
        }
        _ => None,
    }
}

#[cfg(all(test, not(loom)))]
mod tests {
    use super::*;

    /// F2 across the queues: whatever the worker, every other queue is served first again and
    /// again, after a number of turns that depends only on the number of workers.
    #[test]
    fn every_other_queue_has_its_turn() {
        for lanes in [1, 2, 3, 7, 16] {
            for me in 0..lanes {
                let mut seen = vec![0; lanes];
                let mut shared = 0;
                for _ in 0..ROUND * lanes {
                    match elsewhere(me, lanes) {
                        Some(Elsewhere::Lane(other)) => seen[other] += 1,
                        Some(Elsewhere::Shared) => shared += 1,
                        None => {}
                    }
                }
                assert_eq!(shared, lanes);
                assert_eq!(seen[me], 0, "its own is served at every other turn");
                assert!((0..lanes).all(|other| other == me || seen[other] > 0), "{me} of {lanes}: {seen:?}");
            }
        }
    }

    /// A call that was put off comes after a few short steps, or before a long one, and once.
    #[test]
    fn a_call_is_put_off_only_for_a_moment() {
        assert!(!may_defer(), "outside of a turn nothing is put off");
        turn(true);
        assert!(!overdue(true));
        assert!(may_defer());
        assert_eq!((0..100).filter(|_| overdue(true)).count(), 1);
        assert!(may_defer());
        assert!(overdue(false));
        assert!(!overdue(false));
        assert!(may_defer());
        turn(false);
        assert!(!overdue(false), "the end of a turn settles it");
    }
}
