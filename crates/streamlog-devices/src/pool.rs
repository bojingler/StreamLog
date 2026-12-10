//! A pool of threads that live as long as the process: the workers of `cores`.
//!
//! `cores` cuts the work of a primitive into parts and runs them at the same time
//! ([`streamlog_delta::Workers`]). Threads started for every step cost more than the step
//! on a machine with many cores: one benchmark run on 128 threads started 82,668 of them,
//! and the system spent as much time as the program. The pool starts its threads once, at
//! its first use, and hands them the parts of every step.
//!
//! A part borrows the data of its step, which the threads of the pool outlive. That is
//! what needs `unsafe` here: [`Pool::run`] passes the borrowed function to the threads
//! with its lifetime erased, and does not return, nor unwind, before every part that a
//! thread took has returned. A thread looks at a step only to take a part of it, and takes
//! none once all are taken, so it does not call the function after `run` has returned.

use std::any::Any;
use std::collections::VecDeque;
use std::panic::{AssertUnwindSafe, catch_unwind, resume_unwind};
use std::sync::atomic::{AtomicUsize, Ordering};
use std::sync::{Arc, Condvar, Mutex, MutexGuard, OnceLock, PoisonError};
use streamlog_delta::Workers;

/// The function of the parts of a step, borrowed for as long as its [`Pool::run`] lasts.
#[derive(Clone, Copy)]
struct Parts(*const (dyn Fn(usize) + Sync + 'static));

// SAFETY: the function is `Sync`, so several threads may call it at once, and it is only
// called while the `run` that lent it waits (see the module documentation).
unsafe impl Send for Parts {}
// SAFETY: as for `Send`: sharing the pointer only lets threads call a `Sync` function, and
// only while the `run` that lent it waits.
unsafe impl Sync for Parts {}

/// One step: its parts, the next one to take, and how many have returned.
struct Step {
    parts: Parts,
    n: usize,
    next: AtomicUsize,
    done: Mutex<Done>,
    finished: Condvar,
}

/// The parts of a step that have returned, and the first panic among them.
#[derive(Default)]
struct Done {
    count: usize,
    panic: Option<Box<dyn Any + Send>>,
}

fn lock<T>(m: &Mutex<T>) -> MutexGuard<'_, T> {
    m.lock().unwrap_or_else(PoisonError::into_inner)
}

impl Step {
    fn exhausted(&self) -> bool {
        self.next.load(Ordering::Relaxed) >= self.n
    }

    /// Takes parts and runs them until none is left to take.
    fn work(&self) {
        loop {
            let k = self.next.fetch_add(1, Ordering::Relaxed);
            if k >= self.n {
                return;
            }
            // SAFETY: part `k` was not yet returned, so the `run` that lent the function
            // still waits for it, and the function is alive.
            let part = unsafe { &*self.parts.0 };
            let result = catch_unwind(AssertUnwindSafe(|| part(k)));
            let mut done = lock(&self.done);
            done.count += 1;
            if let Err(panic) = result {
                done.panic.get_or_insert(panic);
            }
            if done.count == self.n {
                self.finished.notify_all();
            }
        }
    }
}

/// What the threads of a pool share: the steps that have parts left, oldest first.
#[derive(Default)]
struct Shared {
    steps: Mutex<VecDeque<Arc<Step>>>,
    work: Condvar,
}

/// A fixed number of threads, started once, that run the parts of steps.
#[derive(Debug)]
pub struct Pool {
    threads: usize,
    shared: Arc<Shared>,
}

impl std::fmt::Debug for Shared {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.write_str("Shared")
    }
}

impl Pool {
    /// A pool of `threads` threads besides the callers of [`Pool::run`], which take parts
    /// of their own steps too. The threads end with the process.
    pub fn new(threads: usize) -> Pool {
        let shared = Arc::new(Shared::default());
        for i in 0..threads {
            let shared = shared.clone();
            std::thread::Builder::new()
                .name(format!("cores-{i}"))
                .spawn(move || serve(&shared))
                .expect("a thread of the pool starts");
        }
        Pool { threads, shared }
    }

    /// The threads of the pool, without the callers.
    pub fn threads(&self) -> usize {
        self.threads
    }
}

/// The loop of a thread of the pool: the oldest step with parts left, until none is left,
/// then the next; waiting while there is none.
fn serve(shared: &Shared) {
    loop {
        let step = {
            let mut steps = lock(&shared.steps);
            loop {
                while steps.front().is_some_and(|s| s.exhausted()) {
                    steps.pop_front();
                }
                if let Some(step) = steps.front() {
                    break step.clone();
                }
                steps = shared.work.wait(steps).unwrap_or_else(PoisonError::into_inner);
            }
        };
        step.work();
    }
}

impl Workers for Pool {
    fn run(&self, n: usize, part: &(dyn Fn(usize) + Sync)) {
        if n <= 1 || self.threads == 0 {
            (0..n).for_each(part);
            return;
        }
        let part: *const (dyn Fn(usize) + Sync + '_) = part;
        // SAFETY: only the lifetime changes, and the threads call the function only while
        // this call waits below (see the module documentation).
        let parts = Parts(unsafe {
            std::mem::transmute::<*const (dyn Fn(usize) + Sync + '_), *const (dyn Fn(usize) + Sync + 'static)>(
                part,
            )
        });
        let step = Arc::new(Step {
            parts,
            n,
            next: AtomicUsize::new(0),
            done: Mutex::new(Done::default()),
            finished: Condvar::new(),
        });
        lock(&self.shared.steps).push_back(step.clone());
        for _ in 1..n.min(self.threads + 1) {
            self.shared.work.notify_one();
        }
        // The caller takes parts too, so the step ends even when every thread of the pool
        // is busy with other steps, or when this is a part of another step.
        step.work();
        lock(&self.shared.steps).retain(|s| !Arc::ptr_eq(s, &step));
        let mut done = lock(&step.done);
        while done.count < n {
            done = step.finished.wait(done).unwrap_or_else(PoisonError::into_inner);
        }
        if let Some(panic) = done.panic.take() {
            drop(done);
            resume_unwind(panic);
        }
    }
}

/// The pool of the process, started at its first use: one thread for every core of the
/// machine but one, since the caller of a step takes parts too.
pub fn pool() -> Arc<Pool> {
    static POOL: OnceLock<Arc<Pool>> = OnceLock::new();
    POOL.get_or_init(|| {
        let cores = std::thread::available_parallelism().map_or(1, |n| n.get());
        Arc::new(Pool::new(cores.saturating_sub(1)))
    })
    .clone()
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::sync::atomic::AtomicU64;

    #[test]
    fn every_part_runs_once_and_run_waits_for_all() {
        let pool = Pool::new(3);
        for n in [0, 1, 2, 3, 4, 17, 1000] {
            let counts: Vec<AtomicU64> = (0..n).map(|_| AtomicU64::new(0)).collect();
            pool.run(n, &|k| {
                std::thread::yield_now();
                counts[k].fetch_add(1, Ordering::Relaxed);
            });
            assert!(counts.iter().all(|c| c.load(Ordering::Relaxed) == 1), "n = {n}");
        }
    }

    #[test]
    fn a_panic_of_a_part_is_passed_on_after_every_part_has_returned() {
        let pool = Pool::new(2);
        let returned = AtomicU64::new(0);
        let outcome = catch_unwind(AssertUnwindSafe(|| {
            pool.run(8, &|k| {
                if k == 5 {
                    panic!("part five");
                }
                std::thread::sleep(std::time::Duration::from_millis(2));
                returned.fetch_add(1, Ordering::Relaxed);
            })
        }));
        let panic = outcome.expect_err("the panic is passed on");
        assert_eq!(panic.downcast_ref::<&str>(), Some(&"part five"));
        assert_eq!(returned.load(Ordering::Relaxed), 7);
        // The pool still works.
        let sum = AtomicU64::new(0);
        pool.run(10, &|k| {
            sum.fetch_add(k as u64, Ordering::Relaxed);
        });
        assert_eq!(sum.load(Ordering::Relaxed), 45);
    }

    #[test]
    fn steps_inside_parts_and_steps_from_several_threads_finish() {
        let pool = Arc::new(Pool::new(2));
        let total = AtomicU64::new(0);
        std::thread::scope(|s| {
            for _ in 0..4 {
                s.spawn(|| {
                    pool.run(6, &|_| {
                        pool.run(5, &|k| {
                            total.fetch_add(k as u64, Ordering::Relaxed);
                        });
                    });
                });
            }
        });
        assert_eq!(total.load(Ordering::Relaxed), 4 * 6 * 10);
    }
}
