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
//!
//! To wake a thread takes a call of the system and some microseconds, about as long as a
//! small part takes. So [`Pool::run`] does not wake a thread for every part: it wakes two,
//! and a thread that comes wakes two more while parts are left that nobody took. All of a
//! large pool are at work after a few such rounds, the caller begins its first part at once,
//! and a step that a few threads finish wakes few.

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

/// One step: its parts, the next one to take, and how many have not returned.
struct Step {
    parts: Parts,
    n: usize,
    next: AtomicUsize,
    left: AtomicUsize,
    /// The first panic among the parts.
    panic: Mutex<Option<Box<dyn Any + Send>>>,
    /// Whether every part has returned.
    done: Mutex<bool>,
    finished: Condvar,
}

fn lock<T>(m: &Mutex<T>) -> MutexGuard<'_, T> {
    m.lock().unwrap_or_else(PoisonError::into_inner)
}

impl Step {
    /// The parts that nobody took yet.
    fn untaken(&self) -> usize {
        self.n.saturating_sub(self.next.load(Ordering::Relaxed))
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
            if let Err(panic) = catch_unwind(AssertUnwindSafe(|| part(k))) {
                lock(&self.panic).get_or_insert(panic);
            }
            // The part that returns last has seen what the others wrote (`AcqRel`), and the
            // caller sees it through the lock.
            if self.left.fetch_sub(1, Ordering::AcqRel) == 1 {
                *lock(&self.done) = true;
                self.finished.notify_all();
            }
        }
    }

    /// Returns when every part has.
    fn wait(&self) {
        let mut done = lock(&self.done);
        while !*done {
            done = self.finished.wait(done).unwrap_or_else(PoisonError::into_inner);
        }
    }
}

/// What the threads of a pool share: the steps that have parts left, oldest first.
#[derive(Default)]
struct Shared {
    steps: Mutex<VecDeque<Arc<Step>>>,
    work: Condvar,
}

impl Shared {
    /// Wakes two threads, or fewer for fewer than two parts.
    fn call(&self, parts: usize) {
        for _ in 0..parts.min(2) {
            self.work.notify_one();
        }
    }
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
/// then the next; waiting while there is none. Before it begins, it wakes others for the
/// parts that are left beside its own, of this step and of those behind it.
fn serve(shared: &Shared) {
    loop {
        let (step, others) = {
            let mut steps = lock(&shared.steps);
            loop {
                while steps.front().is_some_and(|s| s.untaken() == 0) {
                    steps.pop_front();
                }
                if let Some(step) = steps.front() {
                    let untaken: usize = steps.iter().map(|s| s.untaken()).sum();
                    break (step.clone(), untaken.saturating_sub(1));
                }
                steps = shared.work.wait(steps).unwrap_or_else(PoisonError::into_inner);
            }
        };
        shared.call(others);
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
            left: AtomicUsize::new(n),
            panic: Mutex::new(None),
            done: Mutex::new(false),
            finished: Condvar::new(),
        });
        lock(&self.shared.steps).push_back(step.clone());
        self.shared.call(n - 1);
        // The caller takes parts too, so the step ends even when every thread of the pool
        // is busy with other steps, or when this is a part of another step.
        step.work();
        lock(&self.shared.steps).retain(|s| !Arc::ptr_eq(s, &step));
        step.wait();
        let panic = lock(&step.panic).take();
        if let Some(panic) = panic {
            resume_unwind(panic);
        }
    }

    #[cfg(target_os = "linux")]
    fn new_memory(&self, start: *const u8, bytes: usize) {
        large_pages(start, bytes);
    }
}

/// Asks Linux to back the memory by large pages (2 MiB on x86-64 and on most ARM systems), as far as
/// whole ones lie in it. A system set to `madvise`, as Ubuntu and Debian are, gives them only when
/// asked. Without them the first writes to the buffers of a closure of twenty million rows are five
/// million page faults, for which all threads need the same lock.
#[cfg(target_os = "linux")]
fn large_pages(start: *const u8, bytes: usize) {
    use std::ffi::{c_int, c_void};
    unsafe extern "C" {
        fn madvise(addr: *mut c_void, length: usize, advice: c_int) -> c_int;
    }
    const MADV_HUGEPAGE: c_int = 14;
    const PAGE: usize = 2 << 20;
    let skipped = start.addr().next_multiple_of(PAGE) - start.addr();
    let length = bytes.saturating_sub(skipped) / PAGE * PAGE;
    // A single page is no gain over the faults of its smaller ones.
    if length > PAGE {
        // SAFETY: this advice changes how the system backs memory, never what is in it, and an
        // address that is not mapped is an error that it returns. The advice may be refused, too:
        // then the pages stay small.
        unsafe { madvise(start.wrapping_add(skipped).cast_mut().cast(), length, MADV_HUGEPAGE) };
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

    /// Every part waits until as many threads are at work as there are parts, so the step ends
    /// only if each thread that comes wakes others until all have come. Steps of other
    /// callers, whose parts are gone at once, must not take the calls for it away.
    #[test]
    fn all_threads_come_when_there_is_a_part_for_each() {
        let pool = Arc::new(Pool::new(20));
        for round in 0..200 {
            let (come, all) = (Mutex::new(0), Condvar::new());
            let part = |_| {
                let mut n = lock(&come);
                *n += 1;
                all.notify_all();
                let limit = std::time::Duration::from_secs(30);
                let waited = all.wait_timeout_while(n, limit, |n| *n < 21);
                let (mut n, waited) = waited.unwrap_or_else(PoisonError::into_inner);
                let came = *n;
                // The others need not wait as long again.
                *n = 21;
                all.notify_all();
                drop(n);
                assert!(!waited.timed_out(), "round {round}: {came} of 21 came");
            };
            std::thread::scope(|s| {
                if round % 2 == 1 {
                    s.spawn(|| (0..50).for_each(|_| pool.run(2, &|_| {})));
                }
                pool.run(21, &part);
            });
        }
    }

    /// The system says in `smaps` which memory it was asked to back by large pages (`hg`).
    #[cfg(target_os = "linux")]
    #[test]
    fn large_pages_are_asked_for_new_memory_and_for_nothing_beside_it() {
        if !std::path::Path::new("/sys/kernel/mm/transparent_hugepage/enabled").exists() {
            return;
        }
        const PAGE: usize = 2 << 20;
        let advised = |address: usize| {
            let maps = std::fs::read_to_string("/proc/self/smaps").unwrap();
            let mut within = false;
            for line in maps.lines() {
                let first = line.split(' ').next().unwrap_or_default();
                if let Some((low, high)) = first.split_once('-') {
                    let end = |s| usize::from_str_radix(s, 16).unwrap();
                    within = (end(low)..end(high)).contains(&address);
                } else if within && first == "VmFlags:" {
                    return line.split(' ').any(|flag| flag == "hg");
                }
            }
            panic!("no memory at {address:x}");
        };
        let pool = Pool::new(0);
        let block = vec![0u8; 9 * PAGE];
        let (from, to) = (block.as_ptr().addr() + PAGE + 100, block.as_ptr().addr() + 6 * PAGE);
        pool.new_memory(block.as_ptr().wrapping_add(PAGE + 100), to - from);
        let (first, last) = (from.next_multiple_of(PAGE), to / PAGE * PAGE - 1);
        assert!(advised(first) && advised(last), "whole pages inside");
        assert!(!advised(first - 1) && !advised(last + 1), "what lies beside them");
        // Not for less than two whole pages.
        let small = vec![0u8; 9 * PAGE];
        let start = small.as_ptr().addr().next_multiple_of(PAGE) - small.as_ptr().addr();
        pool.new_memory(small.as_ptr().wrapping_add(start), 2 * PAGE - 1);
        assert!(!advised(small.as_ptr().addr() + start));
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
