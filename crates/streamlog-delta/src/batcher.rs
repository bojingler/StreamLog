//! The batcher: requests of tasks that stand at a bulk query are collected and evaluated
//! together (specification §5, *GPU phases*; §5.1, *Staging and commitment*).
//!
//! A batch is flushed when it holds `B` requests, or when its oldest request has waited
//! `t_flush`, or when the scheduler reports that no task is runnable; so a lone request is
//! never delayed indefinitely, also while other tasks keep every worker busy (case G19).
//!
//! The batcher knows nothing about tasks. A request is submitted with a value of type `T`
//! that stands for whoever waits for the answer, and the answer is handed back with it.
//! Evaluation is no transition: nothing happens to the issuing task before the answer is
//! delivered, and what the machine then does with it, the commit, is the machine's.
//!
//! In test mode the batcher writes the batch record and the `evaluated` entries of the
//! test event sequence (§5.1, *Batch record*), and the test mode of the machine chooses
//! the requests of a batch itself ([`Batcher::flush_where`]).

use crate::engine::Engine;
use crate::request::{Answer, Request};
use std::sync::{Arc, Condvar, Mutex, MutexGuard, PoisonError};
use std::thread::JoinHandle;
use std::time::{Duration, Instant};
use streamlog_harness::{Batch, Entry, Query, SharedLog};

/// When a batch is flushed by itself.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct Policy {
    /// `B`: a batch is evaluated as soon as it holds this many requests.
    pub size: usize,
    /// `t_flush`: a batch is evaluated when its oldest request has waited this long.
    /// `None` turns the timer off; then only the size, idleness and explicit flushes
    /// evaluate a batch, which is for tests that choose the batches themselves.
    pub timeout: Option<Duration>,
}

impl Default for Policy {
    fn default() -> Policy {
        Policy { size: 256, timeout: Some(Duration::from_millis(1)) }
    }
}

/// What is handed back for a request: its answer, or the reason why no device could
/// evaluate the batch.
pub type Delivery = Result<Answer, String>;

struct Pending<T> {
    request: Request,
    /// The query as the test log names it.
    tag: Option<Query>,
    who: T,
}

struct State<T> {
    pending: Vec<Pending<T>>,
    /// When the oldest pending request was submitted.
    oldest: Option<Instant>,
    next_batch: u64,
    closed: bool,
}

struct Inner<T> {
    engine: Arc<dyn Engine>,
    /// Evaluates a batch that the engine failed on. A device failure never changes a
    /// result and never fails a task (`docs/implementation/device-contract.md`).
    fallback: Option<Arc<dyn Engine>>,
    policy: Policy,
    log: Option<SharedLog>,
    deliver: Box<dyn Fn(T, Delivery) + Send + Sync>,
    state: Mutex<State<T>>,
    changed: Condvar,
    diagnostics: Mutex<Vec<String>>,
    /// `streamlog run --batches` (C28): whether to keep a line per batch, and the lines.
    viewing: std::sync::atomic::AtomicBool,
    view: Mutex<Vec<String>>,
}

fn lock<T>(m: &Mutex<T>) -> MutexGuard<'_, T> {
    m.lock().unwrap_or_else(PoisonError::into_inner)
}

impl<T> Inner<T> {
    /// Takes the pending requests that `chosen` selects out of the state, as one batch
    /// with a fresh identifier.
    fn take(state: &mut State<T>, chosen: impl Fn(&T) -> bool) -> (u64, Vec<Pending<T>>) {
        let (batch, rest): (Vec<_>, Vec<_>) =
            std::mem::take(&mut state.pending).into_iter().partition(|p| chosen(&p.who));
        state.pending = rest;
        if state.pending.is_empty() {
            state.oldest = None;
        }
        let id = state.next_batch;
        if !batch.is_empty() {
            state.next_batch += 1;
        }
        (id, batch)
    }

    /// The physical evaluation of one batch, and the delivery of its answers.
    fn run(&self, id: u64, batch: Vec<Pending<T>>, cause: &str) {
        if batch.is_empty() {
            return;
        }
        // The view of the batches (C28): how many requests of each predicate, and why the
        // batch was formed now.
        let viewed = self.viewing.load(std::sync::atomic::Ordering::Relaxed).then(|| {
            let mut preds: Vec<(String, usize)> = Vec::new();
            for p in &batch {
                match preds.iter_mut().find(|(q, _)| *q == p.request.pred.as_str()) {
                    Some((_, n)) => *n += 1,
                    None => preds.push((p.request.pred.to_string(), 1)),
                }
            }
            let preds: Vec<String> = preds.iter().map(|(q, n)| format!("{q} {n}")).collect();
            format!("{} request(s) ({}), flushed {cause}", batch.len(), preds.join(", "))
        });
        let requests: Vec<Request> = batch.iter().map(|p| p.request.clone()).collect();
        // The answers, and the device they were evaluated on.
        let checked = |engine: &dyn Engine| -> (String, Result<Vec<Answer>, String>) {
            let (device, answers) = engine.evaluate_on(&requests);
            let answers = answers.and_then(|answers| {
                if answers.len() == requests.len() {
                    Ok(answers)
                } else {
                    Err(format!("{} answers for {} requests", answers.len(), requests.len()))
                }
            });
            (device, answers)
        };
        let (mut device, mut result) = checked(self.engine.as_ref());
        if let (Err(why), Some(fallback)) = (&result, &self.fallback) {
            let (on, again) = checked(fallback.as_ref());
            lock(&self.diagnostics).push(format!(
                "device `{device}` failed on batch {id} ({why}); the batch was evaluated on `{on}`"
            ));
            (device, result) = (on, again);
        }
        if let Some(viewed) = viewed {
            let outcome = if result.is_ok() { "" } else { "; it could not be evaluated" };
            lock(&self.view).push(format!("batch {id} on {device}: {viewed}{outcome}"));
        }
        match result {
            Ok(answers) => {
                if let Some(log) = &self.log {
                    let requests = batch.iter().filter_map(|p| p.tag.clone()).collect();
                    log.evaluated(Batch { id, device, requests });
                }
                for (p, answer) in batch.into_iter().zip(answers) {
                    (self.deliver)(p.who, Ok(answer));
                }
            }
            Err(why) => {
                let why = format!("batch {id} could not be evaluated on `{device}`: {why}");
                for p in batch {
                    (self.deliver)(p.who, Err(why.clone()));
                }
            }
        }
    }

    /// The timer: evaluates the pending requests when the oldest has waited `timeout`.
    fn timer(&self, timeout: Duration) {
        loop {
            let mut state = lock(&self.state);
            loop {
                if state.closed {
                    return;
                }
                match state.oldest {
                    None => state = self.changed.wait(state).unwrap_or_else(PoisonError::into_inner),
                    Some(since) => {
                        let waited = since.elapsed();
                        if waited >= timeout {
                            break;
                        }
                        state = self
                            .changed
                            .wait_timeout(state, timeout - waited)
                            .unwrap_or_else(PoisonError::into_inner)
                            .0;
                    }
                }
            }
            let (id, batch) = Inner::take(&mut state, |_| true);
            drop(state);
            self.run(id, batch, "after the timeout");
        }
    }
}

/// A batcher in front of an engine.
pub struct Batcher<T: Send + 'static> {
    inner: Arc<Inner<T>>,
    timer: Option<JoinHandle<()>>,
}

impl<T: Send + 'static> Batcher<T> {
    /// `deliver` is called once for every submitted request, on the thread that evaluated
    /// its batch: a submitting thread, a thread that reported idleness, or the timer.
    /// With a `log` the batcher is in test mode and records every physical evaluation.
    pub fn new(
        engine: Arc<dyn Engine>,
        fallback: Option<Arc<dyn Engine>>,
        policy: Policy,
        log: Option<SharedLog>,
        deliver: impl Fn(T, Delivery) + Send + Sync + 'static,
    ) -> Batcher<T> {
        let inner = Arc::new(Inner {
            engine,
            fallback,
            policy,
            log,
            deliver: Box::new(deliver),
            state: Mutex::new(State { pending: Vec::new(), oldest: None, next_batch: 0, closed: false }),
            changed: Condvar::new(),
            diagnostics: Mutex::new(Vec::new()),
            viewing: std::sync::atomic::AtomicBool::new(false),
            view: Mutex::new(Vec::new()),
        });
        let timer = policy.timeout.map(|timeout| {
            let inner = inner.clone();
            std::thread::Builder::new()
                .name("delta-flush".into())
                .spawn(move || inner.timer(timeout))
                .expect("the flush timer can be started")
        });
        Batcher { inner, timer }
    }

    /// Stages a request (§5.1, rule 1). The batch is evaluated here and now if this
    /// request fills it.
    pub fn submit(&self, request: Request, tag: Option<Query>, who: T) {
        let full = {
            let mut state = lock(&self.inner.state);
            if let (Some(log), Some(tag)) = (&self.inner.log, &tag) {
                log.push(Entry::Staged(tag.clone()));
            }
            state.pending.push(Pending { request, tag, who });
            if state.oldest.is_none() {
                state.oldest = Some(Instant::now());
                self.inner.changed.notify_all();
            }
            (state.pending.len() >= self.inner.policy.size.max(1)).then(|| Inner::take(&mut state, |_| true))
        };
        if let Some((id, batch)) = full {
            self.inner.run(id, batch, "when full");
        }
    }

    /// Has the engines give back the memory that they hold only to be quicker ([`Engine::spare`]).
    pub fn spare(&self) {
        [Some(&self.inner.engine), self.inner.fallback.as_ref()]
            .into_iter()
            .flatten()
            .for_each(|e| e.spare());
    }

    /// Keeps a line per batch from now on (`streamlog run --batches`, C28): read with
    /// [`Batcher::view`].
    pub fn keep_view(&self) {
        self.inner.viewing.store(true, std::sync::atomic::Ordering::Relaxed);
    }

    /// The lines of the batches evaluated so far, in the order of their evaluation: the
    /// batch, its device, its requests by predicate, and why it was formed.
    pub fn view(&self) -> Vec<String> {
        lock(&self.inner.view).clone()
    }

    /// The scheduler has no runnable task: whatever is pending is evaluated now. `false`
    /// if nothing was pending.
    pub fn idle(&self) -> bool {
        let (id, batch) = Inner::take(&mut lock(&self.inner.state), |_| true);
        let n = batch.len();
        self.inner.run(id, batch, "when the workers were idle");
        n > 0
    }

    /// Evaluates exactly the pending requests that `chosen` selects, together, as one
    /// physical batch, and returns their number. This is how a test mode forms the batch
    /// shapes of §5.1.
    pub fn flush_where(&self, chosen: impl Fn(&T) -> bool) -> usize {
        let (id, batch) = Inner::take(&mut lock(&self.inner.state), chosen);
        let n = batch.len();
        self.inner.run(id, batch, "on request");
        n
    }

    /// The number of requests that are staged and not yet evaluated.
    pub fn pending(&self) -> usize {
        lock(&self.inner.state).pending.len()
    }

    /// Whether a staged request that is not yet evaluated satisfies `chosen`.
    pub fn is_pending(&self, chosen: impl Fn(&T) -> bool) -> bool {
        lock(&self.inner.state).pending.iter().any(|p| chosen(&p.who))
    }

    /// Calls `f` for whoever waits for a staged request that is not yet evaluated.
    pub fn for_each_pending(&self, mut f: impl FnMut(&T)) {
        for p in &lock(&self.inner.state).pending {
            f(&p.who);
        }
    }

    /// Device failures that the fallback engine made up for, in order.
    pub fn diagnostics(&self) -> Vec<String> {
        lock(&self.inner.diagnostics).clone()
    }
}

impl<T: Send + 'static> Drop for Batcher<T> {
    fn drop(&mut self) {
        lock(&self.inner.state).closed = true;
        self.inner.changed.notify_all();
        if let Some(timer) = self.timer.take() {
            // The timer may be the thread that drops the last owner of the batcher.
            if timer.thread().id() != std::thread::current().id() {
                let _ = timer.join();
            }
        }
    }
}
