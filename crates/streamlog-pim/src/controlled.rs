//! The machine under the controlled harness of specification §5.1.
//!
//! There are no workers in this mode: each command runs the task it names on the thread
//! of the harness, with the interpreter and the resources the workers use. A task that a
//! command wakes arrives on the run queue, as under the workers; the command takes it from
//! there and reports `woken(Y)`.
//!
//! `all` and `tabled all` are evaluated under their `commit`, the latter against `ext(p)`
//! computed at load. `@gpu all` goes through the batcher, as under the workers, and the
//! protocol of *Staging and commitment* applies: the request of a task is staged when the
//! task reaches the query; it is evaluated at some point, alone or in a batch with others,
//! which is no step of any task; and the answer is kept back until the `commit` of the
//! query, where alone it has an effect. [`Batching`] says how the batches are formed. The
//! run keeps the batch record and the test event sequence that §5.1 asks of a backend
//! that batches.

use crate::code::{CCap, CProc, CTerm, Code, NodeId};
use crate::rt::{Shared, Stop, Waiter};
use crate::task::{self, Mode, Ran, Task};
use crate::{Config, Engine, Policy};
use std::sync::Arc;
use std::time::Duration;
use streamlog_core::{FutState, Label, Name, Outcome, Symbol, Term};
use streamlog_harness::{Controlled, Entry, Notification, Position, Query, SharedLog, TestLog};

/// How the requests of `@gpu all` queries are grouped into physical batches under the
/// controlled harness (§5.1, *Batch shape*).
#[derive(Clone, PartialEq, Eq, Debug)]
pub enum Batching {
    /// No batcher: a `@gpu all` query is evaluated under its commit, as `tabled all` is,
    /// and no record is kept.
    Off,
    /// The *separate* run: every request is evaluated in a batch of its own, under its
    /// commit.
    Separate,
    /// The *shared* run: the requests of the named queries are held until all of them are
    /// staged and are then evaluated together, as one physical batch. Every other request
    /// is evaluated in a batch of its own, under its commit.
    Shared(Vec<Query>),
    /// No forced flush: the conditions of the flush policy fire by themselves. Between
    /// two commands no task is runnable, which is the idle condition; the timer runs too.
    Unforced(Policy),
}

/// A component of a test program: a sequential process built from `∃`, the collection
/// forms, unification, output on `Ext`, and `wait` / bind on futures (§5.1).
fn component_in_fragment(code: &Code, mut node: NodeId) -> Result<(), String> {
    loop {
        node = match code.node(node) {
            CProc::Nil => return Ok(()),
            CProc::Exists(next)
            | CProc::Unify(_, _, next)
            | CProc::All { next, .. }
            | CProc::Wait(_, _, next)
            | CProc::Bind(CCap::OfFuture(_), _, next) => *next,
            CProc::Send(k, _, _, next)
                if matches!(code.term(*k), CTerm::Ground(Term::Name(Name::Ext(_)))) =>
            {
                *next
            }
            _ => {
                return Err(format!(
                    "{} is outside the fragment of the controlled harness",
                    code.describe(node)
                ));
            }
        };
    }
}

/// A run of a test program, driven by harness commands.
pub struct ControlledRun {
    rt: Arc<Shared>,
    labels: Vec<String>,
    /// The labelled tasks in status `run`, each held here between commands. A task that is
    /// suspended is in the wait queue of its future.
    held: Vec<Option<Box<Task>>>,
    gone: Vec<bool>,
    /// How many queries each task has committed.
    committed: Vec<usize>,
    /// Transitions a single command may take before it is reported as without outcome.
    pub budget: u32,
    batching: Batching,
    /// How long a commit waits for an answer that no command forces (the watchdog).
    pub patience: Duration,
}

impl ControlledRun {
    /// Initialization (§5.1): R-NEWF for the prefix binders in textual order, then the
    /// R-PAR steps that split the composition, until every component is a task. `labels`
    /// names the components in textual order; a program with one component may pass none
    /// and gets the label `T`.
    pub fn new(code: Arc<Code>, labels: &[&str]) -> Result<ControlledRun, String> {
        ControlledRun::with(code, labels, Batching::Separate)
    }

    /// As [`ControlledRun::new`], with the given grouping of the bulk requests.
    pub fn with(code: Arc<Code>, labels: &[&str], batching: Batching) -> Result<ControlledRun, String> {
        ControlledRun::on(code, labels, batching, None)
    }

    /// As [`ControlledRun::with`], with the batches evaluated by the given engine; without
    /// one, on the `cpu` device.
    pub fn on(
        code: Arc<Code>,
        labels: &[&str],
        batching: Batching,
        engine: Option<Arc<dyn Engine>>,
    ) -> Result<ControlledRun, String> {
        let batch = match &batching {
            Batching::Off => None,
            // The test mode forms the batches itself: no condition of the policy fires.
            Batching::Separate | Batching::Shared(_) => Some(Policy { size: usize::MAX, timeout: None }),
            Batching::Unforced(policy) => Some(*policy),
        };
        let record = batch.map(|_| SharedLog::new());
        let rt = Shared::new(code, Config { workers: 0, batch, record, engine, ..Config::default() });
        let root = crate::initial_task(&rt);
        if !rt.born() {
            return Err("the limit on live tasks is zero".into());
        }
        let Ran::Yielded(root) = task::run(root, &rt, Mode::Prefix) else {
            return Err("initialization did not end at the composition".into());
        };
        let mut components = Vec::new();
        let mut todo = vec![root];
        // Depth-first, left before right: the components in textual order.
        while let Some(task) = todo.pop() {
            match task::split(task, &rt) {
                Ok((left, right)) => {
                    if !rt.born() {
                        return Err("the limit on live tasks is reached during initialization".into());
                    }
                    todo.push(right);
                    todo.push(left);
                }
                Err(task) => components.push(task),
            }
        }
        for task in &components {
            component_in_fragment(&rt.code, task.node)?;
        }
        let labels: Vec<String> = match (labels, components.len()) {
            ([], 1) => vec!["T".to_string()],
            (given, n) if given.len() == n => given.iter().map(|l| l.to_string()).collect(),
            (given, n) => {
                return Err(format!(
                    "the program has {n} component(s), but {} label(s) were given",
                    given.len()
                ));
            }
        };
        for (i, task) in components.iter_mut().enumerate() {
            task.label = Some(i);
        }
        Ok(ControlledRun {
            rt,
            gone: vec![false; labels.len()],
            committed: vec![0; labels.len()],
            labels,
            held: components.into_iter().map(Some).collect(),
            budget: 16_000_000,
            batching,
            patience: Duration::from_secs(20),
        })
    }

    /// The batch record and the test event sequence so far; `None` without a batcher.
    pub fn test_log(&self) -> Option<TestLog> {
        Some(self.rt.bulk.as_ref()?.record.as_ref()?.snapshot())
    }

    /// The failures of a device that were made up for by evaluating the batch elsewhere.
    pub fn device_diagnostics(&self) -> Vec<String> {
        self.rt.bulk.as_ref().map(|bulk| bulk.batcher.diagnostics()).unwrap_or_default()
    }

    /// The query at which task `i` stands, as the scripts name it.
    fn tag(&self, i: usize) -> Query {
        (self.labels[i].clone(), self.committed[i] + 1)
    }

    /// Whether the request for the query at which task `i` stands is with the batcher or
    /// has been answered.
    fn is_staged(&self, i: usize) -> bool {
        let Some(bulk) = &self.rt.bulk else { return false };
        self.rt.is_ready(i) || bulk.batcher.is_pending(|w| matches!(w, Waiter::Label(j) if *j == i))
    }

    /// *Staging* (§5.1, rule 1): task `i` stands at a query; if it is a `@gpu all`, its
    /// request goes to the batcher. This is no step of the task. In the shared run the
    /// named requests are evaluated together as soon as the last of them is staged.
    fn stage(&mut self, i: usize) -> Result<(), String> {
        let Some(bulk) = &self.rt.bulk else { return Ok(()) };
        let Some(task) = &self.held[i] else { return Ok(()) };
        if task.search.is_some() || self.is_staged(i) {
            return Ok(());
        }
        let Some(request) = task.request(&self.rt.code)? else { return Ok(()) };
        bulk.batcher.submit(request, Some(self.tag(i)), Waiter::Label(i));
        if let Batching::Shared(named) = &self.batching {
            let mut members = Vec::new();
            for (label, n) in named {
                let j = self.index(label)?;
                let pending = bulk.batcher.is_pending(|w| matches!(w, Waiter::Label(k) if *k == j));
                if !pending || self.committed[j] + 1 != *n {
                    return Ok(());
                }
                members.push(j);
            }
            if members.contains(&i) {
                bulk.batcher.flush_where(|w| matches!(w, Waiter::Label(j) if members.contains(j)));
            }
        }
        Ok(())
    }

    /// The end of a command: every task that now stands at a query has its request
    /// staged, and without a forced flush the idle condition holds, since no task runs
    /// between two commands.
    fn settle(&mut self) -> Result<(), String> {
        for i in 0..self.labels.len() {
            if self.at_query(i) {
                self.stage(i)?;
            }
        }
        if let (Batching::Unforced(_), Some(bulk)) = (&self.batching, &self.rt.bulk) {
            bulk.batcher.idle();
        }
        Ok(())
    }

    /// The answer for the `@gpu all` query at which task `i` stands, for its commit. In a
    /// forced run a request that has not been evaluated is evaluated now, alone.
    fn answer_for(&mut self, i: usize) -> Result<(), String> {
        self.stage(i)?;
        let Some(bulk) = &self.rt.bulk else { return Ok(()) };
        if !self.is_staged(i) {
            return Ok(());
        }
        let patience = match self.batching {
            Batching::Unforced(_) => self.patience,
            _ => {
                bulk.batcher.flush_where(|w| matches!(w, Waiter::Label(j) if *j == i));
                Duration::ZERO
            }
        };
        match (self.rt.take_ready(i, patience), &mut self.held[i]) {
            (Some(answer), Some(task)) => {
                task.delivered = Some(answer);
                Ok(())
            }
            _ if self.rt.census().stopped.is_some() => Err(self.stopped()),
            _ => Err(format!(
                "no result within {patience:?}: no flush condition fired for the request of `{}`",
                self.labels[i]
            )),
        }
    }

    fn index(&self, label: &str) -> Result<usize, String> {
        self.labels
            .iter()
            .position(|l| l == label)
            .ok_or_else(|| format!("there is no task labelled `{label}`"))
    }

    fn at_query(&self, i: usize) -> bool {
        self.held[i].as_ref().is_some_and(|task| task.search.is_none() && task.at_collection(&self.rt.code))
    }

    /// *Wakes*: the tasks that the command woke by resolving a future. Their R-WAKE step
    /// was taken with the resolution; here they come back under the hand of the harness.
    fn wakes(&mut self, notes: &mut Vec<Notification>) {
        let mut woken: Vec<usize> = Vec::new();
        for task in self.rt.drain_queue() {
            if let Some(i) = task.label {
                woken.push(i);
                self.held[i] = Some(task);
            }
        }
        woken.sort_unstable();
        notes.extend(woken.into_iter().map(|i| Notification::Woken(self.labels[i].clone())));
    }

    /// Why the run was stopped, if it was.
    fn stopped(&self) -> String {
        match self.rt.census().stopped {
            Some(Stop::Fault(why)) => format!("fault: {why}"),
            Some(Stop::Resource(why)) => format!("resource stop: {why}"),
            None => "the task left the fragment of the controlled harness".to_string(),
        }
    }
}

impl Controlled for ControlledRun {
    fn labels(&self) -> Vec<String> {
        self.labels.clone()
    }

    fn position(&self, label: &str) -> Result<Position, String> {
        let i = self.index(label)?;
        Ok(if self.gone[i] {
            Position::Gone
        } else if self.held[i].is_none() {
            Position::Suspended
        } else if self.at_query(i) {
            Position::AtQuery(self.committed[i] + 1)
        } else {
            Position::Run
        })
    }

    fn release(&mut self, label: &str) -> Result<Vec<Notification>, String> {
        let i = self.index(label)?;
        match self.position(label)? {
            Position::Run => {}
            Position::Gone => return Err(format!("`{label}` has ended or failed")),
            Position::Suspended => {
                return Err(format!("`{label}` is suspended; the command that resolves its future wakes it"));
            }
            Position::AtQuery(n) => {
                return Err(format!(
                    "`{label}` stands at its query {n}; the next command for it must be commit({label},{n})"
                ));
            }
        }
        let Some(task) = self.held[i].take() else {
            return Err(format!("`{label}` is not in status run"));
        };
        let mut notes = Vec::new();
        let mut failure = None;
        match task::run(task, &self.rt, Mode::Release(self.budget)) {
            Ran::AtQuery(task) => {
                self.held[i] = Some(task);
                notes.push(Notification::Reach(label.to_string(), self.committed[i] + 1));
            }
            Ran::Suspended => notes.push(Notification::Suspended(label.to_string())),
            Ran::Ended => {
                self.gone[i] = true;
                notes.push(Notification::Ended(label.to_string()));
            }
            Ran::Failed => {
                self.gone[i] = true;
                notes.push(Notification::Failed(label.to_string()));
            }
            Ran::Budget(task) | Ran::Yielded(task) => {
                self.held[i] = Some(task);
                failure = Some(format!(
                    "release({label}): no stop point within the budget of {} steps",
                    self.budget
                ));
            }
            Ran::Parked | Ran::Staged | Ran::Stopped => {
                self.gone[i] = true;
                failure = Some(format!("release({label}): {}", self.stopped()));
            }
        }
        self.wakes(&mut notes);
        if failure.is_none() {
            failure = self.settle().err().map(|why| format!("release({label}): {why}"));
        }
        match failure {
            Some(why) => Err(why),
            None => Ok(notes),
        }
    }

    fn commit(&mut self, label: &str, n: usize) -> Result<Vec<Notification>, String> {
        let i = self.index(label)?;
        match self.position(label)? {
            Position::AtQuery(m) if m == n => {}
            Position::AtQuery(m) => return Err(format!("`{label}` stands at its query {m}, not {n}")),
            Position::Run => {
                return Err(format!(
                    "`{label}` is between queries; the next command for it must be release({label})"
                ));
            }
            Position::Suspended => return Err(format!("`{label}` is suspended")),
            Position::Gone => return Err(format!("`{label}` has ended or failed")),
        }
        // The test event sequence: the command is received.
        let query = self.tag(i);
        self.rt.note(|| Entry::CommitBegin(query.clone()));
        self.answer_for(i).map_err(|why| format!("commit({label},{n}): {why}"))?;
        let Some(task) = self.held[i].take() else {
            return Err(format!("`{label}` is not in status run"));
        };
        let bulk = task.delivered.is_some();
        let mut notes = Vec::new();
        let mut failure = None;
        let ran = task::run(task, &self.rt, Mode::Commit(self.budget));
        // The transition has been taken: on a failure the task is removed and its futures
        // are poisoned.
        if matches!(ran, Ran::Yielded(_) | Ran::Failed) {
            self.rt.note(|| Entry::CommitEnd { query, bulk });
        }
        match ran {
            // The collection form succeeded, and nothing after it has run.
            Ran::Yielded(task) => {
                self.held[i] = Some(task);
                self.committed[i] += 1;
                notes.push(Notification::Committed(label.to_string(), n));
                if self.at_query(i) {
                    notes.push(Notification::Reach(label.to_string(), n + 1));
                }
            }
            Ran::Failed => {
                self.gone[i] = true;
                notes.push(Notification::Failed(label.to_string()));
            }
            Ran::Budget(task) | Ran::AtQuery(task) => {
                self.held[i] = Some(task);
                failure = Some(format!(
                    "commit({label},{n}): no outcome within the budget of {} steps",
                    self.budget
                ));
            }
            Ran::Suspended | Ran::Ended | Ran::Parked | Ran::Staged | Ran::Stopped => {
                self.gone[i] = true;
                failure = Some(format!("commit({label},{n}): {}", self.stopped()));
            }
        }
        self.wakes(&mut notes);
        if failure.is_none() {
            failure = self.settle().err().map(|why| format!("commit({label},{n}): {why}"));
        }
        match failure {
            Some(why) => Err(why),
            None => Ok(notes),
        }
    }

    fn inspect(&self, future: &Symbol) -> Option<FutState> {
        self.rt.inspect(future)
    }

    fn events(&self) -> Vec<Label> {
        self.rt.trace()
    }

    fn outcome(&mut self) -> Result<Outcome, String> {
        self.rt.census().halted.ok_or_else(|| {
            let movable: Vec<String> = self
                .labels
                .iter()
                .enumerate()
                .filter(|(i, _)| self.held[*i].is_some())
                .map(|(_, l)| l.clone())
                .collect();
            format!(
                "the script is exhausted, but the state is not terminal (still able to move: {}): the script does not fit the program",
                movable.join(", ")
            )
        })
    }
}
