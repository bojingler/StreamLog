//! Or-parallel `all` (ROADMAP, Stage 4): idle workers search parts of the tree of a task's
//! `all` query at the same time as the task.
//!
//! **What the specification allows.** The per-query obligation after Theorem 4 (§4.3)
//! lets an implementation search a query any way it likes, provided that `all` yields the
//! set of answers of the reference traversal, and stays in the query exactly when that
//! traversal is infinite, and that nothing else happens meanwhile. The search tree is
//! finitely branching, so it is infinite exactly when its depth-first traversal is.
//! Splitting it into parts that are each searched depth first, and waiting until every
//! part is exhausted, finds the same answers when the tree is finite and never ends when it
//! is not. `all` makes a set of the answers, so their order does not matter. A pure search
//! has no effects, so nothing of this is visible but the time it takes.
//!
//! **How.** When a worker waits for work (`Shared::wants_work`), a search that is paused at
//! the end of a turn hands the untried alternatives of its oldest choice point to a
//! [`Job`]: a search of its own over a copy of the store (`Search::split`). Jobs wait in
//! the run queue's list of jobs, and a worker takes one only when no task is waiting, so
//! a job never delays a task by more than one turn. A job that is paused goes back to the
//! list, and splits again when a worker waits. The answers of the jobs and the number of
//! jobs not yet exhausted are kept in the [`Record`] of the query.
//!
//! The task stays an ordinary task, in status `srch` and on the run queue: halting,
//! reports and fairness see nothing new. When its own part is exhausted, it runs the jobs
//! of its record that no worker runs at the moment, in its own turns, so its search makes
//! progress whenever it is scheduled (F2), however busy the workers are. When every open
//! job is running elsewhere, it waits until one of them ends its turn, within that job's
//! quantum (unless a task is waiting for the worker; then it does not wait), and ends its
//! own turn. A job under a worker is always in [`help`], which never waits, so the wait
//! ends. When no job is open, the answers of the task and of all jobs are the answers of
//! the query.
//!
//! Lock order: the run queue, then a record; `help` takes the record's lock with no other.

use crate::code::TermId;
use crate::engine::{Found, Search};
use crate::rt::{Shared, lock};
use crate::store::{Store, Tm};
use crate::sync::{Condvar, Mutex};
use std::sync::{Arc, PoisonError};
use streamlog_core::Term;

/// What the parts of one `all` search share.
#[derive(Default)]
pub struct Record {
    state: Mutex<State>,
    /// Notified when a job is exhausted or goes back to the list of jobs.
    changed: Condvar,
}

// Without the state: printing a task must not take a lock.
impl std::fmt::Debug for Record {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.write_str("Record { .. }")
    }
}

#[derive(Default)]
struct State {
    /// The answers that jobs have found.
    answers: Vec<Term>,
    /// The jobs that are not exhausted: on the list of jobs or under a worker.
    open: usize,
    /// How often a job has ended a turn: exhausted, or back on the list of jobs.
    changes: u64,
    /// An answer that left a variable in the template (impossible in a well-moded program).
    fault: Option<String>,
}

/// A part of the search tree of a task's `all`, with a store of its own.
pub struct Job {
    pub record: Arc<Record>,
    search: Search,
    store: Store,
    /// The template of the query and the frame it is read in.
    template: TermId,
    base: u32,
}

/// The jobs the search hands over while workers wait for work. `record` is created for the
/// first of them.
pub fn offer_parts(
    rt: &Shared,
    search: &mut Search,
    store: &Store,
    record: &mut Option<Arc<Record>>,
    template: TermId,
    base: u32,
) {
    while rt.wants_work() {
        let Some((part, copy)) = search.split(store) else { return };
        let record = record.get_or_insert_with(Arc::default).clone();
        lock(&record.state).open += 1;
        rt.splits.fetch_add(1, std::sync::atomic::Ordering::Relaxed);
        rt.offer_job(Box::new(Job { record, search: part, store: copy, template, base }));
    }
}

/// A turn of a job: its search runs until `budget` steps are taken or its part of the tree
/// is exhausted. A job that is not exhausted goes back to the list of jobs.
pub fn help(rt: &Shared, mut job: Box<Job>, budget: &mut u32) {
    // After a fault the query has no answer to wait for: the job ends without a step. (A
    // job left running would search for nothing, and forever if its part is infinite,
    // keeping its worker busy, so that the run would never be found quiescent.)
    {
        let mut state = lock(&job.record.state);
        if state.fault.is_some() {
            state.open -= 1;
            state.changes += 1;
            drop(state);
            job.record.changed.notify_all();
            return;
        }
    }
    let code = &rt.code;
    let mut found = Vec::new();
    let mut fault = None;
    // At least one step in every turn: a job that is scheduled makes progress.
    let mut steps = (*budget).max(1);
    let exhausted = loop {
        match job.search.run(code, &mut job.store, &mut steps) {
            Found::Answer => match job.store.resolve(code, &Tm::Code(job.template, job.base)) {
                Some(v) => found.push(v),
                None => {
                    fault = Some("an answer leaves a variable in the template".to_string());
                    break true;
                }
            },
            Found::Exhausted => break true,
            Found::Paused => break false,
        }
    };
    *budget = steps.min(*budget);
    if !exhausted {
        let Job { record, search, store, template, base } = &mut *job;
        let mut more = Some(record.clone());
        offer_parts(rt, search, store, &mut more, *template, *base);
    }
    let record = job.record.clone();
    // The answers first, while the job still counts as open: the owner cannot see the
    // count reach zero before they are in.
    {
        let mut state = lock(&record.state);
        state.answers.append(&mut found);
        if fault.is_some() && state.fault.is_none() {
            state.fault = fault;
        }
        if exhausted {
            state.open -= 1;
            state.changes += 1;
        }
    }
    if !exhausted {
        // Back on the list, and only then counted as a change: an owner that saw no
        // change can then wait without missing the job (`finish`).
        rt.offer_job(job);
        lock(&record.state).changes += 1;
    }
    record.changed.notify_all();
}

/// The owner's search faulted: the jobs it handed over end at their next turn (`help`).
pub fn abandon(record: &Record, why: &str) {
    let mut state = lock(&record.state);
    if state.fault.is_none() {
        state.fault = Some(why.to_string());
    }
}

/// The owner's side, once its own part of the tree is exhausted: runs the jobs of `record`
/// that no worker runs, within `budget`, and at least one move in every turn, however short
/// (as `Task::seek` takes at least one step). `Some` with the answers of all jobs when none
/// is open any more; `None` when the turn is over first.
pub fn finish(rt: &Shared, record: &Arc<Record>, budget: &mut u32) -> Option<Result<Vec<Term>, String>> {
    let mut moved = false;
    loop {
        let seen = {
            let mut state = lock(&record.state);
            if state.open == 0 {
                if let Some(why) = state.fault.take() {
                    return Some(Err(why));
                }
                return Some(Ok(std::mem::take(&mut state.answers)));
            }
            state.changes
        };
        if *budget == 0 && moved {
            return None;
        }
        moved = true;
        match rt.take_job(record) {
            Some(job) => help(rt, job, budget),
            None => {
                // No open job is on the list, so each is under another worker, whose turn
                // ends within its quantum and counts as a change. Unless a task waits for
                // this worker, wait for that: but only if no job has ended a turn since
                // the count was read, or its notification is already past. Then the turn
                // ends.
                if !rt.tasks_waiting() {
                    let state = lock(&record.state);
                    if state.changes == seen {
                        drop(record.changed.wait(state).unwrap_or_else(PoisonError::into_inner));
                    }
                }
                *budget = 0;
            }
        }
    }
}
