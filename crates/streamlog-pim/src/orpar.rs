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
//! the run queue's list of jobs, and a worker takes one only when no task is waiting. The
//! answers of the jobs and the number of jobs not yet exhausted are kept in the [`Record`]
//! of the query.
//!
//! A job under a worker runs in turns of one quantum. At the end of a turn it splits again
//! if a worker waits, and then goes on under the same worker, taking no lock, as long as
//! nothing else wants that worker (`Shared::job_may_go_on`): no task waits, every job on the
//! list has a waiting worker to take it, and the run is not stopping. Otherwise it goes to
//! the back of the list and the worker takes what comes next, a task first, under the same
//! lock (`Shared::requeue_job`), as a task does at the end of its turn. So a job never
//! delays a task by more than one turn, and jobs take turns when there are more of them
//! than workers. A job keeps its answers until it is exhausted, and then hands them in with
//! the count of open jobs, under one lock.
//!
//! The task stays an ordinary task, in status `srch` and on the run queue: halting,
//! reports and fairness see nothing new. When its own part is exhausted, it runs jobs of
//! its record in its own turns, so its search makes progress whenever it is scheduled (F2),
//! however busy the workers are: the job it kept from its last turn, or else one that no
//! worker runs. When every open job is running elsewhere, it waits until one of them ends a
//! turn (unless a task is waiting for the worker; then it does not wait), and ends its own
//! turn. The first job to end a turn while the owner waits answers it ([`answer`]): it
//! splits off a part of its tree for the owner, or, with no choice point left, hands over
//! itself, and wakes the owner. The owner keeps that job across its turns. A job under a
//! worker is always in [`help`], which never waits, so the wait ends within a quantum of
//! that job. When no job is open, the answers of the task and of all jobs are the answers
//! of the query.
//!
//! Lock order: the run queue, then a record; `help` takes the record's lock with no other.

use crate::code::TermId;
use crate::engine::{Found, Search};
use crate::rt::{Shared, Work, lock};
use crate::store::{Store, Tm};
use crate::sync::{AtomicBool, Condvar, Mutex, Ordering};
use std::sync::{Arc, PoisonError};
use streamlog_core::Term;

/// What the parts of one `all` search share.
#[derive(Default)]
pub struct Record {
    state: Mutex<State>,
    /// Notified when a job is exhausted or goes back to the list of jobs.
    changed: Condvar,
    /// Whether the query has faulted (`State::fault` is set): written under the lock of
    /// `state`, read without it at the start of every turn of a job.
    faulted: AtomicBool,
    /// Whether the owner waits in [`finish`] for a job to end a turn, with no job of its
    /// own: the next job to end a turn answers it. Written under the lock of `state`, read
    /// without it.
    waiting: AtomicBool,
}

// Without the state: printing a task must not take a lock.
impl std::fmt::Debug for Record {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.write_str("Record { .. }")
    }
}

#[derive(Default)]
struct State {
    /// The answers of the jobs that are exhausted.
    answers: Vec<Term>,
    /// The jobs that are not exhausted: on the list of jobs or under a worker.
    open: usize,
    /// How often a job has ended a turn and told the owner: exhausted, left on the list of
    /// jobs, or handed to the owner.
    changes: u64,
    /// The job the owner runs in its turns: kept from its last turn, or handed to it by
    /// [`answer`]. It counts as open.
    mine: Option<Box<Job>>,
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
    /// The answers this job has found: handed to the record when it is exhausted.
    found: Vec<Term>,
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
        rt.offer_job(Box::new(Job { record, search: part, store: copy, template, base, found: Vec::new() }));
    }
}

/// Turns of a job under a worker, of at most `quantum` steps each. Between turns the job
/// goes on, taking no lock, while nothing else wants the worker (see the module). Returns
/// what the worker runs next; `None` when the run is over.
pub fn help(rt: &Shared, mut job: Box<Job>, quantum: u32) -> Option<Work> {
    loop {
        let mut budget = quantum;
        let Some(mut paused) = turn(rt, job, &mut budget) else { return rt.next_work(true) };
        if paused.record.waiting.load(Ordering::SeqCst) {
            match answer(rt, paused) {
                Some(rest) => paused = rest,
                None => return rt.next_work(true),
            }
        }
        if rt.job_may_go_on() {
            job = paused;
            continue;
        }
        // Back on the list, and counted as a change if it stays there: an owner that saw
        // no change can then wait without missing the job (`finish`).
        let record = paused.record.clone();
        let (next, left) = rt.requeue_job(paused);
        if left {
            lock(&record.state).changes += 1;
            record.changed.notify_all();
        }
        return next;
    }
}

/// The owner waits for a job to run (`finish`): the first job to see it splits off a part
/// of its tree at its oldest choice point for the owner and goes on, or, with no choice
/// point left, hands over itself. `Some` with the job if it stays under this worker.
fn answer(rt: &Shared, mut job: Box<Job>) -> Option<Box<Job>> {
    let record = job.record.clone();
    let rest = {
        let mut state = lock(&record.state);
        // Another job answered first, or the owner stopped waiting.
        if !record.waiting.swap(false, Ordering::SeqCst) {
            return Some(job);
        }
        debug_assert!(state.mine.is_none(), "an owner that waits has no job of its own");
        let Job { search, store, template, base, .. } = &mut *job;
        let rest = match search.split(store) {
            Some((part, copy)) => {
                state.open += 1;
                rt.splits.fetch_add(1, std::sync::atomic::Ordering::Relaxed);
                rt.answered[0].fetch_add(1, std::sync::atomic::Ordering::Relaxed);
                let (template, base) = (*template, *base);
                state.mine = Some(Box::new(Job {
                    record: record.clone(),
                    search: part,
                    store: copy,
                    template,
                    base,
                    found: Vec::new(),
                }));
                Some(job)
            }
            None => {
                rt.answered[1].fetch_add(1, std::sync::atomic::Ordering::Relaxed);
                state.mine = Some(job);
                None
            }
        };
        // The owner holds this lock from raising its flag until it waits, so it is waiting
        // now and the notification alone wakes it; the count keeps `changes` true to its
        // meaning.
        state.changes += 1;
        rest
    };
    record.changed.notify_all();
    rest
}

/// A turn of a job: its search runs until `budget` steps are taken or its part of the tree
/// is exhausted, and takes at least one step, so that a job that is scheduled makes
/// progress. A job that is paused splits off parts if workers wait, and is returned. One
/// that is exhausted, or that faults, is handed in to its record.
fn turn(rt: &Shared, mut job: Box<Job>, budget: &mut u32) -> Option<Box<Job>> {
    // After a fault the query has no answer to wait for: the job ends without a step. (A
    // job left running would search for nothing, and forever if its part is infinite,
    // keeping its worker busy, so that the run would never be found quiescent.)
    if job.record.faulted.load(Ordering::SeqCst) {
        hand_in(*job, None);
        return None;
    }
    let code = &rt.code;
    let mut steps = (*budget).max(1);
    let fault = loop {
        match job.search.run(code, &mut job.store, &mut steps) {
            Found::Answer => match job.store.resolve(code, &Tm::Code(job.template, job.base)) {
                Some(v) => job.found.push(v),
                None => break Some("an answer leaves a variable in the template"),
            },
            Found::Exhausted => break None,
            Found::Paused => {
                *budget = steps.min(*budget);
                let Job { record, search, store, template, base, .. } = &mut *job;
                let mut more = Some(record.clone());
                offer_parts(rt, search, store, &mut more, *template, *base);
                return Some(job);
            }
        }
    };
    *budget = steps.min(*budget);
    hand_in(*job, fault);
    None
}

/// A job ends, exhausted or after a fault: its answers go to the record, and it no longer
/// counts as open. The answers first, under the same lock: the owner cannot see the count
/// reach zero before they are in.
fn hand_in(job: Job, fault: Option<&str>) {
    let Job { record, mut found, search, store, .. } = job;
    drop((search, store));
    {
        let mut state = lock(&record.state);
        state.answers.append(&mut found);
        if let Some(why) = fault
            && state.fault.is_none()
        {
            state.fault = Some(why.to_string());
            record.faulted.store(true, Ordering::SeqCst);
        }
        state.open -= 1;
        state.changes += 1;
    }
    record.changed.notify_all();
}

/// The owner's search faulted: the jobs it handed over end at their next turn (`help`).
pub fn abandon(record: &Record, why: &str) {
    let mut state = lock(&record.state);
    if state.fault.is_none() {
        state.fault = Some(why.to_string());
        record.faulted.store(true, Ordering::SeqCst);
    }
}

/// The owner's side, once its own part of the tree is exhausted: runs jobs of `record`
/// within `budget`, its own job or else one that no worker runs, and at least one move in
/// every turn, however short (as `Task::seek` takes at least one step). `Some` with the
/// answers of all jobs when none is open any more; `None` when the turn is over first.
pub fn finish(rt: &Shared, record: &Arc<Record>, budget: &mut u32) -> Option<Result<Vec<Term>, String>> {
    let mut moved = false;
    loop {
        let (seen, mine) = {
            let mut state = lock(&record.state);
            if state.open == 0 {
                if let Some(why) = state.fault.take() {
                    return Some(Err(why));
                }
                return Some(Ok(std::mem::take(&mut state.answers)));
            }
            if *budget == 0 && moved {
                return None;
            }
            (state.changes, state.mine.take())
        };
        moved = true;
        match mine.or_else(|| rt.take_job(record)) {
            // A job that is not exhausted stays the owner's, for its next turn.
            Some(job) => {
                if let Some(paused) = turn(rt, job, budget) {
                    lock(&record.state).mine = Some(paused);
                }
            }
            None => {
                // No open job is the owner's or on the list, so each is under another
                // worker. Unless a task waits for this worker, wait until one of them ends
                // a turn: but only if none has done so since the count was read, or its
                // notification is already past. The first to end a turn answers the owner,
                // so the wait ends within a quantum. Then the turn ends.
                if !rt.tasks_waiting() {
                    let state = lock(&record.state);
                    if state.changes == seen {
                        record.waiting.store(true, Ordering::SeqCst);
                        let state = record.changed.wait(state).unwrap_or_else(PoisonError::into_inner);
                        record.waiting.store(false, Ordering::SeqCst);
                        drop(state);
                    }
                }
                *budget = 0;
            }
        }
    }
}
