//! Or-parallel search (Stage 4; CHANGELOG, Gate 4): idle workers search parts of the tree of a
//! task's `all`, `once` or `if` query at the same time as the task.
//!
//! **What the specification allows.** The per-query obligation after Theorem 4 (§4.3)
//! lets an implementation search a query any way it likes, provided that `all` yields the
//! set of answers of the reference traversal, and stays in the query exactly when that
//! traversal is infinite; that `once` and `if` take the first answer of the depth-first
//! traversal, fail or take the `else` branch when it ends without one, and stay in the
//! query when it diverges before reaching one; and that nothing else happens meanwhile.
//! The search tree is finitely branching, so it is infinite exactly when its depth-first
//! traversal is. Splitting it into parts that are each searched depth first, and waiting
//! until every part is exhausted, finds the same answers when the tree is finite and never
//! ends when it is not; `all` makes a set of them, so their order does not matter. For the
//! first answer, the parts are kept in depth-first order (below), and an answer counts
//! only once every part to its left is exhausted: then it is the first answer of the
//! traversal, and while a part to its left goes on, the query is not decided, as the
//! traversal would not be. A pure search has no effects, so nothing of this is visible but
//! the time it takes.
//!
//! **How.** When a worker waits for work (`Shared::wants_work`), a search that is paused at
//! the end of a turn hands the untried alternatives of its oldest choice point to a
//! [`Job`]: a search of its own over a copy of the store (`Search::split`). Jobs wait in
//! the run queue's list of jobs, and a worker takes one only when no task is waiting. What
//! the jobs have found, and which are not yet exhausted, is kept in the [`Record`] of the
//! query.
//!
//! A job under a worker runs in turns of one quantum. At the end of a turn it splits again
//! if a worker waits, and then goes on under the same worker, taking no lock, as long as
//! nothing else wants that worker (`Shared::job_may_go_on`): no task waits, every job on the
//! list has a waiting worker to take it or this one has not had its [`ROUND`] of turns, and the
//! run is not stopping. Otherwise it goes to
//! the back of the list and the worker takes what comes next, a task first, under the same
//! lock (`Shared::requeue_job`), as a task does at the end of its turn. So a job never
//! delays a task by more than one turn, and jobs take turns when there are more of them
//! than workers. A job of `all` keeps its answers until it is exhausted, and then hands
//! them in with the count of open jobs, under one lock.
//!
//! What this costs grows with the workers and not with the work, so it is kept small. A search
//! promises a part before it splits (`Shared::wants_work`), or else every worker that ends a
//! turn while one other waits would hand over a part for it. Jobs that wait for a worker have
//! their owner to run them, so the others need not make room for them after every turn. And the
//! owner is woken only if it waits ([`tell`]).
//!
//! **Depth-first order**, for `once` and `if`. A search that hands over its oldest choice
//! point keeps the tree below its current path, which comes first; the part goes after it,
//! and before the parts the search handed over earlier, which come from older choice
//! points further up. So the task's own part is always the first, and each part has a key
//! ([`Job::key`]): the key of the search it came from (empty for the task's own) followed by
//! `u32::MAX - i` for the `i`-th part that search handed over. Keys compare
//! lexicographically, a prefix first, which is depth-first order. A job that finds an
//! answer stops there and keeps its store; every part after it is cancelled, since none of
//! them can hold the first answer, and ends at its next turn.
//!
//! The task stays an ordinary task, in status `srch` and on the run queue: halting,
//! reports and fairness see nothing new. When its own part is exhausted, it runs jobs of
//! its record in its own turns, so its search makes progress whenever it is scheduled (F2),
//! however busy the workers are: the job it kept from its last turn, or else one that no
//! worker runs (for `once` and `if`, the first in depth-first order). When every open job is
//! running elsewhere, it waits until one of them ends a turn (unless a task is waiting for
//! the worker; then it does not wait), and ends its own turn. The first job to end a turn
//! while the owner waits answers it ([`answer`]): it splits off a part of its tree for the
//! owner, or, with no choice point left, hands over itself, and wakes the owner. The owner
//! keeps that job across its turns. A job under a worker is always in [`help`], which never
//! waits, so the wait ends within a quantum of that job. `all` ends when no job is open:
//! the answers of the task and of all jobs are the answers of the query. `once` and `if`
//! end when the task's own search finds an answer, or when the first part that is not
//! exhausted holds one, whose bindings the task then takes ([`decide`]), or when every part
//! is exhausted.
//!
//! Lock order: the run queue, then a record; `help` takes the record's lock with no other.

use crate::code::{Code, TermId};
use crate::engine::{Found, Search};
use crate::rt::{Shared, Work, lock};
use crate::store::{Cell, Store};
use crate::sync::{AtomicBool, Condvar, Mutex, MutexGuard, Ordering};
use std::collections::BTreeMap;
use std::sync::{Arc, PoisonError};
use streamlog_core::Term;

/// What a search collects: the answers of `all`, read through its template, or the first
/// answer of `once` and `if`.
#[derive(Clone, Copy, Debug)]
pub enum Kind {
    All(TermId),
    First,
}

/// What the parts of one search share.
#[derive(Default)]
pub struct Record {
    state: Mutex<State>,
    /// Notified when a job is exhausted, finds the first answer's candidate, goes back to
    /// the list of jobs, or is handed to the owner.
    changed: Condvar,
    /// Whether the query is over for its jobs: it faulted (`all`) or is decided (`once`,
    /// `if`). Written under the lock of `state`, read without it at the start of every turn
    /// of a job.
    over: AtomicBool,
    /// Whether the owner waits in [`finish`] or [`decide`] for a job to end a turn, with no
    /// job of its own: the next job to end a turn answers it. Written under the lock of
    /// `state`, read without it.
    waiting: AtomicBool,
}

// Without the state: printing a task must not take a lock.
impl std::fmt::Debug for Record {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.write_str("Record { .. }")
    }
}

/// The record as the task that owns it holds it. The record holds jobs (`mine`, `Answered`) and
/// each job holds its record, so somebody has to break that circle: when the task lets go of
/// its record, for whatever reason, the record is closed. (Until 0.4.13 a run that was stopped
/// while its owner had a job kept that job, with its store and its answers, for as long as the
/// process lived.)
#[derive(Default, Debug)]
pub struct Owned(Arc<Record>);

impl std::ops::Deref for Owned {
    type Target = Arc<Record>;
    fn deref(&self) -> &Arc<Record> {
        &self.0
    }
}

/// A task is copied only where it splits in two (R-PAR), between its queries, when it has no
/// record. A copy of the record would close the search of the original when it is dropped.
impl Clone for Owned {
    fn clone(&self) -> Owned {
        unreachable!("a task that searches is not copied")
    }
}

impl Drop for Owned {
    fn drop(&mut self) {
        close(&self.0);
    }
}

#[derive(Default)]
struct State {
    /// `all`: the answers of the jobs that are exhausted.
    answers: Vec<Term>,
    /// The jobs that are not exhausted: on the list of jobs, under a worker or the owner's.
    open: usize,
    /// How often a job has ended a turn and told the owner: exhausted, stopped at an
    /// answer, left on the list of jobs, or handed to the owner.
    changes: u64,
    /// The job the owner runs in its turns: kept from its last turn, or handed to it by
    /// [`answer`]. It counts as open.
    mine: Option<Box<Job>>,
    /// `all`: an answer that left a variable in the template (impossible in a well-moded
    /// program).
    fault: Option<String>,
    /// `once` and `if`: the jobs that are not exhausted, in depth-first order, by key.
    order: BTreeMap<Vec<u32>, Place>,
    /// `once` and `if`: how many parts the owner's own search has handed over.
    handed: u32,
    /// `once` and `if`: the size of the owner's store when its search began. The cells
    /// below it are the ones an answer binds.
    cells: u32,
}

/// A job of `once` or `if` in depth-first order.
enum Place {
    /// Searching, on the list, under a worker or the owner's; the flag cancels it.
    Open(Arc<AtomicBool>),
    /// Stopped at an answer, with the store that holds its bindings.
    Answered(Box<Job>),
}

/// A part of the search tree of a task's query, with a store of its own. One worker makes several, one after the other, and others
/// run them: none shares a line of the cache with its neighbour.
#[repr(align(128))]
pub struct Job {
    pub record: Arc<Record>,
    search: Search,
    store: Store,
    kind: Kind,
    /// The frame the template of `all` is read in.
    base: u32,
    /// `all`: the answers this job has found, handed to the record when it is exhausted.
    found: Vec<Term>,
    /// `once` and `if`: the place of the job in depth-first order (see the module), the
    /// number of parts it has handed over, and the flag that cancels it.
    key: Vec<u32>,
    handed: u32,
    cancelled: Option<Arc<AtomicBool>>,
}

impl Job {
    /// The place of the job in depth-first order (`once` and `if`; empty for `all`).
    pub fn key(&self) -> &[u32] {
        &self.key
    }

    /// The names the part of a search holds (`collect`): its store, its answers, the
    /// tuples of its sub-searches.
    pub fn visit(&self, marks: &mut crate::collect::Marks) {
        marks.store(&self.store);
        for t in &self.found {
            marks.term(t);
        }
        self.search.for_each_term(|t| marks.term(t));
    }
}

impl Record {
    /// The names the record of a search holds (`collect`): the answers handed in, the
    /// job the owner keeps, and the jobs stopped at an answer.
    pub fn visit(&self, marks: &mut crate::collect::Marks) {
        let state = lock(&self.state);
        for t in &state.answers {
            marks.term(t);
        }
        if let Some(job) = &state.mine {
            job.visit(marks);
        }
        for place in state.order.values() {
            if let Place::Answered(job) = place {
                job.visit(marks);
            }
        }
    }
}

/// Registers a part that was split off a search: it counts as open, and for `once` and
/// `if` it takes its place after the search it came from, `of` (the key of that search and
/// the number of parts it has handed over; `None` for the owner's own search). `None` if
/// that search has been cancelled meanwhile: everything in it lies after an answer.
fn register(
    record: &Arc<Record>,
    state: &mut State,
    (search, store): (Search, Store),
    kind: Kind,
    base: u32,
    of: Option<(&[u32], &mut u32)>,
) -> Option<Box<Job>> {
    let (key, cancelled) = match kind {
        Kind::All(_) => (Vec::new(), None),
        Kind::First => {
            let (parent, handed): (&[u32], &mut u32) = match of {
                Some((parent, handed)) => {
                    if !state.order.contains_key(parent) {
                        return None;
                    }
                    (parent, handed)
                }
                None => (&[], &mut state.handed),
            };
            let mut key = parent.to_vec();
            key.push(u32::MAX - *handed);
            *handed += 1;
            let flag = Arc::new(AtomicBool::new(false));
            state.order.insert(key.clone(), Place::Open(flag.clone()));
            (key, Some(flag))
        }
    };
    state.open += 1;
    Some(Box::new(Job {
        record: record.clone(),
        search,
        store,
        kind,
        base,
        found: Vec::new(),
        key,
        handed: 0,
        cancelled,
    }))
}

/// How many turns a job takes under one worker before it makes room for the jobs that wait for
/// one. (One under loom, so that the models go both ways.)
const ROUND: u32 = if cfg!(loom) { 1 } else { 64 };

/// A change that the owner may be waiting for: counted, and the owner woken if it waits. It
/// raises its flag under this lock and holds the lock until it waits, so the flag tells.
fn tell(record: &Record, mut state: MutexGuard<'_, State>) {
    state.changes += 1;
    let waits = record.waiting.load(Ordering::SeqCst);
    drop(state);
    if waits {
        record.changed.notify_all();
    }
}

/// The jobs the owner's search hands over while workers wait for work. `record` is created
/// for the first of them.
pub fn offer_parts(
    rt: &Shared,
    search: &mut Search,
    store: &Store,
    record: &mut Option<Owned>,
    kind: Kind,
    base: u32,
) {
    while let Some(_promise) = rt.wants_work() {
        let cells = search.cells();
        let Some(part) = search.split(store) else { return };
        let record = Arc::clone(record.get_or_insert_with(Owned::default));
        let job = {
            let mut state = lock(&record.state);
            state.cells = cells;
            register(&record, &mut state, part, kind, base, None)
        };
        let Some(job) = job else { return };
        rt.splits.fetch_add(1, std::sync::atomic::Ordering::Relaxed);
        rt.offer_job(job);
    }
}

/// The parts a job hands over while workers wait for work.
fn offer_more(rt: &Shared, job: &mut Job) {
    while let Some(_promise) = rt.wants_work() {
        let Some(part) = job.search.split(&job.store) else { return };
        let more = {
            let mut state = lock(&job.record.state);
            register(&job.record, &mut state, part, job.kind, job.base, Some((&job.key, &mut job.handed)))
        };
        let Some(more) = more else { return };
        rt.splits.fetch_add(1, std::sync::atomic::Ordering::Relaxed);
        rt.offer_job(more);
    }
}

/// Turns of a job under a worker, of at most `quantum` steps each. Between turns the job
/// goes on, taking no lock, while nothing else wants the worker (see the module). Returns
/// what the worker runs next; `None` when the run is over.
pub fn help(rt: &Shared, mut job: Box<Job>, quantum: u32) -> Option<Work> {
    let mut turns = 0;
    loop {
        if streamlog_memory::exceeded() {
            // The run stops; the job goes back on the list and is dropped with it.
            rt.memory_stop();
        }
        let mut budget = quantum;
        let paused = turn(rt, job, &mut budget);
        if rt.config.counters && budget < quantum {
            crate::counters::count(|c| {
                c.turns += 1;
                c.transitions += u64::from(quantum - budget);
            });
        }
        let Some(mut paused) = paused else { return rt.next_work(true) };
        if paused.record.waiting.load(Ordering::SeqCst) {
            match answer(rt, paused) {
                Some(rest) => paused = rest,
                None => return rt.next_work(true),
            }
        }
        turns += 1;
        if rt.job_may_go_on(turns < ROUND) {
            job = paused;
            continue;
        }
        // Back on the list, and counted as a change if it stays there: an owner that saw
        // no change can then wait without missing the job (`finish`).
        let record = paused.record.clone();
        let (next, left) = rt.requeue_job(paused);
        if left {
            tell(&record, lock(&record.state));
        }
        // `None`: the run is over (then `next_work` says so at once) or a collection is
        // wanted, which the worker waits for now that the owner has been told.
        return next.or_else(|| rt.next_work(false));
    }
}

/// The owner waits for a job to run (`finish`, `decide`): the first job to see it splits
/// off a part of its tree at its oldest choice point for the owner and goes on, or, with no
/// choice point left, hands over itself. `Some` with the job if it stays under this worker.
fn answer(rt: &Shared, mut job: Box<Job>) -> Option<Box<Job>> {
    let record = job.record.clone();
    let rest = {
        let mut state = lock(&record.state);
        // Another job answered first, or the owner stopped waiting.
        if !record.waiting.swap(false, Ordering::SeqCst) {
            return Some(job);
        }
        debug_assert!(state.mine.is_none(), "an owner that waits has no job of its own");
        let Job { search, store, key, handed, kind, base, .. } = &mut *job;
        let part = search.split(store);
        let rest = match part
            .and_then(|part| register(&record, &mut state, part, *kind, *base, Some((key, handed))))
        {
            Some(part) => {
                rt.splits.fetch_add(1, std::sync::atomic::Ordering::Relaxed);
                rt.answered[0].fetch_add(1, std::sync::atomic::Ordering::Relaxed);
                state.mine = Some(part);
                Some(job)
            }
            // No choice point left: the job itself. (Or the job is cancelled, and its part
            // was not needed: then the owner runs it, which ends it.)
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

/// A turn of a job: its search runs until `budget` steps are taken, its part of the tree is
/// exhausted, or (`once`, `if`) it finds an answer, and takes at least one step, so that a
/// job that is scheduled makes progress. A job that is paused splits off parts if workers
/// wait, and is returned. One that has ended is handed in to its record.
fn turn(rt: &Shared, mut job: Box<Job>, budget: &mut u32) -> Option<Box<Job>> {
    // After a fault, or once the query is decided, or the job is cancelled, it has nothing
    // left to find: it ends without a step. (A job left running would search for nothing,
    // and forever if its part is infinite, keeping its worker busy, so that the run would
    // never be found quiescent.)
    if job.record.over.load(Ordering::SeqCst)
        || job.cancelled.as_ref().is_some_and(|c| c.load(Ordering::SeqCst))
    {
        hand_in(*job, None);
        return None;
    }
    let code = &rt.code;
    let mut steps = (*budget).max(1);
    let fault = loop {
        match job.search.run(code, &mut job.store, &mut steps) {
            Found::Answer => match job.kind {
                Kind::All(template) => match job.store.resolve(code, Cell::code(template, job.base)) {
                    Some(v) => {
                        job.found.push(v);
                        // An answer that a task collects is a transition of its own; so is this one.
                        steps = steps.saturating_sub(1);
                    }
                    None => break Some("an answer leaves a variable in the template"),
                },
                Kind::First => {
                    *budget = steps.min(*budget);
                    answered(job);
                    return None;
                }
            },
            Found::Exhausted => break None,
            Found::Paused => {
                *budget = steps.min(*budget);
                offer_more(rt, &mut job);
                return Some(job);
            }
        }
    };
    *budget = steps.min(*budget);
    hand_in(*job, fault);
    None
}

/// A job ends: exhausted, after a fault, or because the query is over or the job
/// cancelled. Its answers go to the record (`all`), and it no longer counts as open or
/// (`once`, `if`) has a place in the order. The answers first, under the same lock: the
/// owner cannot see the count reach zero before they are in.
fn hand_in(job: Job, fault: Option<&str>) {
    let Job { record, mut found, search, store, key, kind, .. } = job;
    drop((search, store));
    {
        let mut state = lock(&record.state);
        state.answers.append(&mut found);
        if let Some(why) = fault {
            if state.fault.is_none() {
                state.fault = Some(why.to_string());
                record.over.store(true, Ordering::SeqCst);
            }
        }
        if let Kind::First = kind {
            if let Some(Place::Open(_)) = state.order.get(&key) {
                state.order.remove(&key);
            }
        }
        state.open -= 1;
        tell(&record, state);
    }
}

/// A job of `once` or `if` has found an answer: it stops there and keeps its store, and
/// every part after it is cancelled. (A job that was cancelled meanwhile is dropped.)
fn answered(job: Box<Job>) {
    let record = job.record.clone();
    let after = {
        let mut state = lock(&record.state);
        if !matches!(state.order.get(&job.key), Some(Place::Open(_))) {
            state.open -= 1;
            tell(&record, state);
            return;
        }
        // The keys after this one: the smallest is the key followed by 0.
        let mut next = job.key.clone();
        next.push(0);
        let after = state.order.split_off(&next);
        for place in after.values() {
            if let Place::Open(flag) = place {
                flag.store(true, Ordering::SeqCst);
            }
        }
        state.order.insert(job.key.clone(), Place::Answered(job));
        tell(&record, state);
        after
    };
    // The answers after this one, with their stores, are released outside the lock.
    drop(after);
}

/// The owner's search of `all` faulted: the jobs it handed over end at their next turn.
pub fn abandon(record: &Record, why: &str) {
    let mut state = lock(&record.state);
    if state.fault.is_none() {
        state.fault = Some(why.to_string());
        record.over.store(true, Ordering::SeqCst);
    }
}

/// The query is over for its jobs: every one ends at its next turn, and the answers held and the
/// owner's job are released. Also when the owner lets go of the record ([`Owned`]).
pub fn close(record: &Record) {
    let (order, mine) = {
        let mut state = lock(&record.state);
        record.over.store(true, Ordering::SeqCst);
        (std::mem::take(&mut state.order), state.mine.take())
    };
    drop((order, mine));
}

/// The owner waits until a job ends a turn, unless a task waits for its worker: but only
/// if none has done so since the count was `seen`, or its notification is already past.
/// The first job to end a turn answers the owner, so the wait ends within a quantum.
fn wait_for_a_job(rt: &Shared, record: &Record, seen: u64) {
    if !rt.tasks_waiting() {
        let state = lock(&record.state);
        if state.changes == seen {
            record.waiting.store(true, Ordering::SeqCst);
            let state = record.changed.wait(state).unwrap_or_else(PoisonError::into_inner);
            record.waiting.store(false, Ordering::SeqCst);
            drop(state);
        }
    }
}

/// The owner's side of `all`, once its own part of the tree is exhausted: runs jobs of
/// `record` within `budget`, its own job or else one that no worker runs, and at least one
/// move in every turn, however short (as `Task::seek` takes at least one step). `Some` with
/// the answers of all jobs when none is open any more; `None` when the turn is over first.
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
            // No open job is the owner's or on the list, so each is under another worker.
            // Then the turn ends.
            None => {
                wait_for_a_job(rt, record, seen);
                *budget = 0;
            }
        }
    }
}

/// The owner's side of `once` and `if`, once its own part of the tree is exhausted: runs
/// jobs of `record` within `budget`, the first in depth-first order among its own job and
/// those that no worker runs, and at least one move in every turn. `Some(Ok(true))` when
/// the first part that is not exhausted holds an answer: its bindings are then in `store`,
/// which must be as it was when the search began. `Some(Ok(false))` when every part is
/// exhausted. `Some(Err)` if the answer leaves a variable of the task unbound (impossible
/// in a well-moded program). `None` when the turn is over first.
pub fn decide(
    rt: &Shared,
    record: &Arc<Record>,
    budget: &mut u32,
    store: &mut Store,
) -> Option<Result<bool, String>> {
    let mut moved = false;
    loop {
        let (seen, mine) = {
            let mut state = lock(&record.state);
            let first = state.order.first_key_value().map(|(_, place)| matches!(place, Place::Answered(_)));
            match first {
                None => {
                    drop(state);
                    close(record);
                    return Some(Ok(false));
                }
                Some(true) => {
                    let Some((_, Place::Answered(job))) = state.order.pop_first() else {
                        unreachable!("the first place holds an answer")
                    };
                    let cells = state.cells;
                    drop(state);
                    close(record);
                    return Some(adopt(&rt.code, store, &job.store, cells));
                }
                Some(false) => {}
            }
            if *budget == 0 && moved {
                return None;
            }
            (state.changes, state.mine.take())
        };
        moved = true;
        // The first job in depth-first order that the owner can run.
        let job = match mine {
            None => rt.take_first_job(record, None),
            Some(mine) => match rt.take_first_job(record, Some(&mine.key)) {
                Some(first) => {
                    rt.offer_job(mine);
                    Some(first)
                }
                None => Some(mine),
            },
        };
        match job {
            Some(job) => {
                if let Some(paused) = turn(rt, job, budget) {
                    lock(&record.state).mine = Some(paused);
                }
            }
            None => {
                wait_for_a_job(rt, record, seen);
                *budget = 0;
            }
        }
    }
}

/// R-ONCE-YES and R-IF-YES for an answer that a job found: the bindings of the answer, from
/// the job's store, into the owner's store as it was when the search began. These are the
/// cells below `cells` that are unbound in the owner's store and bound in the job's, each
/// made independent of the frames of the search (as `Search::commit` does).
fn adopt(code: &Code, store: &mut Store, from: &Store, cells: u32) -> Result<bool, String> {
    for c in 0..cells as usize {
        if store.cells[c].is_unbound() && !from.cells[c].is_unbound() {
            store.cells[c] = from
                .detach_into(code, Cell::to(c as u32), store)
                .ok_or_else(|| "an answer leaves a variable of the task unbound".to_string())?;
        }
    }
    Ok(true)
}
