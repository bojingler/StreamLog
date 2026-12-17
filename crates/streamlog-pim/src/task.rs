//! A task: a resumable interpreter state over the compiled form of a process.
//!
//! The process of a task in the sense of §3.1 is the code at `node`, read in the frame at
//! `base`, followed by the continuations in `frames`, under the bindings of `store`. A
//! procedure call (R-PROC) starts a new frame for the body and leaves the continuation on
//! `frames`; that is `B ▹ P` without copying `P`.
//!
//! [`run`] executes transitions of one task until the task yields: it suspends, ends,
//! fails, parks at a receive on an environment channel, or has used its quantum (§5, F1).

use crate::code::{CActual, CCap, CGoal, CProc, CTerm, Code, GoalId, NodeId, TermId};
use crate::engine::{Found, Search};
use crate::groups::{self, Group};
use crate::orpar::{self, Kind, Record};
use crate::rt::{Shared, Stop, lock};
use crate::store::{Cell, Store, Tm, View};
use std::collections::VecDeque;
use std::sync::Arc;
use streamlog_core::{AllKind, ErrorValue, FutState, Label, Name, Term};
use streamlog_delta::{Answer, Arg, Request};

/// The status of a task (§3.1). `srch` is `Run` with a search in progress.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Status {
    Run,
    /// `waitf(φ)`
    WaitF(u32),
    /// `waitc(c)`
    WaitC(u32),
    /// `blk(c)`
    Blk(u32),
    /// At a receive on this environment channel, parked there (F3). In the model the
    /// status is `run`.
    Parked(u32),
}

/// The continuation of a call in progress.
#[derive(Clone, Copy, Debug)]
pub struct Frame {
    pub ret: NodeId,
    pub base: u32,
}

#[derive(Clone, Debug)]
pub struct Task {
    /// For diagnostics only; identities are not observable (§3.1).
    pub id: u64,
    /// The component of the initial process, under the controlled harness.
    pub label: Option<usize>,
    /// The initial task before it splits: the futures it allocates are the `ν` prefix.
    pub root: bool,
    pub node: NodeId,
    pub base: u32,
    pub frames: Vec<Frame>,
    pub store: Store,
    /// The futures whose write capability the task holds: `fwc` of its process (§3.3).
    pub owned: Vec<u32>,
    /// The search for the query form at the head, if one has started.
    pub search: Option<Search>,
    /// The answers that `all` has collected so far.
    pub answers: Vec<Term>,
    /// The parts of the search of `all`, `once` or `if` that workers took over (`orpar`),
    /// if any.
    pub record: Option<Arc<Record>>,
    pub status: Status,
    /// The value of the R-IN step that ended the parking.
    pub input: Option<Term>,
    /// The answer to the request of the `@gpu all` query at the head. It has no effect
    /// before the transition of the query is taken (§5.1, *Staging and commitment*).
    pub delivered: Option<Answer>,
    /// The collection forms the task has completed; the query at the head is the next.
    pub committed: u32,
    /// `grp(i)`, the group of the task (v0.13), or `None` for `⊤`.
    pub group: Option<Arc<Group>>,
}

/// How far a call of [`run`] may go.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Mode {
    /// A turn on a worker: at most this many transitions, then the task yields (F1).
    Quantum(u32),
    /// Initialization of the controlled harness: the R-NEWF steps of the prefix only.
    Prefix,
    /// `release` of the controlled harness: up to the next stop point (§5.1), within this
    /// many transitions.
    Release(u32),
    /// `commit` of the controlled harness: the collection form at the head and no more,
    /// within this many transitions.
    Commit(u32),
}

/// How a call of [`run`] ended.
pub enum Ran {
    /// The task is still runnable: its quantum is used up, the prefix is allocated, or the
    /// collection form of a `commit` has succeeded.
    Yielded(Box<Task>),
    /// `release` stopped at a collection form that has not started.
    AtQuery(Box<Task>),
    /// A command of the controlled harness did not come to its end within its budget.
    Budget(Box<Task>),
    /// The task is in the wait queue of a future or a channel.
    Suspended,
    /// The task is parked on an environment channel.
    Parked,
    /// The task stands at a `@gpu all` query and is with the batcher, which brings it back
    /// to the run queue with the answer. Its status is `run`.
    Staged,
    Ended,
    Failed,
    /// The run was stopped; the task no longer matters.
    Stopped,
}

impl Task {
    pub fn new(id: u64, node: NodeId) -> Task {
        Task {
            id,
            label: None,
            root: false,
            node,
            base: 0,
            frames: Vec::new(),
            store: Store::default(),
            owned: Vec::new(),
            search: None,
            answers: Vec::new(),
            record: None,
            status: Status::Run,
            input: None,
            delivered: None,
            committed: 0,
            group: None,
        }
    }

    /// The `@gpu all` form at the head, if there is one: its query and its template.
    fn bulk_head(&self, code: &Code) -> Option<(GoalId, TermId)> {
        match code.node(self.node) {
            CProc::All { kind: AllKind::Gpu, template, query, .. } => Some((*query, *template)),
            _ => None,
        }
    }

    /// The request for the `@gpu all` query at the head: the query under the bindings of
    /// the task, and the columns that its template needs. `Ok(None)` if no such query is
    /// at the head. Reading it changes nothing (§5.1, *Staging and commitment*, rule 1).
    pub fn request(&self, code: &Code) -> Result<Option<Request>, String> {
        let Some((query, template)) = self.bulk_head(code) else { return Ok(None) };
        let CGoal::Call(p, args, _) = code.goal(query) else {
            return Err("a bulk query on a built-in predicate".into());
        };
        let base = self.base;
        // The variable of each column, if the argument is an unbound variable.
        let mut cells: Vec<Option<u32>> = Vec::with_capacity(args.len());
        let mut pattern = Vec::with_capacity(args.len());
        for a in args {
            let tm = Tm::Code(*a, base);
            let (cell, arg) = match self.store.view(code, &tm) {
                View::Var(cell) => {
                    let first = cells.iter().position(|c| *c == Some(cell)).unwrap_or(cells.len());
                    (Some(cell), Arg::Var(first))
                }
                _ => match self.store.resolve(code, &tm) {
                    Some(v) => (None, Arg::Const(v)),
                    // Rows consist of constants (§1.6): none unifies with a term that is
                    // neither ground nor a variable.
                    None => (None, Arg::Void),
                },
            };
            cells.push(cell);
            pattern.push(arg);
        }
        let mut wanted = Vec::new();
        self.store.variables(code, &Tm::Code(template, base), &mut wanted);
        let project = (0..args.len())
            .filter(|k| pattern[*k] == Arg::Var(*k) && cells[*k].is_some_and(|c| wanted.contains(&c)))
            .collect();
        Ok(Some(Request { pred: code.pred(*p).name.clone(), args: pattern, project }))
    }

    /// `{ tη }` over the answers of the request for the query at the head: the template
    /// under each row of the answer. The bindings of a row do not outlast it.
    fn collect(&mut self, code: &Code, answer: &Answer) -> Result<Vec<Term>, String> {
        let Some(request) = self.request(code)? else {
            return Err("an answer arrived for a task that is not at a bulk query".into());
        };
        let Some((query, template)) = self.bulk_head(code) else { unreachable!("checked by `request`") };
        let CGoal::Call(_, args, _) = code.goal(query) else { unreachable!("checked by `request`") };
        let base = self.base;
        let store = &mut self.store;
        let limit = store.trail_limit;
        store.trail_limit = store.cells.len() as u32;
        let mark = store.trail.len();
        let mut out = Vec::with_capacity(answer.rows.len());
        let mut wrong = None;
        for row in &answer.rows {
            if row.len() != request.project.len() {
                wrong = Some("an answer row does not have the columns of the projection");
                break;
            }
            let bound =
                request.project.iter().zip(row).all(|(k, v)| store.unify_value(code, args[*k], base, v));
            match store.resolve(code, &Tm::Code(template, base)) {
                Some(v) if bound => out.push(v),
                Some(_) => wrong = Some("an answer row does not fit the query variables"),
                None => wrong = Some("an answer leaves a variable in the template"),
            }
            store.undo_to(mark);
        }
        store.trail_limit = limit;
        match wrong {
            Some(why) => Err(why.into()),
            None => Ok(out),
        }
    }

    /// Whether the head of the process is a collection form.
    pub fn at_collection(&self, code: &Code) -> bool {
        matches!(code.node(self.node), CProc::All { .. })
    }

    /// One run of the search for the query form at the head; R-QUERY starts it.
    fn seek(&mut self, code: &Code, query: GoalId, budget: &mut u32) -> Found {
        let base = self.base;
        let store = &mut self.store;
        let search = self.search.get_or_insert_with(|| Search::start(store, query, base));
        // The search takes at least one step in every turn of the task, however short the
        // turn is: a task that is scheduled makes progress.
        let mut steps = (*budget).max(1);
        let found = search.run(code, &mut self.store, &mut steps);
        *budget = steps.min(*budget);
        found
    }

    /// R-QUERY, R-SEARCH and the decision of `once` and `if`: `Some(Ok(true))` when the
    /// first answer of the depth-first traversal is found, with its bindings in the store
    /// (R-ONCE-YES, R-IF-YES); `Some(Ok(false))` when the traversal ends without one;
    /// `None` while the query is undecided. Workers that wait take over parts of the tree,
    /// on a turn of the machine's own scheduler (`orpar`).
    fn first(
        &mut self,
        rt: &Shared,
        query: GoalId,
        budget: &mut u32,
        mode: Mode,
    ) -> Option<Result<bool, String>> {
        let code: &Code = &rt.code;
        // The task's own part is exhausted, and workers still search parts of the tree that
        // it handed over.
        if self.search.is_none()
            && let Some(record) = self.record.clone()
        {
            let decided = orpar::decide(rt, &record, budget, &mut self.store);
            if decided.is_some() {
                self.record = None;
            }
            return decided;
        }
        match self.seek(code, query, budget) {
            Found::Paused => {
                if matches!(mode, Mode::Quantum(_))
                    && let Some(search) = self.search.as_mut()
                {
                    orpar::offer_parts(rt, search, &self.store, &mut self.record, Kind::First, self.base);
                }
                None
            }
            // The task's own part comes first in depth-first order: its answer is the first.
            Found::Answer => {
                if let Some(search) = self.search.take() {
                    search.commit(code, &mut self.store);
                }
                if let Some(record) = self.record.take() {
                    orpar::close(&record);
                }
                Some(Ok(true))
            }
            // With parts out, the next move decides from them.
            Found::Exhausted => {
                self.end_search();
                if self.record.is_some() { None } else { Some(Ok(false)) }
            }
        }
    }

    fn end_search(&mut self) {
        if let Some(search) = self.search.take() {
            search.finish(&mut self.store);
        }
    }

    /// The name that the term denotes, if it denotes one.
    fn name_at(&self, code: &Code, t: TermId) -> Option<Name> {
        let name = |t: &Term| match t {
            Term::Name(n) => Some(n.clone()),
            _ => None,
        };
        match self.store.view(code, &Tm::Code(t, self.base)) {
            View::Val(v) => name(v.as_ref()),
            View::Code(id, _) => match code.term(id) {
                CTerm::Ground(t) => name(t),
                _ => None,
            },
            View::Var(_) | View::Cap(_) => None,
        }
    }

    /// The future of a write-capability position.
    fn cap_at(&self, code: &Code, w: CCap) -> Option<u32> {
        match w {
            CCap::OfFuture(slot) => match self.store.view(code, &Tm::Cell(self.base + slot)) {
                View::Val(v) => match v.as_ref() {
                    Term::Name(Name::Alloc(_, _, id)) => Some(*id),
                    _ => None,
                },
                _ => None,
            },
            CCap::Slot(slot) => match self.store.view(code, &Tm::Cell(self.base + slot)) {
                View::Cap(f) => Some(f),
                _ => None,
            },
        }
    }

    /// The cell that stands for an actual in the frame of the callee. With `detached` the
    /// cell refers to no frame of the caller; `None` if there is no such cell.
    fn arg_cell(&self, code: &Code, e: &CActual, detached: bool) -> Option<Cell> {
        match e {
            CActual::Cap(w) => self.cap_at(code, *w).map(Cell::Cap),
            CActual::Term(t) => {
                let tm = Tm::Code(*t, self.base);
                if detached { self.store.detach(code, &tm) } else { Some(self.store.param(code, &tm)) }
            }
        }
    }

    fn set_slot(&mut self, slot: u32, v: Term) {
        let cell = (self.base + slot) as usize;
        self.store.cells[cell] = Cell::Val(Arc::new(v));
    }

    /// `A = { tη | ā ∈ ext(p), η = mgu(ū, ā) exists }` of R-TAB-ALL and R-GPU-ALL.
    fn bulk(&mut self, code: &Code, query: GoalId, template: TermId) -> Result<Vec<Term>, String> {
        let CGoal::Call(p, args, _) = code.goal(query) else {
            return Err("a bulk query on a built-in predicate".into());
        };
        let pred = code.pred(*p);
        let base = self.base;
        if let Some(rows) = &pred.ext {
            return self.answers_from(code, args, rows.iter().map(Vec::as_slice), template);
        }
        // A predicate that only v0.12 makes GPU-eligible: `ext(p)(V̄)` at the values of its
        // relation positions, which are ground here (§3.6, R-TAB-ALL), computed or kept.
        let Some(relations) = &code.relations else {
            return Err(format!("`{}` has no extension: it is not GPU-eligible", pred.name));
        };
        let Some(inputs) = relations.inputs(&pred.name) else {
            return Err(format!("`{}` has no extension: it is not GPU-eligible", pred.name));
        };
        let mut vs = Vec::with_capacity(inputs.len());
        for &i in inputs {
            match self.store.resolve(code, &Tm::Code(args[i], base)) {
                Some(v) => vs.push(v),
                None => return Err(format!("a relation argument of `{}` is not a value", pred.name)),
            }
        }
        let rows = relations.ext_at(&pred.name, &vs)?;
        let columns: Vec<TermId> =
            args.iter().enumerate().filter(|(i, _)| !inputs.contains(i)).map(|(_, a)| *a).collect();
        self.answers_from(code, &columns, rows.iter().map(Vec::as_slice), template)
    }

    /// `{ tη | ā ∈ rows, η = mgu(ū, ā) exists }`, where `columns` are the arguments `ū` that
    /// the rows give values to. The bindings of a row do not outlast it.
    fn answers_from<'r>(
        &mut self,
        code: &Code,
        columns: &[TermId],
        rows: impl Iterator<Item = &'r [Term]>,
        template: TermId,
    ) -> Result<Vec<Term>, String> {
        let base = self.base;
        let store = &mut self.store;
        let limit = store.trail_limit;
        store.trail_limit = store.cells.len() as u32;
        let mark = store.trail.len();
        let mut answers = Vec::new();
        let mut open = false;
        for row in rows {
            if columns.len() == row.len()
                && columns.iter().zip(row).all(|(a, v)| store.unify_value(code, *a, base, v))
            {
                match store.resolve(code, &Tm::Code(template, base)) {
                    Some(v) => answers.push(v),
                    None => open = true,
                }
            }
            store.undo_to(mark);
        }
        store.trail_limit = limit;
        if open { Err("an answer leaves a variable in the template".into()) } else { Ok(answers) }
    }
}

/// R-WAKE for the task at the head of a wait queue, if there is one (F4, F6). Called
/// under the lock of the resource; the caller dispatches the task after releasing it.
fn wake_one(queue: &mut VecDeque<Box<Task>>, rt: &Shared) -> Option<Box<Task>> {
    let mut task = queue.pop_front()?;
    task.status = Status::Run;
    rt.woken(1);
    Some(task)
}

/// R-ERROR: the label `err(e)`, the removal of the task, and the poisoning of every future
/// whose write capability it still holds; their waiters are woken.
fn raise(task: Box<Task>, rt: &Shared, e: ErrorValue) -> Ran {
    // A member of a group (v0.13): the label `caught(e)`, and the marks of its group and of
    // the groups below it; a doomed member does not fail but is removed (R-KILL).
    if let Some(group) = task.group.clone() {
        let marked = {
            let mut inner = lock(&group.inner);
            if inner.mark.is_some() {
                drop(inner);
                return kill(task, rt);
            }
            groups::mark(&group, &mut inner, &e)
        };
        rt.emit(Label::Caught(e.clone()));
        for f in &task.owned {
            rt.resolve(*f, FutState::Err(e.clone()));
        }
        if let Some(record) = &task.record {
            orpar::close(record);
        }
        groups::wake_doomed(rt, &marked);
        drop(task);
        groups::leave(rt, &group);
        rt.gone();
        return Ran::Failed;
    }
    rt.emit_error(&e);
    for f in &task.owned {
        rt.resolve(*f, FutState::Err(e.clone()));
    }
    drop(task);
    rt.gone();
    Ran::Failed
}

/// R-KILL (v0.13): a doomed task is removed silently; the futures it owns are poisoned with
/// `aborted`, and it leaves its group, which may end.
fn kill(task: Box<Task>, rt: &Shared) -> Ran {
    for f in &task.owned {
        rt.resolve(*f, FutState::Err(ErrorValue::Aborted));
    }
    if let Some(record) = &task.record {
        orpar::close(record);
    }
    let group = task.group.clone();
    drop(task);
    if let Some(group) = group {
        groups::leave(rt, &group);
    }
    rt.gone();
    Ran::Ended
}

/// A state for which the specification has no rule: the run is stopped.
fn fault(task: Box<Task>, rt: &Shared, why: &str) -> Ran {
    rt.stop(Stop::Fault(format!("task {}: {why}", task.id)));
    Ran::Stopped
}

/// R-PAR: the task becomes the task of the left component and a new task for the right
/// one. Each has its own copy of the variables; the write capabilities go to the side in
/// which they occur. `Err` gives the task back if its head is not a composition.
pub fn split(mut task: Box<Task>, rt: &Shared) -> Result<(Box<Task>, Box<Task>), Box<Task>> {
    let code: &Code = &rt.code;
    let CProc::Par { left, right, left_caps } = code.node(task.node) else {
        return Err(task);
    };
    let left_owned: Vec<u32> = left_caps.iter().filter_map(|w| task.cap_at(code, *w)).collect();
    let mut other = task.clone();
    other.id = rt.next_task_id();
    other.owned.retain(|f| !left_owned.contains(f));
    task.owned.retain(|f| left_owned.contains(f));
    (task.node, other.node) = (*left, *right);
    (task.root, other.root) = (false, false);
    Ok((task, other))
}

/// Executes transitions of `task` until it yields.
pub fn run(task: Box<Task>, rt: &Shared, mode: Mode) -> Ran {
    let mut budget = match mode {
        Mode::Quantum(n) | Mode::Release(n) | Mode::Commit(n) => n,
        Mode::Prefix => u32::MAX,
    };
    run_within(task, rt, mode, &mut budget)
}

/// As [`run`], with the transitions the call may take in `budget`, which it counts down:
/// what is left of it when the call returns says how many the call took (a run with a
/// budget of its own, `Config::budget`, gives back what a turn did not use).
pub fn run_within(mut task: Box<Task>, rt: &Shared, mode: Mode, budget: &mut u32) -> Ran {
    let code: &Code = &rt.code;
    loop {
        // The memory limit of the process, at every transition: a single one allocates
        // little, except for the terms it builds.
        if streamlog_memory::exceeded() {
            rt.memory_stop();
            return Ran::Stopped;
        }
        if *budget == 0 {
            return match mode {
                // A safe point: every transition counts against the quantum (F1).
                Mode::Quantum(_) | Mode::Prefix => Ran::Yielded(task),
                Mode::Release(_) | Mode::Commit(_) => Ran::Budget(task),
            };
        }
        *budget -= 1;
        // A doomed member takes no step of its own (v0.13, R-KILL).
        if task.group.as_ref().is_some_and(|g| g.is_marked()) {
            return kill(task, rt);
        }
        let base = task.base;
        let node = code.node(task.node);
        if mode == Mode::Prefix && !matches!(node, CProc::NewFut { .. }) {
            return Ran::Yielded(task);
        }
        match node {
            // R-END, or the return of a call: the continuation runs in the caller's frame.
            CProc::Nil => match task.frames.pop() {
                Some(frame) => (task.node, task.base) = (frame.ret, frame.base),
                None => {
                    let group = task.group.clone();
                    drop(task);
                    if let Some(group) = group {
                        groups::leave(rt, &group);
                    }
                    rt.gone();
                    return Ran::Ended;
                }
            },
            // R-EXISTS
            CProc::Exists(next) => task.node = *next,
            // R-UNIFY, R-UNIFY-FAIL
            CProc::Unify(a, b, next) => {
                if task.store.unify(code, &Tm::Code(*a, base), &Tm::Code(*b, base)) {
                    task.node = *next;
                } else {
                    return raise(task, rt, ErrorValue::Fail);
                }
            }
            // R-NEWC
            CProc::NewChan { slot, capacity, base: name, next } => {
                let id = rt.new_channel(name, *capacity);
                task.set_slot(*slot, Term::Name(Name::Alloc(name.clone(), code.root.clone(), id)));
                task.node = *next;
            }
            // R-NEWF
            CProc::NewFut { slot, base: name, next } => {
                let id = rt.new_future(name);
                task.set_slot(*slot, Term::Name(Name::Alloc(name.clone(), code.root.clone(), id)));
                task.owned.push(id);
                if task.root {
                    rt.note_prefix(name, id);
                }
                task.node = *next;
            }
            CProc::Send(k, t, next) => {
                // A step with an effect: under the lock of the task's group (v0.13).
                let grp = task.group.clone();
                let guard = grp.as_deref().map(|g| lock(&g.inner));
                if guard.as_ref().is_some_and(|g| g.mark.is_some()) {
                    drop(guard);
                    return kill(task, rt);
                }
                let Some(name) = task.name_at(code, *k) else {
                    return fault(task, rt, "a send on something that is not a channel");
                };
                let Some(v) = task.store.resolve(code, &Tm::Code(*t, base)) else {
                    return fault(task, rt, "no rule for a non-ground send");
                };
                match name {
                    // R-OUT
                    Name::Ext(c) => {
                        rt.emit(Label::Out(c, v));
                        task.node = *next;
                    }
                    Name::Alloc(_, _, id) => {
                        let Some(chan) = rt.channel(id) else {
                            return fault(task, rt, "a send on a name without a mailbox");
                        };
                        let mut inner = lock(&chan.inner);
                        if inner.queue.len() < chan.capacity {
                            // R-SEND; the message enables the wake of one receiver.
                            inner.queue.push_back(v);
                            let woken = wake_one(&mut inner.receivers, rt);
                            drop(inner);
                            if let Some(woken) = woken {
                                rt.dispatch(woken);
                            }
                            task.node = *next;
                        } else {
                            // R-SEND-BLK
                            task.status = Status::Blk(id);
                            inner.senders.push_back(task);
                            rt.suspended();
                            return Ran::Suspended;
                        }
                    }
                    Name::Bound(..) => return fault(task, rt, "a send on a name that is not allocated"),
                }
            }
            CProc::Recv(k, slot, next) => {
                let grp = task.group.clone();
                let guard = grp.as_deref().map(|g| lock(&g.inner));
                if guard.as_ref().is_some_and(|g| g.mark.is_some()) {
                    drop(guard);
                    return kill(task, rt);
                }
                let Some(name) = task.name_at(code, *k) else {
                    return fault(task, rt, "a receive on something that is not a channel");
                };
                match name {
                    Name::Ext(c) => match task.input.take() {
                        // The R-IN step was taken, and its label recorded, when the host
                        // supplied the value.
                        Some(v) => {
                            task.set_slot(*slot, v);
                            task.node = *next;
                        }
                        // Not scheduler-ready (F3): the task leaves the run queue.
                        None => {
                            let Some(&ix) = code.ext_index.get(&c) else {
                                return fault(task, rt, "a receive on an undeclared environment channel");
                            };
                            let mut ext = lock(&rt.ext[ix as usize]);
                            task.status = Status::Parked(ix);
                            ext.parked.push_back(task);
                            rt.parked();
                            return Ran::Parked;
                        }
                    },
                    Name::Alloc(_, _, id) => {
                        let Some(chan) = rt.channel(id) else {
                            return fault(task, rt, "a receive on a name without a mailbox");
                        };
                        let mut inner = lock(&chan.inner);
                        match inner.queue.pop_front() {
                            // R-RECV; the free slot enables the wake of one blocked sender.
                            Some(v) => {
                                let woken = wake_one(&mut inner.senders, rt);
                                drop(inner);
                                if let Some(woken) = woken {
                                    rt.dispatch(woken);
                                }
                                task.set_slot(*slot, v);
                                task.node = *next;
                            }
                            // R-RECV-EMPTY
                            None => {
                                task.status = Status::WaitC(id);
                                inner.receivers.push_back(task);
                                rt.suspended();
                                return Ran::Suspended;
                            }
                        }
                    }
                    Name::Bound(..) => return fault(task, rt, "a receive on a name that is not allocated"),
                }
            }
            CProc::Wait(k, slot, next) => {
                let grp = task.group.clone();
                let guard = grp.as_deref().map(|g| lock(&g.inner));
                if guard.as_ref().is_some_and(|g| g.mark.is_some()) {
                    drop(guard);
                    return kill(task, rt);
                }
                let future = match task.name_at(code, *k) {
                    Some(Name::Alloc(_, _, id)) => rt.future(id),
                    _ => None,
                };
                let Some(future) = future else {
                    return fault(task, rt, "a wait on something that is not a future");
                };
                let mut inner = lock(&future.inner);
                match inner.state.clone() {
                    // R-WAIT-READY
                    FutState::Some(v) => {
                        drop(inner);
                        task.set_slot(*slot, v);
                        task.node = *next;
                    }
                    // R-WAIT-ERR
                    FutState::Err(e) => {
                        drop(inner);
                        drop(guard);
                        return raise(task, rt, ErrorValue::Poisoned(Box::new(e)));
                    }
                    // R-WAIT-SUSP: the check and the entry into the wait queue are one
                    // critical section with the resolution of the future (F5).
                    FutState::None => {
                        task.status = Status::WaitF(future.id);
                        inner.waiters.push(task);
                        rt.suspended();
                        return Ran::Suspended;
                    }
                }
            }
            // R-BIND; the resolution wakes every waiter.
            CProc::Bind(w, t, next) => {
                let grp = task.group.clone();
                let guard = grp.as_deref().map(|g| lock(&g.inner));
                if guard.as_ref().is_some_and(|g| g.mark.is_some()) {
                    drop(guard);
                    return kill(task, rt);
                }
                let Some(f) = task.cap_at(code, *w) else {
                    return fault(task, rt, "a bind through something that is not a write capability");
                };
                let Some(v) = task.store.resolve(code, &Tm::Code(*t, base)) else {
                    return fault(task, rt, "no rule for a non-ground bind");
                };
                if !rt.resolve(f, FutState::Some(v)) {
                    return fault(task, rt, "no rule for binding a future twice");
                }
                task.owned.retain(|g| *g != f);
                task.node = *next;
            }
            // R-PROC
            CProc::Call(q, es, next) => {
                let callee = code.proc(*q);
                let tail = matches!(code.node(*next), CProc::Nil);
                let detached: Option<Vec<Cell>> = if tail && task.frames.is_empty() {
                    es.iter().map(|e| task.arg_cell(code, e, true)).collect()
                } else {
                    None
                };
                match detached {
                    // The whole remaining process is this call, and its arguments refer to
                    // no frame: the store starts afresh. A loop by tail recursion at the
                    // bottom of a task therefore runs in constant space.
                    Some(mut cells) => {
                        cells.resize(callee.slots as usize, Cell::Unbound);
                        task.store.cells = cells;
                        task.base = 0;
                    }
                    None => {
                        let cells: Option<Vec<Cell>> =
                            es.iter().map(|e| task.arg_cell(code, e, false)).collect();
                        let Some(cells) = cells else {
                            return fault(task, rt, "a call with an actual that is not a write capability");
                        };
                        let frame = task.store.alloc(callee.slots);
                        for (i, cell) in cells.into_iter().enumerate() {
                            task.store.cells[frame as usize + i] = cell;
                        }
                        // The continuation of a call in tail position is `0`: no frame.
                        if !tail {
                            task.frames.push(Frame { ret: *next, base });
                        }
                        task.base = frame;
                    }
                }
                task.node = callee.body;
            }
            // R-SPAWN
            CProc::Spawn(q, es, next) => {
                let grp = task.group.clone();
                let mut guard = grp.as_deref().map(|g| lock(&g.inner));
                if guard.as_ref().is_some_and(|g| g.mark.is_some()) {
                    drop(guard);
                    return kill(task, rt);
                }
                let callee = code.proc(*q);
                let cells: Option<Vec<Cell>> = es.iter().map(|e| task.arg_cell(code, e, true)).collect();
                let Some(mut cells) = cells else {
                    return fault(task, rt, "a spawn with an argument that is not ground");
                };
                // The write capabilities move to the new task.
                let moved: Vec<u32> = cells
                    .iter()
                    .filter_map(|cell| match cell {
                        Cell::Cap(f) => Some(*f),
                        _ => None,
                    })
                    .collect();
                task.owned.retain(|f| !moved.contains(f));
                cells.resize(callee.slots as usize, Cell::Unbound);
                let mut child = Box::new(Task::new(rt.next_task_id(), callee.body));
                child.store.cells = cells;
                child.owned = moved;
                // The new task is a member of the spawner's group.
                child.group = task.group.clone();
                if let Some(inner) = guard.as_mut() {
                    inner.members += 1;
                }
                if !rt.born() {
                    rt.stop(Stop::Resource(format!(
                        "the limit of {} live tasks is reached",
                        rt.config.max_tasks
                    )));
                    return Ran::Stopped;
                }
                rt.dispatch(child);
                task.node = *next;
            }
            // R-GROUP (v0.13): R-SPAWN into a new group below the task's, which holds `w`.
            CProc::Group(w, q, es, next) => {
                let grp = task.group.clone();
                let mut guard = grp.as_deref().map(|g| lock(&g.inner));
                if guard.as_ref().is_some_and(|g| g.mark.is_some()) {
                    drop(guard);
                    return kill(task, rt);
                }
                let Some(f) = task.cap_at(code, *w) else {
                    return fault(task, rt, "a group through something that is not a write capability");
                };
                let callee = code.proc(*q);
                let cells: Option<Vec<Cell>> = es.iter().map(|e| task.arg_cell(code, e, true)).collect();
                let Some(mut cells) = cells else {
                    return fault(task, rt, "a group with an argument that is not ground");
                };
                let moved: Vec<u32> = cells
                    .iter()
                    .filter_map(|cell| match cell {
                        Cell::Cap(f) => Some(*f),
                        _ => None,
                    })
                    .collect();
                // `w` moves to the group, the promise actuals to the new task.
                task.owned.retain(|g| !moved.contains(g) && *g != f);
                cells.resize(callee.slots as usize, Cell::Unbound);
                let parent = match (&grp, guard.as_mut()) {
                    (Some(g), Some(inner)) => Some((g, &mut **inner)),
                    _ => None,
                };
                let group = Group::new(parent, f);
                drop(guard);
                let mut child = Box::new(Task::new(rt.next_task_id(), callee.body));
                child.store.cells = cells;
                child.owned = moved;
                child.group = Some(group);
                if !rt.born() {
                    rt.stop(Stop::Resource(format!(
                        "the limit of {} live tasks is reached",
                        rt.config.max_tasks
                    )));
                    return Ran::Stopped;
                }
                rt.dispatch(child);
                task.node = *next;
            }
            // R-ON-RECV, R-ON-EMPTY, R-ON-IN (v0.13). The channel is used through its name, as
            // the runtime takes no ends yet (they are refused at load), so it is never closed
            // while the task waits on it, and R-ON-END and R-ON-ERR do not arise.
            CProc::On { chan, slot, then, .. } => {
                let grp = task.group.clone();
                let guard = grp.as_deref().map(|g| lock(&g.inner));
                if guard.as_ref().is_some_and(|g| g.mark.is_some()) {
                    drop(guard);
                    return kill(task, rt);
                }
                let Some(name) = task.name_at(code, *chan) else {
                    return fault(task, rt, "an `on` on something that is not a channel");
                };
                match name {
                    Name::Ext(c) => match task.input.take() {
                        Some(v) => {
                            task.set_slot(*slot, v);
                            task.node = *then;
                        }
                        None => {
                            let Some(&ix) = code.ext_index.get(&c) else {
                                return fault(task, rt, "an `on` on an undeclared environment channel");
                            };
                            let mut ext = lock(&rt.ext[ix as usize]);
                            task.status = Status::Parked(ix);
                            ext.parked.push_back(task);
                            rt.parked();
                            return Ran::Parked;
                        }
                    },
                    Name::Alloc(_, _, id) => {
                        let Some(chan) = rt.channel(id) else {
                            return fault(task, rt, "an `on` on a name without a mailbox");
                        };
                        let mut inner = lock(&chan.inner);
                        match inner.queue.pop_front() {
                            Some(v) => {
                                let woken = wake_one(&mut inner.senders, rt);
                                drop(inner);
                                if let Some(woken) = woken {
                                    rt.dispatch(woken);
                                }
                                task.set_slot(*slot, v);
                                task.node = *then;
                            }
                            None => {
                                task.status = Status::WaitC(id);
                                inner.receivers.push_back(task);
                                rt.suspended();
                                return Ran::Suspended;
                            }
                        }
                    }
                    Name::Bound(..) => return fault(task, rt, "an `on` on a name that is not allocated"),
                }
            }
            CProc::Refused(what) => {
                return fault(task, rt, &format!("{what} (specification v0.13) is not run by PIM yet"));
            }
            // R-PAR
            CProc::Par { .. } => {
                // A step that creates a task: under the lock of the group (v0.13); both tasks
                // are members of it (`split` copies it).
                let grp = task.group.clone();
                let mut guard = grp.as_deref().map(|g| lock(&g.inner));
                if guard.as_ref().is_some_and(|g| g.mark.is_some()) {
                    drop(guard);
                    return kill(task, rt);
                }
                match split(task, rt) {
                    Ok((left, right)) => {
                        if let Some(inner) = guard.as_mut() {
                            inner.members += 1;
                        }
                        drop(guard);
                        if !rt.born() {
                            rt.stop(Stop::Resource(format!(
                                "the limit of {} live tasks is reached",
                                rt.config.max_tasks
                            )));
                            return Ran::Stopped;
                        }
                        rt.dispatch(right);
                        task = left;
                    }
                    Err(same) => task = same,
                }
            }
            // R-QUERY, R-SEARCH, then R-ONCE-YES or R-ONCE-NO
            CProc::Once(query, next) => match task.first(rt, *query, budget, mode) {
                None => {}
                Some(Ok(true)) => task.node = *next,
                Some(Ok(false)) => return raise(task, rt, ErrorValue::Fail),
                Some(Err(why)) => return fault(task, rt, &why),
            },
            // R-QUERY, R-SEARCH, then R-IF-YES or R-IF-NO
            CProc::If(query, then, otherwise) => match task.first(rt, *query, budget, mode) {
                None => {}
                Some(Ok(true)) => task.node = *then,
                Some(Ok(false)) => task.node = *otherwise,
                Some(Err(why)) => return fault(task, rt, &why),
            },
            CProc::All { kind, dest, template, query, next } => {
                if matches!(mode, Mode::Release(_)) && task.search.is_none() {
                    return Ran::AtQuery(task);
                }
                // The name of a batched query in the test log, under the workers.
                let mut logged = None;
                let answers = match kind {
                    // With a batcher, `@gpu all` takes two turns. In the first the request
                    // is staged and the task goes to the batcher, which is not a step of
                    // the task. In the second the answer is there, and the task takes the
                    // transition R-GPU-ALL or R-GPU-FAIL: only now does the result have
                    // an effect (§5.1, *Staging and commitment*).
                    AllKind::Gpu if rt.bulk.is_some() => match task.delivered.take() {
                        None if matches!(mode, Mode::Commit(_)) => {
                            return fault(task, rt, "a commit began without the answer of its batch");
                        }
                        None => {
                            let request = match task.request(code) {
                                Ok(Some(request)) => request,
                                Ok(None) => return fault(task, rt, "no bulk query at the head"),
                                Err(why) => return fault(task, rt, &why),
                            };
                            return match rt.stage(task, request) {
                                Ok(()) => Ran::Staged,
                                Err(task) => fault(task, rt, "there is no batcher"),
                            };
                        }
                        Some(answer) => {
                            if matches!(mode, Mode::Quantum(_)) {
                                logged = rt.commit_tag(&task);
                                rt.note_commit(&logged, false);
                            }
                            match task.collect(code, &answer) {
                                Ok(answers) => answers,
                                Err(why) => return fault(task, rt, &why),
                            }
                        }
                    },
                    // The task's own part is exhausted, and workers still search parts of
                    // the tree that it handed over (or-parallel `all`, `orpar`).
                    AllKind::Dfs if task.search.is_none() && task.record.is_some() => {
                        let record = task.record.clone().expect("a record");
                        match orpar::finish(rt, &record, budget) {
                            None => continue,
                            Some(Err(why)) => return fault(task, rt, &why),
                            Some(Ok(found)) => {
                                task.record = None;
                                let mut answers = std::mem::take(&mut task.answers);
                                answers.extend(found);
                                answers
                            }
                        }
                    }
                    // R-QUERY, R-SEARCH and R-ALL-ANS until the search is exhausted
                    AllKind::Dfs => match task.seek(code, *query, budget) {
                        Found::Paused => {
                            // Workers that wait take over parts of the tree, on a turn of
                            // the machine's own scheduler.
                            if matches!(mode, Mode::Quantum(_))
                                && let Some(search) = task.search.as_mut()
                            {
                                orpar::offer_parts(
                                    rt,
                                    search,
                                    &task.store,
                                    &mut task.record,
                                    Kind::All(*template),
                                    base,
                                );
                            }
                            continue;
                        }
                        Found::Answer => {
                            match task.store.resolve(code, &Tm::Code(*template, base)) {
                                Some(v) => task.answers.push(v),
                                None => {
                                    let why = "an answer leaves a variable in the template";
                                    if let Some(record) = &task.record {
                                        orpar::abandon(record, why);
                                    }
                                    return fault(task, rt, why);
                                }
                            }
                            continue;
                        }
                        Found::Exhausted => {
                            task.end_search();
                            if task.record.is_some() {
                                continue;
                            }
                            std::mem::take(&mut task.answers)
                        }
                    },
                    // The placement annotation does not change the result (Theorem 4(a)).
                    AllKind::Tabled | AllKind::Gpu => match task.bulk(code, *query, *template) {
                        Ok(answers) => answers,
                        Err(why) => return fault(task, rt, &why),
                    },
                };
                // R-ALL-DONE, R-TAB-ALL, R-GPU-ALL, or the failing rule of each: the
                // destination against the set value.
                let set = Tm::Val(Arc::new(Term::set(answers)));
                if task.store.unify(code, &Tm::Code(*dest, base), &set) {
                    task.node = *next;
                    task.committed += 1;
                    rt.note_commit(&logged, true);
                    if matches!(mode, Mode::Commit(_)) {
                        return Ran::Yielded(task);
                    }
                } else {
                    let failed = raise(task, rt, ErrorValue::Fail);
                    rt.note_commit(&logged, true);
                    return failed;
                }
            }
        }
    }
}
