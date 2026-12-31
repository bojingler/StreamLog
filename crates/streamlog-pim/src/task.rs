//! A task: a resumable interpreter state over the compiled form of a process.
//!
//! The process of a task in the sense of §3.1 is the code at `node`, read in the frame at
//! `base`, followed by the continuations in `frames`, under the bindings of `store`. A
//! procedure call (R-PROC) starts a new frame for the body and leaves the continuation on
//! `frames`; that is `B ▹ P` without copying `P`.
//!
//! [`run`] executes transitions of one task until the task yields: it suspends, ends,
//! fails, parks at a receive on an environment channel, or has used its quantum (§5, F1).

use crate::code::{CActual, CCap, CProc, CTerm, Code, GoalId, NodeId, QueryCode, TermId};
use crate::engine::{self, Found, Search};
use crate::groups::{self, Group};
use crate::holders::{Occ, names_in};
use crate::lanes;
use crate::ops::{self, Callee};
use crate::orpar::{self, Kind};
use crate::path::Path;
use crate::rt::{Message, Shared, Stop, lock};
use crate::store::{self, Cell, Content, Store, View};
use std::borrow::Cow;
use std::collections::{BTreeSet, HashSet, VecDeque};
use std::ops::Bound;
use std::sync::Arc;
use streamlog_core::{AllKind, ErrorValue, FutState, Label, Name, Pole, Term};
use streamlog_delta::{Answer, Arg, Request, Template};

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
    /// The path by which the task came to exist (R-PAR gives `L` and `R`, the k-th R-SPAWN or
    /// R-GROUP `s<k>`), independent of the schedule: written out, the identity the reference
    /// machine gives the same task (`Path::id`). Reports, and record and replay, name tasks by
    /// it (W4).
    pub path: Path,
    /// The tasks this one has spawned so far, for the path of the next.
    pub spawned: u32,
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
    pub record: Option<orpar::Owned>,
    pub status: Status,
    /// A send or a receive has woken this task, chosen from the queue of a channel, and it has not
    /// tried its own step again yet. If it is removed before it does, the wake goes to the next in
    /// the queue ([`pass_on`]).
    pub chosen: bool,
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

/// The template as what it makes of a row of an answer with these columns. `None` if it has more than so many parts, or a variable that is none of
/// them.
fn made(store: &Store, code: &Code, t: Cell, columns: &[Option<u32>], parts: &mut u32) -> Option<Template> {
    *parts = parts.checked_sub(1)?;
    Some(match store.view(code, t) {
        View::Var(cell) => Template::Column(columns.iter().position(|c| *c == Some(cell))?),
        View::Int(n) => Template::Is(Term::int(n)),
        View::Val(v) => Template::Is(v.clone()),
        View::Cap(_) => return None,
        View::Code(id, base) => match code.term(id) {
            CTerm::Ground(v) => Template::Is(v.clone()),
            CTerm::Ctor(c, args) | CTerm::Closed(c, args) => {
                let mut of = |a: &TermId| made(store, code, Cell::code(*a, base), columns, parts);
                Template::Of(c.clone(), args.iter().map(&mut of).collect::<Option<_>>()?)
            }
            CTerm::Slot(_) => return None,
        },
    })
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

/// How many elements the sets of a `tabled all` need, all together, for the engine to answer it. With fewer, the way there and
/// back takes longer than computing the relation from terms: on an M4 Max a question about a chain of 4 links takes 12 µs
/// from terms and 34 through the batcher, 16 links take 70 and 75, 64 links 1,170 and 120, and 1,024 links 450,000 and less than
/// 2,000. With `--cfg small_pieces` the engine gets all but the empty sets.
const FOR_ENGINE: usize = if cfg!(small_pieces) { 1 } else { 16 };

impl Task {
    pub fn new(id: u64, node: NodeId) -> Task {
        Task {
            id,
            path: Path::root(),
            spawned: 0,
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
            chosen: false,
            input: None,
            delivered: None,
            committed: 0,
            group: None,
        }
    }

    /// Makes it a task that has not begun, as [`Task::new`] does, with nothing of what it was but the
    /// room of its lists. The pattern names every field, so the compiler asks about a new one.
    pub fn clear(&mut self) {
        #[rustfmt::skip]
        let Task {
            id, path, spawned, label, root, node, base, frames, store, owned, search, answers, record,
            status, chosen, input, delivered, committed, group,
        } = self;
        (*id, *node, *base, *spawned, *committed) = (0, 0, 0, 0, 0);
        (*label, *root, *status, *chosen) = (None, false, Status::Run, false);
        (*search, *record, *input, *delivered, *group) = (None, None, None, None, None);
        *path = Path::root();
        *answers = Vec::new();
        frames.clear();
        store.clear();
        owned.clear();
    }

    /// Whether the room it takes is small.
    pub fn is_small(&self) -> bool {
        self.store.is_small() && self.frames.capacity() <= 64 && self.owned.capacity() <= 64
    }

    /// The bulk form at the head, if there is one: its kind, its query and its template.
    fn bulk_head(&self, code: &Code) -> Option<(AllKind, GoalId, TermId)> {
        match code.node(self.node) {
            CProc::All { kind: kind @ (AllKind::Gpu | AllKind::Tabled), template, query, .. } => {
                Some((*kind, *query, *template))
            }
            _ => None,
        }
    }

    /// Whether the batcher answers the `tabled all` at the head, as it answers every `@gpu all`. The two
    /// have the same transitions (Theorem 4(a)), so where the answer comes from is ours to choose: from
    /// the engine if the relation is one over sets that the query passes, and these are not tiny. The
    /// engine computes it on its device, only for the constants of the query where that is enough, and
    /// from the last one if the sets have changed a little; [`crate::relations`] computes the whole, from
    /// terms, on this thread. The batch record of §5.1 names the requests of `@gpu all` alone, so a run
    /// that keeps it stays with the letter.
    fn is_for_engine(&self, code: &Code, query: GoalId) -> bool {
        let QueryCode { callee: Callee::Pred(p), args, .. } = code.goal(query) else { return false };
        let pred = code.pred(*p);
        let inputs = code.relations.as_ref().and_then(|r| r.inputs(&pred.name));
        let size = |i: &usize| match &self.store.resolve(code, Cell::code(args[*i], self.base)) {
            Some(Term::Set(set)) => set.len(),
            _ => 0,
        };
        inputs.is_some_and(|inputs| inputs.iter().map(size).sum::<usize>() >= FOR_ENGINE)
    }

    /// The request for the `@gpu all` query at the head. `Ok(None)` if no such query is at the head.
    /// Reading it changes nothing (§5.1, *Staging and commitment*, rule 1).
    pub fn request(&self, code: &Code) -> Result<Option<Request>, String> {
        match self.bulk_head(code) {
            Some((AllKind::Gpu, ..)) => self.bulk_request(code),
            _ => Ok(None),
        }
    }

    /// The request for the bulk query at the head, `tabled all` or `@gpu all`: the query under the
    /// bindings of the task, and the columns that its template needs.
    fn bulk_request(&self, code: &Code) -> Result<Option<Request>, String> {
        let Some((_, query, template)) = self.bulk_head(code) else { return Ok(None) };
        let QueryCode { callee: Callee::Pred(p), args, .. } = code.goal(query) else {
            return Err("a bulk query on a built-in predicate".into());
        };
        let base = self.base;
        // The variable of each column, if the argument is an unbound variable.
        let mut cells: Vec<Option<u32>> = Vec::with_capacity(args.len());
        let mut pattern = Vec::with_capacity(args.len());
        for a in args {
            let tm = Cell::code(*a, base);
            let (cell, arg) = match self.store.view(code, tm) {
                View::Var(cell) => {
                    let first = cells.iter().position(|c| *c == Some(cell)).unwrap_or(cells.len());
                    (Some(cell), Arg::Var(first))
                }
                _ => match self.store.resolve(code, tm) {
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
        self.store.variables(code, Cell::code(template, base), &mut wanted);
        let project: Vec<usize> = (0..args.len())
            .filter(|k| pattern[*k] == Arg::Var(*k) && cells[*k].is_some_and(|c| wanted.contains(&c)))
            .collect();
        let columns: Vec<Option<u32>> = project.iter().map(|k| cells[*k]).collect();
        let template = made(&self.store, code, Cell::code(template, base), &columns, &mut 32).map(Arc::new);
        Ok(Some(Request { pred: code.pred(*p).name.clone(), args: pattern, project, template }))
    }

    /// `{ tη }` over the answers of the request for the query at the head: the template
    /// under each row of the answer. The bindings of a row do not outlast it.
    fn collect(&mut self, code: &Code, answer: &Answer) -> Result<Term, String> {
        const WRONG: &str = "an answer row does not have the columns of the projection";
        let Some(request) = self.bulk_request(code)? else {
            return Err("an answer arrived for a task that is not at a bulk query".into());
        };
        let Some((_, query, template)) = self.bulk_head(code) else {
            unreachable!("checked by `bulk_request`")
        };
        let args = &code.goal(query).args;
        let base = self.base;
        if let Some(template) = &request.template {
            // As a set it is all that was to be done, and what it shares with others stays shared.
            if let Some(set) = answer.as_set(template) {
                return Ok(Term::Set(set.clone()));
            }
            if (0..answer.len()).any(|i| answer.width(i) != request.project.len()) {
                return Err(WRONG.into());
            }
            let under = |i| template.under(&|w| answer.constant(i, w).into_owned());
            return Ok(Term::set((0..answer.len()).map(under).collect()));
        }
        let store = &mut self.store;
        let limit = store.trail_limit;
        store.trail_limit = store.cells.len() as u32;
        let mark = store.trail.len();
        let mut out = Vec::with_capacity(answer.len());
        let mut wrong = None;
        for i in 0..answer.len() {
            if answer.width(i) != request.project.len() {
                wrong = Some(WRONG);
                break;
            }
            let bound = (0..)
                .zip(&request.project)
                .all(|(w, k)| store.unify_value(code, Cell::code(args[*k], base), &answer.constant(i, w)));
            match store.resolve(code, Cell::code(template, base)) {
                Some(v) if bound => out.push(v),
                Some(_) => wrong = Some("an answer row does not fit the query variables"),
                None => wrong = Some("an answer leaves a variable in the template"),
            }
            store.undo_to(mark);
        }
        store.trail_limit = limit;
        match wrong {
            Some(why) => Err(why.into()),
            None => Ok(Term::set(out)),
        }
    }

    /// Whether the head of the process is a collection form.
    pub fn at_collection(&self, code: &Code) -> bool {
        matches!(code.node(self.node), CProc::All { .. })
    }

    /// One run of the search for the query form at the head; R-QUERY starts it.
    fn seek(&mut self, rt: &Shared, query: GoalId, budget: &mut u32) -> Found {
        let (code, base): (&Code, u32) = (&rt.code, self.base);
        let store = &mut self.store;
        let search =
            self.search.get_or_insert_with(|| Search::start(code, store, query, base, rt.config.collect));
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
        if self.search.is_none() {
            if let Some(record) = self.record.as_deref().cloned() {
                let decided = orpar::decide(rt, &record, budget, &mut self.store);
                if decided.is_some() {
                    self.record = None;
                }
                return decided;
            }
        }
        if self.search.is_none() {
            let (node, base, frames) = (self.node, self.base, &self.frames);
            let unread = |store: &Store, args: &[ops::Arg], spent| {
                let CProc::Once(_, next) = code.node(node) else { return 0 };
                let later = frames.iter().map(|f| (f.ret, f.base)).chain([(*next, base)]);
                store.unread(code, (args, base), spent, later)
            };
            if let Some(holds) = engine::at_once(code, &mut self.store, query, base, unread) {
                return Some(Ok(holds));
            }
        }
        match self.seek(rt, query, budget) {
            Found::Paused => {
                if matches!(mode, Mode::Quantum(_)) {
                    if let Some(search) = self.search.as_mut() {
                        orpar::offer_parts(rt, search, &self.store, &mut self.record, Kind::First, self.base);
                    }
                }
                None
            }
            // The task's own part comes first in depth-first order: its answer is the first.
            Found::Answer => {
                if let Some(search) = self.search.take() {
                    search.commit(code, &mut self.store);
                }
                self.record = None; // which closes it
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

    /// The name that the term denotes, if it denotes one; for an end `c⁺` or `c⁻` (v0.13), the
    /// name of its channel.
    fn name_at(&self, code: &Code, t: TermId) -> Option<Name> {
        match self.store.whole(code, Cell::code(t, self.base))? {
            Term::Name(n) | Term::End(n, _) => Some(n.clone()),
            _ => None,
        }
    }

    /// The future of a write-capability position.
    fn cap_at(&self, code: &Code, w: CCap) -> Option<u32> {
        match w {
            CCap::OfFuture(slot) => match self.store.view(code, Cell::to(self.base + slot)) {
                View::Val(Term::Name(Name::Alloc(_, _, id))) => Some(*id),
                _ => None,
            },
            CCap::Slot(slot) => match self.store.view(code, Cell::to(self.base + slot)) {
                View::Cap(f) => Some(f),
                _ => None,
            },
        }
    }

    /// The cell that stands for an actual in the frame of the callee, in the store of this task. With
    /// `detached` the cell refers to no frame of the caller; `None` if there is no such cell.
    fn arg_cell(&mut self, code: &Code, e: &CActual, detached: bool) -> Option<Cell> {
        match e {
            CActual::Cap(w) => self.cap_at(code, *w).map(Cell::cap),
            CActual::Term(t) => {
                let tm = Cell::code(*t, self.base);
                if detached { self.store.detach(code, tm) } else { Some(self.store.param(code, tm)) }
            }
        }
    }

    /// The pole of the end that the term denotes, if it denotes an end `c⁺` or `c⁻` (v0.13).
    fn end_at(&self, code: &Code, t: TermId) -> Option<Pole> {
        match self.store.whole(code, Cell::code(t, self.base))? {
            Term::End(_, p) => Some(*p),
            _ => None,
        }
    }

    /// The names the process of the task holds (v0.13, `crate::holders`): those in the live
    /// slots of its frames, the current one and those of its calls in progress, ends with
    /// their pole; a write capability counts as its future (§1.7). A slot that no later
    /// node reads holds nothing, so a task that has made its last send on `c⁺` holds it no
    /// longer (§5, *Closing and abandonment*).
    pub fn holdings(&self, code: &Code) -> BTreeSet<Occ> {
        let mut out = BTreeSet::new();
        let mut seen = HashSet::new();
        let mut todo: Vec<Cell> = Vec::new();
        let frames =
            std::iter::once((self.node, self.base)).chain(self.frames.iter().map(|f| (f.ret, f.base)));
        for (node, base) in frames {
            if let Some(live) = code.live.get(node as usize) {
                todo.extend(live.iter().map(|s| Cell::to(base + s)));
            }
        }
        while let Some(t) = todo.pop() {
            match t.see() {
                Content::Ref(c) => {
                    if seen.insert(c) {
                        todo.extend(self.store.cells.get(c as usize));
                    }
                }
                Content::Code(id, b) | Content::Ground(id, b) => match code.term(id) {
                    CTerm::Slot(s) => todo.push(Cell::to(b.wrapping_add(*s))),
                    CTerm::Ctor(_, args) => todo.extend(args.iter().map(|a| Cell::code(*a, b))),
                    // Closed terms hold no allocated name.
                    CTerm::Ground(_) | CTerm::Closed(..) => {}
                },
                Content::Val(place) => names_in(&self.store.vals[place as usize], &mut out),
                Content::Cap(f) => {
                    out.insert((f, None));
                }
                Content::Unbound | Content::Int(_) => {}
            }
        }
        out
    }

    /// Books what the task holds now, for a run that keeps books (`crate::holders`); a loss
    /// may close or abandon channels, whose waiters are then woken.
    pub fn book(&self, rt: &Shared) {
        if let Some(holders) = &rt.holders {
            let now = self.holdings(&rt.code);
            let lost = lock(&holders.books).set_task(self.id, &self.path, now);
            if lost {
                rt.settle_channels();
            }
        }
    }

    /// R-RECV's `[x ↦ v, ȳ ↦ φ̄!]`: the value into the slot of `x`, and the capabilities of the
    /// message into the slots of the promise variables `ȳ`, which the task now owns (v0.13).
    fn received(&mut self, slot: u32, ys: &[u32], msg: Message) -> Result<(), &'static str> {
        if ys.len() != msg.caps.len() {
            return Err("a message whose capabilities do not match the binders of the receive");
        }
        self.set_slot(slot, msg.value);
        for (y, f) in ys.iter().zip(&msg.caps) {
            self.store.cells[(self.base + y) as usize] = Cell::cap(*f);
        }
        self.owned.extend(msg.caps);
        Ok(())
    }

    fn set_slot(&mut self, slot: u32, v: Term) {
        let cell = (self.base + slot) as usize;
        self.store.cells[cell] = self.store.value(v);
    }

    /// `A = { tη | ā ∈ ext(p), η = mgu(ū, ā) exists }` of R-TAB-ALL and R-GPU-ALL.
    fn bulk(&mut self, code: &Code, query: GoalId, template: TermId) -> Result<Vec<Term>, String> {
        let QueryCode { callee: Callee::Pred(p), args, .. } = code.goal(query) else {
            return Err("a bulk query on a built-in predicate".into());
        };
        let pred = code.pred(*p);
        let base = self.base;
        // The arguments that are values select the rows; the rows give values to the others.
        let of_value = |store: &Store, i: usize| store.resolve(code, Cell::code(args[i], base));
        if let Some(ext) = &pred.ext {
            let known: Vec<(usize, Term)> =
                (0..args.len()).filter_map(|i| Some((i, of_value(&self.store, i)?))).collect();
            let open: Vec<(usize, TermId)> = args
                .iter()
                .copied()
                .enumerate()
                .filter(|(i, _)| known.binary_search_by_key(i, |(k, _)| *k).is_err())
                .collect();
            let rows = ext.matching(known)?;
            return self.answers_from(code, &open, rows, |i, w| ext.constant(*i, w), template);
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
            match of_value(&self.store, i) {
                Some(v) => vs.push(v),
                None => return Err(format!("a relation argument of `{}` is not a value", pred.name)),
            }
        }
        let rows = relations.ext_at(&pred.name, &vs)?;
        let columns: Vec<usize> = (0..args.len()).filter(|i| !inputs.contains(i)).collect();
        // The rows ascend, so those that begin with the values of the first columns are together.
        let first: Vec<Term> = columns.iter().map_while(|i| of_value(&self.store, *i)).collect();
        let open: Vec<(usize, TermId)> =
            columns.iter().map(|i| args[*i]).enumerate().skip(first.len()).collect();
        let begins = rows.range::<[Term], _>((Bound::Included(first.as_slice()), Bound::Unbounded));
        let these = begins.take_while(|row| row.starts_with(&first));
        self.answers_from(code, &open, these, |row, w| Cow::Borrowed(&row[w]), template)
    }

    /// `{ tη | ā ∈ rows, η = mgu(ū, ā) exists }`, where `open` are the arguments `ū` that the rows
    /// give values to, each with its column; `constant` reads it in a row. The bindings of a row do
    /// not outlast it.
    fn answers_from<'r, R>(
        &mut self,
        code: &Code,
        open: &[(usize, TermId)],
        rows: impl Iterator<Item = R>,
        constant: impl Fn(&R, usize) -> Cow<'r, Term>,
        template: TermId,
    ) -> Result<Vec<Term>, String> {
        let base = self.base;
        let store = &mut self.store;
        let limit = store.trail_limit;
        store.trail_limit = store.cells.len() as u32;
        let mark = store.trail.len();
        let mut answers = Vec::new();
        let mut unbound = false;
        for row in rows {
            if open.iter().all(|(w, a)| store.unify_value(code, Cell::code(*a, base), &constant(&row, *w))) {
                match store.resolve(code, Cell::code(template, base)) {
                    Some(v) => answers.push(v),
                    None => unbound = true,
                }
            }
            store.undo_to(mark);
        }
        store.trail_limit = limit;
        if unbound { Err("an answer leaves a variable in the template".into()) } else { Ok(answers) }
    }
}

/// R-WAKE for the task at the head of a wait queue, if there is one (F4, F6). Called
/// under the lock of the resource; the caller dispatches the task after releasing it.
fn wake_one(queue: &mut VecDeque<Box<Task>>, rt: &Shared) -> Option<Box<Task>> {
    let mut task = queue.pop_front()?;
    task.status = Status::Run;
    task.chosen = true;
    rt.woken(1);
    Some(task)
}

/// One message or one free slot wakes one task, and that task then takes its step or finds that
/// another was faster. A doomed one is removed instead (R-KILL), and what it was woken for is still
/// there: R-WAKE stays enabled for the next in the queue (§3.3), which would sleep for ever if the
/// wake went with the task that was removed (F4). Called with no lock held.
fn pass_on(task: &Task, rt: &Shared) {
    if !task.chosen {
        return;
    }
    let (chan, sends) = match rt.code.node(task.node) {
        CProc::Send(chan, ..) => (*chan, true),
        CProc::Recv(chan, ..) | CProc::On { chan, .. } => (*chan, false),
        _ => return,
    };
    let Some(Name::Alloc(_, _, id)) = task.name_at(&rt.code, chan) else { return };
    let Some(chan) = rt.channel(id) else { return };
    let woken = {
        let mut inner = lock(&chan.inner);
        match sends {
            true if inner.queue.len() < chan.capacity => wake_one(&mut inner.senders, rt),
            false if !inner.queue.is_empty() => wake_one(&mut inner.receivers, rt),
            _ => None,
        }
    };
    if let Some(woken) = woken {
        rt.dispatch(woken);
    }
}

/// R-ERROR: the label `err(e)`, the removal of the task, and the poisoning of every future
/// whose write capability it still holds; their waiters are woken. The rule is one step, so the
/// label is shown and the task's names are given up at once ([`unbook`]), before anyone whom the
/// step wakes can act on it.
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
            let marked = groups::mark(&group, &mut inner, &e);
            // Under the lock of the group: the members that are doomed now are removed only
            // when the failure has been shown ([`kill`]).
            unbook(&task, rt, Some(&e), Some(Label::Caught(e.clone())));
            marked
        };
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
    unbook(&task, rt, Some(&e), Some(Label::Err(e.clone())));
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
    // The mark is seen without a lock, perhaps before the failure that set it has been shown;
    // the failing task holds the lock of its group, this one or one above it, until then. What
    // the removal causes must not come first.
    let mut above = task.group.clone();
    while let Some(group) = above {
        drop(lock(&group.inner));
        above = group.parent.clone();
    }
    pass_on(&task, rt);
    unbook(&task, rt, Some(&ErrorValue::Aborted), None);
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

/// The books after a receive (v0.13): the task holds what it holds now, the mailbox what is
/// left in it, in the critical section of the receive (never early, and exact for the
/// sends that the free slot lets through). Called under the lock of the channel. Returns
/// whether a name may have become unreachable, so that the caller settles once it has
/// released the channel.
fn book_transfer(task: &Task, rt: &Shared, chan: u32, queue: &VecDeque<Message>) -> bool {
    let Some(holders) = &rt.holders else { return false };
    let now = task.holdings(&rt.code);
    let mut books = lock(&holders.books);
    let task_lost = books.set_task(task.id, &task.path, now);
    let queue_lost = books.set_queue(chan, Shared::queue_names(queue));
    task_lost || queue_lost
}

/// Whether the channel is closed, by the books (v0.13); never for a run that keeps none.
/// Called under the lock of the channel, by a receive or `on` on an end that finds the
/// queue empty (decision (b) of C39, in the books log of a recorded run).
fn closed(rt: &Shared, who: &Path, chan: u32) -> bool {
    rt.holders.as_ref().is_some_and(|holders| lock(&holders.books).decide_receive(who, chan))
}

/// A task leaves the books (v0.13, `crate::holders`): it ended, failed or was removed. With
/// an error, R-ERROR and R-KILL first mark every channel the task could send on, by `c` or
/// `c⁺`, that has no mark yet; and R-ERROR shows its `label`. All of it is one step for the
/// others: the locks of those channels are held, in the order of their numbers, until the label
/// is shown and the names are given up. So a mark is that of the first failure shown, and
/// nobody finds a name held after the failure of its holder.
fn unbook(task: &Task, rt: &Shared, error: Option<&ErrorValue>, label: Option<Label>) {
    let Some(holders) = &rt.holders else {
        if let Some(label) = label {
            rt.emit(&task.path, label);
        }
        return;
    };
    let sends: BTreeSet<u32> = match error {
        Some(_) => {
            let held = task.holdings(&rt.code);
            held.into_iter().filter(|(_, pole)| *pole != Some(Pole::Recv)).map(|(c, _)| c).collect()
        }
        None => BTreeSet::new(),
    };
    let channels: Vec<_> = sends.into_iter().filter_map(|c| rt.channel(c)).collect();
    let mut marking: Vec<_> = channels.iter().map(|chan| lock(&chan.inner)).collect();
    for inner in &mut marking {
        if inner.mark.is_none() {
            inner.mark = error.cloned();
        }
    }
    let lost = {
        let mut books = lock(&holders.books);
        if let Some(label) = label {
            rt.emit(&task.path, label);
        }
        books.remove_task(task.id, &task.path)
    };
    drop(marking);
    if lost {
        rt.settle_channels();
    }
}

/// A state for which the specification has no rule: the run is stopped.
fn fault(task: Box<Task>, rt: &Shared, why: &str) -> Ran {
    rt.stop(Stop::Fault(format!("task {}: {why}", task.id)));
    Ran::Stopped
}

/// A new task for the call of `callee` with these actuals of `task`, which refer to no frame of it,
/// and with the write capabilities among them; `None` if there are no such arguments.
fn child(
    task: &Task,
    rt: &Shared,
    code: &Code,
    callee: &crate::code::ProcCode,
    es: &[CActual],
) -> Option<Box<Task>> {
    let mut child = lanes::new_task(rt.next_task_id(), callee.body);
    store::room(&mut child.store.cells, callee.slots);
    for e in es {
        let cell = match e {
            CActual::Cap(w) => {
                let f = task.cap_at(code, *w)?;
                child.owned.push(f);
                Cell::cap(f)
            }
            CActual::Term(t) => task.store.detach_into(code, Cell::code(*t, task.base), &mut child.store)?,
        };
        child.store.cells.push(cell);
    }
    child.store.cells.resize(callee.slots as usize, Cell::UNBOUND);
    Some(child)
}

/// R-PAR: the task becomes the task of the left component and a new task for the right
/// one. Each has its own copy of the variables; the write capabilities go to the side in
/// which they occur. `Err` gives the task back if its head is not a composition.
pub fn split(mut task: Box<Task>, rt: &Shared) -> Result<(Box<Task>, Box<Task>), Box<Task>> {
    let code: &Code = &rt.code;
    let CProc::Par { left, right, left_caps } = code.node(task.node) else {
        return Err(task);
    };
    rt.did(&task);
    let left_owned: Vec<u32> = left_caps.iter().filter_map(|w| task.cap_at(code, *w)).collect();
    let mut other = task.clone();
    other.id = rt.next_task_id();
    // R-PAR: the components are `L` and `R` of the task, each with spawns of its own.
    (task.path, other.path) = task.path.split();
    (task.spawned, other.spawned) = (0, 0);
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
        if rt.is_out_of_memory() {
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
        // What the last step dropped is booked before the next one (`crate::holders`).
        task.book(rt);
        let base = task.base;
        let node = code.node(task.node);
        if mode == Mode::Prefix && !matches!(node, CProc::NewFut { .. }) {
            return Ran::Yielded(task);
        }
        // A task that this worker made runnable waits in its lane: before a step that may
        // take long, another worker is called for it.
        let short = !matches!(node, CProc::Once(..) | CProc::If(..) | CProc::All { .. } | CProc::Group(..));
        if lanes::overdue(short) {
            rt.call();
        }
        match node {
            // R-END, or the return of a call: the continuation runs in the caller's frame.
            CProc::Nil => match task.frames.pop() {
                Some(frame) => (task.node, task.base) = (frame.ret, frame.base),
                None => {
                    rt.did(&task);
                    unbook(&task, rt, None, None);
                    let group = task.group.take();
                    lanes::end_task(task);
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
                if task.store.unify(code, Cell::code(*a, base), Cell::code(*b, base)) {
                    task.node = *next;
                } else {
                    return raise(task, rt, ErrorValue::Fail);
                }
            }
            // R-NEWC
            CProc::NewChan { slot, capacity, base: name, next } => {
                let id = rt.new_channel(name, *capacity);
                if rt.config.recording {
                    lock(&rt.allocations).push((task.path.id(), id, false));
                }
                let c = Name::Alloc(name.clone(), code.root.clone(), id);
                // `c⁺` and `c⁻` (v0.13) are the next two slots.
                task.set_slot(*slot + 1, Term::End(c.clone(), streamlog_core::Pole::Send));
                task.set_slot(*slot + 2, Term::End(c.clone(), streamlog_core::Pole::Recv));
                task.set_slot(*slot, Term::Name(c));
                task.node = *next;
            }
            // R-NEWF
            CProc::NewFut { slot, base: name, next } => {
                let id = rt.new_future(name);
                // A drop may name a future (C39): runs that keep books list them too.
                if rt.config.recording && rt.holders.is_some() {
                    lock(&rt.allocations).push((task.path.id(), id, true));
                }
                task.set_slot(*slot, Term::Name(Name::Alloc(name.clone(), code.root.clone(), id)));
                task.owned.push(id);
                if task.root {
                    rt.note_prefix(name, id);
                }
                task.node = *next;
            }
            CProc::Send(k, t, ws, next) => {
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
                let Some(v) = task.store.resolve(code, Cell::code(*t, base)) else {
                    return fault(task, rt, "no rule for a non-ground send");
                };
                // The capabilities the message carries (v0.13).
                let caps: Option<Vec<u32>> = ws.iter().map(|w| task.cap_at(code, *w)).collect();
                let Some(caps) = caps else {
                    return fault(task, rt, "a send of something that is not a write capability");
                };
                match name {
                    // R-OUT
                    Name::Ext(_) if !caps.is_empty() => {
                        return fault(task, rt, "a send of capabilities on an environment channel");
                    }
                    Name::Ext(c) => {
                        if rt.config.counters {
                            crate::counters::count(|n| *n.outputs.entry(c.clone()).or_default() += 1);
                        }
                        rt.emit(&task.path, Label::Out(c, v));
                        task.node = *next;
                    }
                    Name::Alloc(sent_on, _, id) => {
                        let Some(chan) = rt.channel(id) else {
                            return fault(task, rt, "a send on a name without a mailbox");
                        };
                        let end = task.end_at(code, *k);
                        let mut inner = lock(&chan.inner);
                        task.chosen = false;
                        // A message or a blocked sender may come (`Shared::note_busy`).
                        rt.note_busy(id);
                        // R-SEND-GONE (v0.13): a send on a send end of a channel that no task can
                        // receive from, decided from the books at this moment. A send on `c`
                        // itself is never on an abandoned channel: the sender holds `c`.
                        if end.is_some() {
                            if let Some(holders) = &rt.holders {
                                if lock(&holders.books).decide_send(&task.path, id) {
                                    drop(inner);
                                    drop(guard);
                                    return raise(task, rt, ErrorValue::Closed);
                                }
                            }
                        }
                        if inner.queue.len() < chan.capacity {
                            // R-SEND; the message enables the wake of one receiver. The
                            // capabilities leave the task and are held by the mailbox.
                            task.owned.retain(|f| !caps.contains(f));
                            inner.queue.push_back(Message { value: v, caps });
                            if rt.config.recording {
                                inner.log.push((task.path.id(), true));
                            }
                            if rt.config.counters {
                                crate::counters::count(|n| {
                                    *n.messages.entry(sent_on.clone()).or_default() += 1
                                });
                            }
                            task.node = *next;
                            // The message's names move from the task to the mailbox, and what the
                            // send dropped (its last use of `c` or `c⁺`) is booked, in one critical
                            // section, before another task can take the message (C39, P1).
                            let lost = match &rt.holders {
                                Some(holders) => {
                                    let now = task.holdings(&rt.code);
                                    let mut books = lock(&holders.books);
                                    let _ = books.set_queue(id, Shared::queue_names(&inner.queue));
                                    books.set_task(task.id, &task.path, now)
                                }
                                None => false,
                            };
                            let woken = wake_one(&mut inner.receivers, rt);
                            drop(inner);
                            if let Some(woken) = woken {
                                rt.dispatch(woken);
                            }
                            if lost {
                                rt.settle_channels();
                            }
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
            CProc::Recv(k, slot, ys, next) => {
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
                        let end = task.end_at(code, *k);
                        let mut inner = lock(&chan.inner);
                        task.chosen = false;
                        let popped = inner.queue.pop_front();
                        if popped.is_some() && rt.config.recording {
                            inner.log.push((task.path.id(), false));
                        }
                        if popped.is_none() {
                            // The receiver may wait (`Shared::note_busy`), noted before the
                            // check for the end of the stream.
                            rt.note_busy(id);
                        }
                        match popped {
                            // R-RECV; the free slot enables the wake of one blocked sender.
                            Some(msg) => {
                                if let Err(why) = task.received(*slot, ys, msg) {
                                    drop(inner);
                                    return fault(task, rt, why);
                                }
                                task.node = *next;
                                // The names of the message move from the mailbox to the task in
                                // one critical section (`crate::holders`: never early).
                                let lost = book_transfer(&task, rt, id, &inner.queue);
                                let woken = wake_one(&mut inner.senders, rt);
                                drop(inner);
                                if let Some(woken) = woken {
                                    rt.dispatch(woken);
                                }
                                if lost {
                                    rt.settle_channels();
                                }
                            }
                            // R-RECV-END (v0.13): the end of the stream, `closed` or the mark.
                            None if end.is_some() && closed(rt, &task.path, id) => {
                                let e = match &inner.mark {
                                    None => ErrorValue::Closed,
                                    Some(e) => ErrorValue::Poisoned(Box::new(e.clone())),
                                };
                                drop(inner);
                                drop(guard);
                                return raise(task, rt, e);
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
                        rt.note_busy(future.id);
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
                let Some(v) = task.store.resolve(code, Cell::code(*t, base)) else {
                    return fault(task, rt, "no rule for a non-ground bind");
                };
                if !rt.resolve(f, FutState::Some(v)) {
                    return fault(task, rt, "no rule for binding a future twice");
                }
                task.owned.retain(|g| *g != f);
                rt.did(&task);
                task.node = *next;
            }
            // R-PROC
            CProc::Call(q, es, next) => {
                let callee = code.proc(*q);
                if rt.config.counters {
                    crate::counters::count(|n| *n.calls.entry(callee.name.clone()).or_default() += 1);
                }
                let tail = matches!(code.node(*next), CProc::Nil);
                // The whole remaining process is this call. If its arguments refer to no frame, the
                // store starts afresh: a loop by tail recursion at the bottom of a task therefore
                // runs in constant space, and the room of one round serves the next but one.
                let afresh = tail
                    && task.frames.is_empty()
                    && lanes::with_cells(|cells, vals| {
                        store::room(cells, callee.slots);
                        for e in es {
                            match task.arg_cell(code, e, true) {
                                Some(cell) => cells.push(cell),
                                None => return false,
                            }
                        }
                        task.store.carry(cells, vals);
                        cells.resize(callee.slots as usize, Cell::UNBOUND);
                        std::mem::swap(cells, &mut task.store.cells);
                        std::mem::swap(vals, &mut task.store.vals);
                        true
                    });
                if afresh {
                    task.base = 0;
                } else {
                    let frame = task.store.alloc(callee.slots);
                    for (i, e) in es.iter().enumerate() {
                        let Some(cell) = task.arg_cell(code, e, false) else {
                            return fault(task, rt, "a call with an actual that is not a write capability");
                        };
                        task.store.cells[frame as usize + i] = cell;
                    }
                    // The continuation of a call in tail position is `0`: no frame.
                    if !tail {
                        task.frames.push(Frame { ret: *next, base });
                    }
                    task.base = frame;
                }
                task.node = callee.body;
            }
            // R-SPAWN
            CProc::Spawn(q, es, next) => {
                if rt.config.counters {
                    crate::counters::count(|n| *n.spawns.entry(code.proc(*q).name.clone()).or_default() += 1);
                }
                let grp = task.group.clone();
                let mut guard = grp.as_deref().map(|g| lock(&g.inner));
                if guard.as_ref().is_some_and(|g| g.mark.is_some()) {
                    drop(guard);
                    return kill(task, rt);
                }
                let callee = code.proc(*q);
                let Some(mut child) = child(&task, rt, code, callee, es) else {
                    return fault(task, rt, "a spawn with an argument that is not ground");
                };
                // The write capabilities move to the new task.
                task.owned.retain(|f| !child.owned.contains(f));
                child.path = task.path.spawned(task.spawned);
                task.spawned += 1;
                // The new task is a member of the spawner's group.
                child.group = task.group.clone();
                if let Some(inner) = guard.as_mut() {
                    inner.members += 1;
                }
                rt.did(&task);
                if !rt.born() {
                    rt.stop(Stop::Resource(format!(
                        "the limit of {} live tasks is reached",
                        rt.config.max_tasks
                    )));
                    return Ran::Stopped;
                }
                // The new task is in the books before it runs, and what the step took from this
                // one is out of them (`crate::holders`): the step hands names over, and however
                // long this task is delayed, it no longer holds them.
                child.book(rt);
                task.node = *next;
                task.book(rt);
                rt.dispatch(child);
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
                let Some(mut child) = child(&task, rt, code, callee, es) else {
                    return fault(task, rt, "a group with an argument that is not ground");
                };
                // `w` moves to the group, the promise actuals to the new task.
                task.owned.retain(|g| !child.owned.contains(g) && *g != f);
                let parent = match (&grp, guard.as_mut()) {
                    (Some(g), Some(inner)) => Some((g, &mut **inner)),
                    _ => None,
                };
                let group = Group::new(parent, f);
                rt.did(&task);
                drop(guard);
                child.path = task.path.spawned(task.spawned);
                task.spawned += 1;
                child.group = Some(group);
                if !rt.born() {
                    rt.stop(Stop::Resource(format!(
                        "the limit of {} live tasks is reached",
                        rt.config.max_tasks
                    )));
                    return Ran::Stopped;
                }
                // The new task is in the books before it runs, and what the step took from this
                // one is out of them (`crate::holders`): the step hands names over, and however
                // long this task is delayed, it no longer holds them.
                child.book(rt);
                task.node = *next;
                task.book(rt);
                rt.dispatch(child);
            }
            // R-ON-RECV, R-ON-EMPTY, R-ON-IN (v0.13); and with an end, whose channel can be
            // closed, R-ON-END and R-ON-ERR.
            CProc::On { chan: chan_t, slot, caps, then, otherwise } => {
                let grp = task.group.clone();
                let guard = grp.as_deref().map(|g| lock(&g.inner));
                if guard.as_ref().is_some_and(|g| g.mark.is_some()) {
                    drop(guard);
                    return kill(task, rt);
                }
                let Some(name) = task.name_at(code, *chan_t) else {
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
                        let end = task.end_at(code, *chan_t);
                        let mut inner = lock(&chan.inner);
                        task.chosen = false;
                        let popped = inner.queue.pop_front();
                        if popped.is_some() && rt.config.recording {
                            inner.log.push((task.path.id(), false));
                        }
                        if popped.is_none() {
                            // The receiver may wait (`Shared::note_busy`), noted before the
                            // check for the end of the stream.
                            rt.note_busy(id);
                        }
                        match popped {
                            // R-ON-RECV
                            Some(msg) => {
                                if let Err(why) = task.received(*slot, caps, msg) {
                                    drop(inner);
                                    return fault(task, rt, why);
                                }
                                task.node = *then;
                                let lost = book_transfer(&task, rt, id, &inner.queue);
                                let woken = wake_one(&mut inner.senders, rt);
                                drop(inner);
                                if let Some(woken) = woken {
                                    rt.dispatch(woken);
                                }
                                if lost {
                                    rt.settle_channels();
                                }
                            }
                            // R-ON-END and R-ON-ERR (v0.13): the end of the stream.
                            None if end.is_some() && closed(rt, &task.path, id) => match inner.mark.clone() {
                                None => {
                                    drop(inner);
                                    task.node = *otherwise;
                                }
                                Some(e) => {
                                    drop(inner);
                                    drop(guard);
                                    return raise(task, rt, ErrorValue::Poisoned(Box::new(e)));
                                }
                            },
                            // R-ON-EMPTY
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
                        // As at R-SPAWN: each holds its own part before the other can run.
                        right.book(rt);
                        left.book(rt);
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
                let batched = match kind {
                    AllKind::Dfs => false,
                    AllKind::Gpu => rt.bulk.is_some(),
                    // Without the batch record, that is: so never under the controlled harness, which keeps it.
                    AllKind::Tabled => {
                        rt.bulk.as_ref().is_some_and(|bulk| bulk.record.is_none())
                            && task.is_for_engine(code, *query)
                    }
                };
                let set = match kind {
                    // With a batcher, `@gpu all` takes two turns, and so does a `tabled all` that goes
                    // there. In the first the request is staged and the task goes to the batcher, which
                    // is not a step of the task. In the second the answer is there, and the task takes
                    // the transition R-GPU-ALL or R-GPU-FAIL (R-TAB-ALL or R-TAB-FAIL): only now does
                    // the result have an effect (§5.1, *Staging and commitment*).
                    AllKind::Gpu | AllKind::Tabled if batched => match task.delivered.take() {
                        None if matches!(mode, Mode::Commit(_)) => {
                            return fault(task, rt, "a commit began without the answer of its batch");
                        }
                        None => {
                            let request = match task.bulk_request(code) {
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
                                Ok(set) => set,
                                Err(why) => return fault(task, rt, &why),
                            }
                        }
                    },
                    // The task's own part is exhausted, and workers still search parts of
                    // the tree that it handed over (or-parallel `all`, `orpar`).
                    AllKind::Dfs if task.search.is_none() && task.record.is_some() => {
                        let record = task.record.as_deref().cloned().expect("a record");
                        match orpar::finish(rt, &record, budget) {
                            None => continue,
                            Some(Err(why)) => return fault(task, rt, &why),
                            Some(Ok(found)) => {
                                task.record = None;
                                let mut answers = std::mem::take(&mut task.answers);
                                answers.extend(found);
                                Term::set(answers)
                            }
                        }
                    }
                    // R-QUERY, R-SEARCH and R-ALL-ANS until the search is exhausted
                    AllKind::Dfs => match task.seek(rt, *query, budget) {
                        Found::Paused => {
                            // Workers that wait take over parts of the tree, on a turn of
                            // the machine's own scheduler.
                            if matches!(mode, Mode::Quantum(_)) {
                                if let Some(search) = task.search.as_mut() {
                                    orpar::offer_parts(
                                        rt,
                                        search,
                                        &task.store,
                                        &mut task.record,
                                        Kind::All(*template),
                                        base,
                                    );
                                }
                            }
                            continue;
                        }
                        Found::Answer => {
                            match task.store.resolve(code, Cell::code(*template, base)) {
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
                            Term::set(std::mem::take(&mut task.answers))
                        }
                    },
                    // The placement annotation does not change the result (Theorem 4(a)).
                    AllKind::Tabled | AllKind::Gpu => match task.bulk(code, *query, *template) {
                        Ok(answers) => Term::set(answers),
                        Err(why) => return fault(task, rt, &why),
                    },
                };
                // R-ALL-DONE, R-TAB-ALL, R-GPU-ALL, or the failing rule of each: the
                // destination against the set value.
                if task.store.unify_value(code, Cell::code(*dest, base), &set) {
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
