//! The pure engine: depth-first search in clause order with occurs-check unification
//! (specification §3.4, and the *Pure engine* paragraph of §5).
//!
//! The reference machine keeps a stack of branches, each with its own copy of the goal.
//! This engine keeps one binding store and undoes bindings on backtracking instead. The
//! correspondence: a branch on the reference stack that is not on top is a *choice point*
//! here, and the alternatives of S-CALL and S-BUILTIN that the reference pushes all at once
//! are taken one after the other, in the same order. So the answers come in the order of
//! the reference traversal (Lemma 6), and the search diverges where it diverges.
//!
//! Every call to a table and every call of a built-in that can have several completions
//! (in v0.9, `member`) is a choice point that backtracking re-enters, with its matches in
//! canonical order (§5; the controls B3 and B9). A functional built-in or a test leaves no
//! choice point: its one completion, if any, is taken at once (B15).
//!
//! A clause whose body begins with an equation between a parameter and a term with a
//! constructor is not tried when the argument there has another constructor
//! ([`ClauseCode::guard`]): its branch would fail at that equation, so skipping it changes
//! nothing but the steps taken. A choice point ends when no clause after the one taken may
//! match, so a predicate that is deterministic by its first equations, such as `app` on a
//! given list, leaves none behind; and or-parallel search (`orpar`) hands over only
//! alternatives that do more than fail at once.

use crate::code::{CGoal, CTerm, ClauseCode, Code, GoalId, PredBody, TRUE, TermId};
use crate::store::{Cell, Store, Tm, View};
use std::collections::VecDeque;
use std::sync::Arc;
// The standard atomics also in a model-checking build: this counter is no part of the
// protocol that is checked there.
use std::sync::atomic::{AtomicU64, Ordering};
use streamlog_core::{Builtin, Kind, MEMBER, Mode, Term};

const NO_KONT: u32 = u32::MAX;

/// The largest part of a search, in cells, trail entries and continuations copied, that is
/// handed over without being paid for by steps ([`Search::split`]).
pub const SMALL_PART: u64 = 256;

/// What remains to be done after the current clause body: a goal, its frame, and the rest.
#[derive(Clone, Copy, Debug)]
struct Kont {
    goal: GoalId,
    base: u32,
    parent: u32,
}

/// A call with alternatives left, and the state to return to for the next one.
#[derive(Clone, Copy, Debug)]
struct Choice {
    /// The `Call` or `Builtin` goal, the frame it is read in, and what follows the call.
    call: GoalId,
    base: u32,
    kont: u32,
    /// The next clause, row or element to try.
    next: u32,
    /// The sizes of the trail, the store and the continuations when the call was made.
    trail: u32,
    cells: u32,
    konts: u32,
}

/// What a run of the engine ended with.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Found {
    /// The store holds the bindings of the next answer of the query.
    Answer,
    /// There is no further answer; the store is as it was before the search.
    Exhausted,
    /// The step budget ran out (a safe point, F1); run again to continue.
    Paused,
}

/// The calls that the searches of this process have made so far.
static CALLS: AtomicU64 = AtomicU64::new(0);

/// The number of calls of pure predicates (and of built-ins) that the searches of this
/// process have made: the logical inferences of the top-down engine, as a benchmark
/// counts them. It is a counter for measurements, added to once per turn of a search, and
/// nothing in a run depends on it.
pub fn calls() -> u64 {
    CALLS.load(Ordering::Relaxed)
}

/// A search in progress: the status `srch` of a task.
#[derive(Clone, Debug)]
pub struct Search {
    goal: GoalId,
    base: u32,
    kont: u32,
    konts: Vec<Kont>,
    /// The choice points, oldest first: the newest is retried, the oldest handed over.
    choices: VecDeque<Choice>,
    /// The sizes of the store and of the trail when the search began.
    cells: u32,
    trail: u32,
    /// The next move is to take the next alternative of the newest choice point.
    backtrack: bool,
    /// The steps taken and not yet paid for by the copy of a part handed over ([`Search::split`]).
    credit: u64,
}

/// Whether the clause may match the call with these arguments, read in the frame at
/// `base`: not if its guard names a constructor and the argument has another one.
fn may_match(code: &Code, store: &Store, clause: &ClauseCode, args: &[TermId], base: u32) -> bool {
    let Some((at, ctor)) = &clause.guard else { return true };
    let same = |c: &streamlog_core::Ctor| c.idx == ctor.idx && c.name == ctor.name;
    match store.view(code, &Tm::Code(args[*at as usize], base)) {
        View::Code(id, _) => match code.term(id) {
            CTerm::Ground(Term::Ctor(c, _)) | CTerm::Ctor(c, _) | CTerm::Closed(c, _) => same(c),
            _ => true,
        },
        View::Val(v) => match v.as_ref() {
            Term::Ctor(c, _) => same(c),
            _ => true,
        },
        View::Var(_) | View::Cap(_) => true,
    }
}

/// The values at the `+` positions of a built-in call, or `None` if one is not ground (the
/// call is then not realized, which a well-moded program never does).
fn inputs(code: &Code, store: &Store, b: &Builtin, args: &[TermId], base: u32) -> Option<Vec<Term>> {
    b.params
        .iter()
        .zip(args)
        .filter(|((m, _), _)| *m == Mode::In)
        .map(|(_, a)| store.resolve(code, &Tm::Code(*a, base)))
        .collect()
}

/// The arguments at the `−` positions of a built-in call, in order.
fn outputs(b: &Builtin, args: &[TermId]) -> Vec<TermId> {
    b.params.iter().zip(args).filter(|((m, _), _)| *m == Mode::Out).map(|(_, a)| *a).collect()
}

/// The elements of the set value that the term denotes, if it denotes one.
fn elements(code: &Code, store: &Store, set: TermId, base: u32) -> Option<Arc<[Term]>> {
    let of = |t: &Term| match t {
        Term::Set(elems) => Some(elems.clone()),
        _ => None,
    };
    match store.view(code, &Tm::Code(set, base)) {
        View::Val(v) => of(v.as_ref()),
        View::Code(id, _) => match code.term(id) {
            CTerm::Ground(t) => of(t),
            _ => None,
        },
        View::Var(_) | View::Cap(_) => None,
    }
}

impl Search {
    /// R-QUERY: the search for the query `q . 0` at `query`, read in the frame at `base`.
    pub fn start(store: &mut Store, query: GoalId, base: u32) -> Search {
        let cells = store.cells.len() as u32;
        let trail = store.trail.len() as u32;
        // Every binding of a variable of the task is undone when the search backtracks.
        store.trail_limit = cells;
        Search {
            goal: query,
            base,
            kont: NO_KONT,
            konts: Vec::new(),
            choices: VecDeque::new(),
            cells,
            trail,
            backtrack: false,
            credit: 0,
        }
    }

    /// The size of the store when the search began: the cells below it are the task's.
    pub fn cells(&self) -> u32 {
        self.cells
    }

    /// Whether a choice point is left: after an answer, whether the search may find another.
    /// A choice point ends when no alternative after the one taken may match, so a search
    /// that is deterministic by the first equations of its clauses leaves none.
    pub fn has_alternatives(&self) -> bool {
        !self.choices.is_empty()
    }

    fn pop_choice(&mut self, store: &mut Store) {
        self.choices.pop_back();
        store.trail_limit = self.choices.back().map_or(self.cells, |c| c.cells);
    }

    /// The alternative is taken; it was the last one if `last`.
    fn taken(&mut self, store: &mut Store, next: u32, last: bool) {
        if last {
            self.pop_choice(store);
        } else if let Some(top) = self.choices.back_mut() {
            top.next = next;
        }
    }

    /// Returns to the newest choice point and takes its next alternative. `false` if there
    /// is none: the search is exhausted, and the store is as it was before the search.
    fn retry(&mut self, code: &Code, store: &mut Store) -> bool {
        loop {
            let Some(top) = self.choices.back().copied() else {
                store.undo_to(self.trail as usize);
                store.cells.truncate(self.cells as usize);
                return false;
            };
            store.undo_to(top.trail as usize);
            store.cells.truncate(top.cells as usize);
            self.konts.truncate(top.konts as usize);
            store.trail_limit = top.cells;
            let first = top.next as usize;
            match code.goal(top.call) {
                CGoal::Call(p, args, next) => match &code.pred(*p).body {
                    PredBody::Clauses(clauses) => {
                        // The first clause from here that may match, and the next one after
                        // it: the choice point ends when there is none.
                        let fits = |j: &usize| may_match(code, store, &clauses[*j], args, top.base);
                        let Some(taken) = (first..clauses.len()).find(fits) else {
                            self.pop_choice(store);
                            continue;
                        };
                        let after = (taken + 1..clauses.len()).find(fits);
                        self.taken(store, after.unwrap_or(0) as u32, after.is_none());
                        let clause = &clauses[taken];
                        // A fresh variant of the clause: a new frame, with the parameters
                        // standing for the arguments (S-CALL).
                        let frame = store.alloc(clause.slots);
                        for (i, a) in args.iter().enumerate() {
                            let cell = store.param(code, &Tm::Code(*a, top.base));
                            store.cells[frame as usize + i] = cell;
                        }
                        self.kont = if *next == TRUE {
                            top.kont
                        } else {
                            self.konts.push(Kont { goal: *next, base: top.base, parent: top.kont });
                            (self.konts.len() - 1) as u32
                        };
                        (self.goal, self.base) = (clause.body, frame);
                    }
                    PredBody::Rows(rows) => {
                        // The rows that match, in canonical order: one branch each.
                        let mark = store.trail.len();
                        let mut i = first;
                        while i < rows.len() {
                            if args
                                .iter()
                                .zip(&rows[i])
                                .all(|(a, v)| store.unify_value(code, *a, top.base, v))
                            {
                                break;
                            }
                            store.undo_to(mark);
                            i += 1;
                        }
                        if i >= rows.len() {
                            self.pop_choice(store);
                            continue;
                        }
                        self.taken(store, (i + 1) as u32, i + 1 == rows.len());
                        (self.goal, self.base, self.kont) = (*next, top.base, top.kont);
                    }
                },
                CGoal::Builtin(b, args, next) => {
                    // S-BUILTIN for a built-in with several completions: one branch per
                    // completion, in ascending canonical order. For `member` the
                    // completions are the elements of the set, read where they are.
                    let completions: Arc<[Vec<Term>]> = match (b.name, args.as_slice()) {
                        (MEMBER, [_, set]) => elements(code, store, *set, top.base)
                            .map(|elems| elems.iter().map(|v| vec![v.clone()]).collect())
                            .unwrap_or_else(|| Arc::from(Vec::new())),
                        _ => inputs(code, store, b, args, top.base)
                            .and_then(|vs| b.completions(&vs).ok())
                            .map(Arc::from)
                            .unwrap_or_else(|| Arc::from(Vec::new())),
                    };
                    let outs: Vec<TermId> = outputs(b, args);
                    let mark = store.trail.len();
                    let mut i = first;
                    while i < completions.len() {
                        if outs
                            .iter()
                            .zip(&completions[i])
                            .all(|(o, v)| store.unify_value(code, *o, top.base, v))
                        {
                            break;
                        }
                        store.undo_to(mark);
                        i += 1;
                    }
                    if i >= completions.len() {
                        self.pop_choice(store);
                        continue;
                    }
                    self.taken(store, (i + 1) as u32, i + 1 == completions.len());
                    (self.goal, self.base, self.kont) = (*next, top.base, top.kont);
                }
                CGoal::True | CGoal::Unify(..) => {
                    self.pop_choice(store);
                    continue;
                }
            }
            self.backtrack = false;
            return true;
        }
    }

    /// Runs the search until the next answer, until it is exhausted, or until `budget`
    /// steps have been taken. After an answer, running again looks for the next one.
    pub fn run(&mut self, code: &Code, store: &mut Store, budget: &mut u32) -> Found {
        let mut calls = 0;
        let before = *budget;
        let found = self.steps(code, store, budget, &mut calls);
        self.credit += u64::from(before - *budget);
        CALLS.fetch_add(calls, Ordering::Relaxed);
        found
    }

    fn steps(&mut self, code: &Code, store: &mut Store, budget: &mut u32, calls: &mut u64) -> Found {
        loop {
            if *budget == 0 {
                return Found::Paused;
            }
            *budget -= 1;
            if self.backtrack {
                if !self.retry(code, store) {
                    return Found::Exhausted;
                }
                continue;
            }
            match code.goal(self.goal) {
                CGoal::True => {
                    if self.kont == NO_KONT {
                        self.backtrack = true;
                        return Found::Answer;
                    }
                    let k = self.konts[self.kont as usize];
                    (self.goal, self.base, self.kont) = (k.goal, k.base, k.parent);
                }
                CGoal::Unify(a, b, next) => {
                    if store.unify(code, &Tm::Code(*a, self.base), &Tm::Code(*b, self.base)) {
                        self.goal = *next;
                    } else {
                        self.backtrack = true;
                    }
                }
                CGoal::Builtin(b, args, next) if b.kind != Kind::Several => {
                    // A functional built-in or a test: at most one completion, so no choice
                    // point. Its equations are made at once; if there is no completion, or
                    // an equation fails, the search backtracks (S-BUILTIN, §5).
                    *calls += 1;
                    let one = inputs(code, store, b, args, self.base)
                        .and_then(|vs| b.completions(&vs).ok())
                        .and_then(|mut cs| cs.pop());
                    let base = self.base;
                    match one {
                        Some(w)
                            if outputs(b, args)
                                .iter()
                                .zip(&w)
                                .all(|(o, v)| store.unify_value(code, *o, base, v)) =>
                        {
                            self.goal = *next;
                        }
                        _ => self.backtrack = true,
                    }
                }
                CGoal::Call(..) | CGoal::Builtin(..) => {
                    *calls += 1;
                    let cells = store.cells.len() as u32;
                    self.choices.push_back(Choice {
                        call: self.goal,
                        base: self.base,
                        kont: self.kont,
                        next: 0,
                        trail: store.trail.len() as u32,
                        cells,
                        konts: self.konts.len() as u32,
                    });
                    store.trail_limit = cells;
                    self.backtrack = true;
                }
            }
        }
    }

    /// R-ONCE-YES and R-IF-YES: the bindings of the answer are kept and the rest of the
    /// search is discarded. The bindings are made independent of the frames of the search,
    /// which are then released.
    pub fn commit(self, code: &Code, store: &mut Store) {
        let bound: Vec<u32> =
            store.trail[self.trail as usize..].iter().copied().filter(|cell| *cell < self.cells).collect();
        let detached: Option<Vec<_>> =
            bound.iter().map(|cell| store.detach(code, &Tm::Cell(*cell))).collect();
        store.trail.truncate(self.trail as usize);
        store.trail_limit = 0;
        // An answer is ground in a well-moded program. If it is not, the frames stay.
        if let Some(detached) = detached {
            for (cell, content) in bound.into_iter().zip(detached) {
                store.cells[cell as usize] = content;
            }
            store.cells.truncate(self.cells as usize);
        }
    }

    /// The end of a search that is exhausted: nothing of it remains in the store.
    pub fn finish(self, store: &mut Store) {
        store.trail.truncate(self.trail as usize);
        store.trail_limit = 0;
    }

    /// Or-parallel search: the alternatives not yet tried at the oldest choice point, as a
    /// search of their own over a copy of the store as it was at that choice point. This
    /// search will not try them any more. `None` if there is no such choice point other
    /// than the one whose first alternative is about to be taken.
    ///
    /// The two searches together traverse the subtrees that this one would have
    /// traversed, each exactly once, so the answers are the same and an infinite subtree
    /// is still traversed forever. Only their order differs, and `all` collects a set.
    ///
    /// A part larger than [`SMALL_PART`] is paid for by the steps of the search: `None`
    /// also if the search has taken fewer steps since its last paid part than the part
    /// would copy (cells, trail entries and continuations). A smaller part is free, since
    /// copying it costs about as much as a few steps. A part needs a choice point, and a
    /// step makes at most one, so the copies of a search are bounded by `SMALL_PART + 1`
    /// times its steps, and a long search whose store grows, or one that leaves a choice
    /// point at every step, is not made quadratic by handing parts over at every pause.
    pub fn split(&mut self, store: &Store) -> Option<(Search, Store)> {
        // While a backtrack is pending, the next move takes an alternative of the newest
        // choice point: handing that one over would leave this search nothing to do.
        let usable = self.choices.len().saturating_sub(usize::from(self.backtrack));
        if usable == 0 {
            return None;
        }
        let oldest = self.choices.front()?;
        let cost = u64::from(oldest.cells)
            + (store.trail.len() as u64).saturating_sub(u64::from(oldest.trail))
            + u64::from(oldest.konts);
        if cost > SMALL_PART {
            if self.credit < cost {
                return None;
            }
            self.credit -= cost;
        }
        let choice = self.choices.pop_front()?;
        // The store at the choice point: the cells that existed then, with the bindings
        // made since undone. The bindings made before it are final for the new search,
        // which never backtracks past the choice point, so its trail starts empty.
        let mut cells = store.cells[..choice.cells as usize].to_vec();
        for cell in &store.trail[choice.trail as usize..] {
            if let Some(c) = cells.get_mut(*cell as usize) {
                *c = Cell::Unbound;
            }
        }
        let copy = Store::with_cells(cells, choice.cells);
        let search = Search {
            goal: choice.call,
            base: choice.base,
            kont: choice.kont,
            konts: self.konts[..choice.konts as usize].to_vec(),
            choices: VecDeque::from([Choice { trail: 0, ..choice }]),
            cells: choice.cells,
            trail: 0,
            backtrack: true,
            credit: 0,
        };
        Some((search, copy))
    }
}
