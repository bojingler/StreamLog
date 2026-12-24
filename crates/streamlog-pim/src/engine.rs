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
//!
//! A negated call and an aggregate (S-NOT, S-AGG, v0.12) are decided by the whole search of
//! their atom. That search runs in the same store, above a choice point that marks where it
//! began (a *sub-search*): the atom's goal ends in [`CGoal::Answered`] instead of the rest
//! of the clause. An answer of a negated call cuts its sub-search away and fails the branch;
//! an answer of an aggregate's atom adds its tuple and backtracks for the next. When
//! backtracking reaches the mark, the sub-search is exhausted: the negated call holds, or
//! the aggregate takes its value, and the branch goes on. Sub-searches nest, and the steps
//! they take are steps of the search, so a search pauses inside one like anywhere else
//! (F1), and one that never ends keeps its task searching, as the self-loop of S-NOT and
//! S-AGG does on the reference machine.

use crate::code::{CGoal, CTerm, ClauseCode, Code, GoalId, PredBody, TRUE, TermId};
use crate::lanes;
use crate::store::{Store, Tm, View};
use std::cell::Cell;
use std::cmp::Ordering as Order;
use std::collections::VecDeque;
use std::sync::Arc;
// The standard atomics also in a model-checking build: this counter is no part of the
// protocol that is checked there.
use std::sync::atomic::{AtomicU64, Ordering};
use streamlog_core::{Builtin, Completions, Integer, Kind, MEMBER, Mode, Small, Term, canon_cmp};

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

/// The search of a negated call or of an aggregate's atom, in progress.
#[derive(Clone, Debug)]
struct Sub {
    /// The index among the choice points of the one that marks where it began: its `call`
    /// is the `Not` or `Agg` goal.
    at: u32,
    /// The tuples of the answers found so far, for an aggregate.
    tuples: Vec<Vec<Term>>,
}

/// The canonical order on tuples of values of the same types: component by component.
fn tuple_cmp(a: &[Term], b: &[Term]) -> Order {
    a.iter().zip(b).map(|(x, y)| canon_cmp(x, y)).find(|o| o.is_ne()).unwrap_or(a.len().cmp(&b.len()))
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

std::thread_local! {
    /// Those of a worker that are not in the total yet. A program may ask millions of short
    /// queries, and if every one were added at its end, the workers would wait for each other
    /// there more than anywhere else.
    static OWN_CALLS: Cell<u64> = const { Cell::new(0) };
}

/// The number of calls of pure predicates (and of built-ins) that the searches of this
/// process have made: the logical inferences of the top-down engine, as a benchmark
/// counts them. It is a counter for measurements, and nothing in a run depends on it. A worker
/// adds its calls when it ends, so those of a run are in it once its machine is dropped.
pub fn calls() -> u64 {
    CALLS.load(Ordering::Relaxed)
}

/// The calling worker ends: its calls go to the total.
pub fn add_calls() {
    CALLS.fetch_add(OWN_CALLS.take(), Ordering::Relaxed);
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
    /// The sub-searches in progress, the innermost last: each one's mark is newer than the
    /// marks of those before it.
    subs: Vec<Sub>,
}

/// The lists of a search, which its worker keeps for the next one (`crate::lanes`).
#[derive(Default)]
pub struct Lists {
    konts: Vec<Kont>,
    choices: VecDeque<Choice>,
}

impl Lists {
    /// Empties them. Whether they are small enough to be kept.
    pub fn clear(&mut self) -> bool {
        const FEW: usize = 1024;
        self.konts.clear();
        self.choices.clear();
        self.konts.capacity() <= FEW && self.choices.capacity() <= FEW
    }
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
        // An argument of another type than the guard cannot be, so an integer never comes here.
        View::Var(_) | View::Int(_) | View::Cap(_) => true,
    }
}

/// S-BUILTIN for a functional built-in or a test, which has at most one completion: whether it has
/// one and its equation holds. A call whose `+` positions are not ground is not realized and has
/// none, which a well-moded program never makes.
fn completes(code: &Code, store: &mut Store, b: &Builtin, args: &[TermId], base: u32) -> bool {
    // Arithmetic and comparisons of small integers, and comparisons of values that need not be
    // put together: no term is made.
    if let [x, y, out @ ..] = args {
        if let (Some(n), Some(m)) = (store.int(code, *x, base), store.int(code, *y, base)) {
            match (b.small(n, m), out) {
                (Some(Small::None), _) => return false,
                (Some(Small::Holds), _) => return true,
                (Some(Small::One(v)), [out]) => return store.unify_int(code, *out, base, v),
                _ => {}
            }
        } else if let (Some(v), Some(w)) = (store.whole(code, *x, base), store.whole(code, *y, base))
            && let Some(holds) = b.compare(v, w)
        {
            return holds;
        }
    }
    // The `+` positions come first in every row of the table but that of `member`.
    const EMPTY: Term = Term::Int(Integer::ZERO);
    let mut inputs = [EMPTY; 3];
    let n = b.params.iter().filter(|(m, _)| *m == Mode::In).count();
    for (v, a) in inputs.iter_mut().zip(&args[..n]) {
        match store.resolve(code, &Tm::Code(*a, base)) {
            Some(t) => *v = t,
            None => return false,
        }
    }
    match (b.complete(&inputs[..n]), &args[n..]) {
        (Ok(Completions::Holds), _) => true,
        (Ok(Completions::One(v)), [out]) => store.unify_value(code, *out, base, &v),
        _ => false,
    }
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
        View::Var(_) | View::Int(_) | View::Cap(_) => None,
    }
}

impl Search {
    /// The terms the search keeps outside the store: the tuples its sub-searches have
    /// collected (`collect` marks the names in them).
    pub fn for_each_term(&self, mut f: impl FnMut(&Term)) {
        for sub in &self.subs {
            for tuple in &sub.tuples {
                for t in tuple {
                    f(t);
                }
            }
        }
    }

    /// R-QUERY: the search for the query `q . 0` at `query`, read in the frame at `base`.
    pub fn start(store: &mut Store, query: GoalId, base: u32) -> Search {
        let cells = store.cells.len() as u32;
        let trail = store.trail.len() as u32;
        // Every binding of a variable of the task is undone when the search backtracks.
        store.trail_limit = cells;
        let Lists { konts, choices } = lanes::lists();
        Search {
            goal: query,
            base,
            kont: NO_KONT,
            konts,
            choices,
            cells,
            trail,
            backtrack: false,
            credit: 0,
            subs: Vec::new(),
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
                    // completion, in ascending canonical order. They are the elements of the
                    // set, which every return to the choice point looks at where they are.
                    debug_assert_eq!(b.name, MEMBER, "the only one with several completions");
                    let [out, set] = args.as_slice() else { unreachable!("`member` has two arguments") };
                    let elements = elements(code, store, *set, top.base).unwrap_or_default();
                    let mark = store.trail.len();
                    let mut i = first;
                    while i < elements.len() {
                        if store.unify_value(code, *out, top.base, &elements[i]) {
                            break;
                        }
                        store.undo_to(mark);
                        i += 1;
                    }
                    if i >= elements.len() {
                        self.pop_choice(store);
                        continue;
                    }
                    self.taken(store, (i + 1) as u32, i + 1 == elements.len());
                    (self.goal, self.base, self.kont) = (*next, top.base, top.kont);
                }
                // The mark of a sub-search: it is exhausted, and its bindings are undone.
                CGoal::Not(_, next) => {
                    // S-NOT: the search of the negated call found no answer, so the call
                    // holds and the branch goes on.
                    debug_assert_eq!(self.subs.last().map(|s| s.at as usize + 1), Some(self.choices.len()));
                    self.pop_choice(store);
                    self.subs.pop();
                    (self.goal, self.base, self.kont) = (*next, top.base, top.kont);
                }
                CGoal::Agg(ix, next) => {
                    // S-AGG: the value over the set of the tuples found, equated with the
                    // destination; without a value, or if the equation fails, the branch
                    // fails.
                    debug_assert_eq!(self.subs.last().map(|s| s.at as usize + 1), Some(self.choices.len()));
                    self.pop_choice(store);
                    let mut tuples = self.subs.pop().map(|sub| sub.tuples).unwrap_or_default();
                    tuples.sort_by(|a, b| tuple_cmp(a, b));
                    tuples.dedup_by(|a, b| tuple_cmp(a, b).is_eq());
                    let agg = &code.aggs[*ix as usize];
                    match agg.kind.apply(agg.ty.as_ref(), &tuples) {
                        Ok(Some(v)) if store.unify_value(code, agg.dest, top.base, &v) => {
                            (self.goal, self.base, self.kont) = (*next, top.base, top.kont);
                        }
                        _ => continue,
                    }
                }
                CGoal::True | CGoal::Unify(..) | CGoal::Answered => {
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
        OWN_CALLS.set(OWN_CALLS.get() + calls);
        if lanes::mine().is_none() {
            add_calls();
        }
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
                    if completes(code, store, b, args, self.base) {
                        self.goal = *next;
                    } else {
                        self.backtrack = true;
                    }
                }
                CGoal::Call(..) | CGoal::Builtin(..) => {
                    *calls += 1;
                    self.push_choice(store);
                    self.backtrack = true;
                }
                CGoal::Not(atom, _) => {
                    // S-NOT: the search of the negated call, above its mark.
                    let atom = *atom;
                    self.open_sub(store);
                    self.goal = atom;
                }
                CGoal::Agg(ix, _) => {
                    // S-AGG: the search of the aggregate's atom, above its mark.
                    let atom = code.aggs[*ix as usize].atom;
                    self.open_sub(store);
                    self.goal = atom;
                }
                CGoal::Answered => self.answered(code, store),
            }
        }
    }

    /// A choice point for the goal at hand, with the state to return to.
    fn push_choice(&mut self, store: &mut Store) {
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
    }

    /// Opens the sub-search of the negated call or the aggregate at hand: its mark is a
    /// choice point with no alternative, which backtracking reaches when the sub-search is
    /// exhausted (`retry`).
    fn open_sub(&mut self, store: &mut Store) {
        self.subs.push(Sub { at: self.choices.len() as u32, tuples: Vec::new() });
        self.push_choice(store);
    }

    /// An answer of the innermost sub-search.
    fn answered(&mut self, code: &Code, store: &mut Store) {
        let Some(sub) = self.subs.last_mut() else {
            unreachable!("`Answered` ends the goal of a sub-search only");
        };
        let mark = self.choices[sub.at as usize];
        match code.goal(mark.call) {
            CGoal::Agg(ix, _) => {
                // The values of the tuple, read in the frame of the aggregate's clause. They
                // are ground in a well-moded program (spec/ERRATA.md, E2); a tuple that is
                // not is no answer, as an unrealized call of a built-in is none.
                let agg = &code.aggs[*ix as usize];
                let tuple: Option<Vec<Term>> =
                    agg.tuple.iter().map(|slot| store.resolve(code, &Tm::Cell(mark.base + slot))).collect();
                sub.tuples.extend(tuple);
            }
            _ => {
                // The negated call has an answer: the sub-search is cut away, mark and all,
                // and the branch fails.
                self.choices.truncate(sub.at as usize);
                self.subs.pop();
                store.trail_limit = self.choices.back().map_or(self.cells, |c| c.cells);
            }
        }
        self.backtrack = true;
    }

    /// R-ONCE-YES and R-IF-YES: the bindings of the answer are kept and the rest of the
    /// search is discarded. The bindings are made independent of the frames of the search,
    /// which are then released.
    pub fn commit(self, code: &Code, store: &mut Store) {
        debug_assert!(self.subs.is_empty(), "an answer is found outside every sub-search");
        let detached = store.detach_since(code, self.cells, self.trail);
        store.trail_limit = 0;
        // An answer is ground in a well-moded program. If it is not, the frames stay.
        if detached {
            store.cells.truncate(self.cells as usize);
        }
        lanes::end_lists(Lists { konts: self.konts, choices: self.choices });
    }

    /// The end of a search that is exhausted: nothing of it remains in the store.
    pub fn finish(self, store: &mut Store) {
        store.trail.truncate(self.trail as usize);
        store.trail_limit = 0;
        lanes::end_lists(Lists { konts: self.konts, choices: self.choices });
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
    ///
    /// Only alternatives outside every sub-search are handed over (a negated call's or an
    /// aggregate's, see the module comment): those of a sub-search belong to the decision
    /// of its rule, which this search makes. The oldest choice point is outside all of them
    /// unless it is the mark of the outermost one.
    pub fn split(&mut self, store: &Store) -> Option<(Search, Store)> {
        // While a backtrack is pending, the next move takes an alternative of the newest
        // choice point: handing that one over would leave this search nothing to do.
        let usable = self.choices.len().saturating_sub(usize::from(self.backtrack));
        if usable == 0 || self.subs.first().is_some_and(|sub| sub.at == 0) {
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
        for sub in &mut self.subs {
            sub.at -= 1;
        }
        // The store at the choice point: the cells that existed then, with the bindings and
        // marks made since undone. The bindings made before it are final for the new search,
        // which never backtracks past the choice point, so its trail starts empty.
        let copy = Store::with_cells(store.cells_at(choice.cells, choice.trail), choice.cells);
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
            subs: Vec::new(),
        };
        Some((search, copy))
    }
}
