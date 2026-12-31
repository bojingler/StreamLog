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
//! The engine runs the operations into which the clauses are compiled (`ops`). The arguments of a
//! call are in registers, and so is every value that nothing needs after the next call. A clause whose
//! body begins with an equation between a parameter and a term with a constructor is not tried when the argument there has another
//! constructor ([`ClauseCode::guard`]): its branch would fail at that equation, so skipping it changes
//! nothing but the steps taken. The same holds for a comparison before the first call of the body, as in
//! `place(N, K, Qs, R) :- K > 0, …` ([`ClauseCode::test`]). A choice point ends when no clause after the one taken may
//! match, so a predicate that is deterministic by its first equations, such as `app` on a
//! given list, leaves none behind; and or-parallel search (`orpar`) hands over only
//! alternatives that do more than fail at once.
//!
//! **Nothing is in a register between two turns.** A choice point keeps the arguments of its call as
//! a small frame of their own in the store, and so does a search that pauses at a call. So what looks at a search from outside, a
//! collection or the hand-over of a part, finds everything in cells.
//!
//! A negated call and an aggregate (S-NOT, S-AGG, v0.12) are decided by the whole search of
//! their atom. That search runs in the same store, above a choice point that marks where it
//! began (a *sub-search*): the atom is followed by [`Op::Answered`] instead of the rest
//! of the clause. An answer of a negated call cuts its sub-search away and fails the branch;
//! an answer of an aggregate's atom adds its tuple and backtracks for the next. When
//! backtracking reaches the mark, the sub-search is exhausted: the negated call holds, or
//! the aggregate takes its value, and the branch goes on. Sub-searches nest, and the steps
//! they take are steps of the search, so a search pauses inside one like anywhere else
//! (F1), and one that never ends keeps its task searching, as the self-loop of S-NOT and
//! S-AGG does on the reference machine.
//!
//! Between two steps a search may give back the frames that it can no longer reach
//! (`Search::collect`, and `frames`). That changes no answer and takes no step.

use crate::code::{ANSWERED, Code, GoalId, NO_CTOR, PredBody, RETURN};
use crate::frames::Reached;
use crate::lanes;
use crate::ops::{Arg, At, CallCode, Callee, ClauseCode, Dst, Entry, NONE, Op, ROWS, Side, Test};
use crate::store::{Cell, Content, MARK, Pattern, Store};
use std::cmp::Ordering as Order;
use std::collections::VecDeque;
// The standard atomics also in a model-checking build: this counter is no part of the
// protocol that is checked there.
use std::sync::atomic::{AtomicU64, Ordering};
use streamlog_core::{Builtin, Completions, Elems, IntOp, Integer, Kind, Mode, Small, Term, canon_cmp};

const NO_KONT: u32 = u32::MAX;

/// The largest part of a search, in cells, trail entries and continuations copied, that is
/// handed over without being paid for by steps ([`Search::split`]).
pub const SMALL_PART: u64 = 256;

/// The steps between two looks at the size of a search, when a turn has more.
const LOOK: usize = 4096;

/// A search collects again when it has grown by this many times what the last collection left, so
/// that all collections together look at a small part of the cells that were ever allocated.
const GROWTH: usize = 3;

/// After collections that gave little back a search waits longer, up to this many times.
const PATIENCE: usize = 4 * GROWTH;

/// What remains to be done after a call: the operations from `at` on, in their frame, and the rest.
#[derive(Clone, Copy, Debug)]
struct Kont {
    at: At,
    base: u32,
    parent: u32,
}

/// A call with alternatives left, and the state to return to for the next one.
#[derive(Clone, Copy, Debug)]
struct Choice {
    /// The operation that makes the call with the cells of the frame at `base` as its arguments, or the
    /// negated call or the aggregate whose search began here, and its frame; and what follows the call.
    at: At,
    base: u32,
    kont: u32,
    /// The next clause, by its place in `Code::lists`, or the next row or element to try.
    next: u32,
    /// The sizes of the trail, the store and the continuations when the call was made.
    trail: u32,
    cells: u32,
    konts: u32,
    /// The length of the table of values.
    vals: u32,
}

/// The search of a negated call or of an aggregate's atom, in progress.
#[derive(Clone, Debug)]
struct Sub {
    /// The index among the choice points of the one that marks where it began: its operation
    /// is the `Not` or the `Agg`.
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
    static OWN_CALLS: std::cell::Cell<u64> = const { std::cell::Cell::new(0) };
}

/// The number of calls of pure predicates (and of built-ins) that the searches of this
/// process have made: the logical inferences of the top-down engine, as a benchmark
/// counts them. It is a counter for measurements, and nothing in a run depends on it. A worker
/// adds its calls when it ends, so those of a run are in it once its machine is dropped.
pub fn calls() -> u64 {
    CALLS.load(Ordering::Relaxed)
}

fn count_calls(calls: u64) {
    OWN_CALLS.set(OWN_CALLS.get() + calls);
    if lanes::mine().is_none() {
        add_calls();
    }
}

/// The calling worker ends: its calls go to the total.
pub fn add_calls() {
    CALLS.fetch_add(OWN_CALLS.take(), Ordering::Relaxed);
}

/// A search in progress: the status `srch` of a task.
#[derive(Clone, Debug)]
pub struct Search {
    /// The next operation, and the frame it is read in.
    at: At,
    base: u32,
    kont: u32,
    konts: Vec<Kont>,
    /// The choice points, oldest first: the newest is retried, the oldest handed over.
    choices: VecDeque<Choice>,
    /// The sizes of the store and of the trail when the search began.
    cells: u32,
    trail: u32,
    vals: u32,
    /// The next move is to take the next alternative of the newest choice point.
    backtrack: bool,
    /// The steps taken and not yet paid for by the copy of a part handed over ([`Search::split`]).
    credit: u64,
    /// The sub-searches in progress, the innermost last: each one's mark is newer than the
    /// marks of those before it.
    subs: Vec<Sub>,
    /// The search gives back what it cannot reach when it is larger than `limit`
    /// ([`Search::size`]), which is never less than `least`.
    limit: usize,
    least: usize,
    /// By how many times what the last collection left the search may grow until the next.
    patience: usize,
}

/// The lists of a search, which its worker keeps for the next one (`crate::lanes`).
#[derive(Default)]
pub struct Lists {
    konts: Vec<Kont>,
    choices: VecDeque<Choice>,
}

impl Lists {
    /// Empties them. Whether they are small enough to be kept: a search without choice points
    /// makes a continuation for each call until the next collection.
    pub fn clear(&mut self) -> bool {
        self.konts.clear();
        self.choices.clear();
        self.konts.capacity() <= 1 << 15 && self.choices.capacity() <= 1 << 10
    }
}

/// The constructor of a term whose bindings are followed; [`NO_CTOR`] if it is unbound.
#[inline(always)]
fn ctor_of(code: &Code, store: &Store, t: Cell) -> u32 {
    if t.is_code() {
        return code.heads[t.id() as usize].ctor;
    }
    ctor_of_value(store, t)
}

fn ctor_of_value(store: &Store, t: Cell) -> u32 {
    match t.see() {
        Content::Val(place) => match &store.vals[place as usize] {
            Term::Ctor(c, _) => c.idx,
            _ => NO_CTOR,
        },
        _ => NO_CTOR,
    }
}

/// The list of the clauses that may match a call with these arguments by the parameter that most
/// guards look at.
#[inline(always)]
fn clauses_for(code: &Code, store: &Store, entry: &Entry, args: &[Cell]) -> u32 {
    if entry.switch == NONE {
        return entry.all;
    }
    match ctor_of(code, store, args[entry.switch as usize]) {
        ctor if ctor < entry.ctors => code.by[(entry.by + ctor) as usize],
        NO_CTOR => entry.all,
        _ => entry.rest,
    }
}

/// The first place from this one on in a list of clauses whose clause may match, and the clause, or
/// [`NONE`] if there is none. A clause may not match if its guard names a constructor and the argument has
/// another one, or if its test fails. (The list has only clauses whose guard on the parameter of the switch holds.)
#[inline(always)]
fn next_clause(code: &Code, store: &Store, entry: &Entry, args: &[Cell], place: u32) -> (u32, u32) {
    if entry.more { next_fit(code, store, args, place) } else { (place, code.lists[place as usize]) }
}

fn next_fit(code: &Code, store: &Store, args: &[Cell], mut place: u32) -> (u32, u32) {
    loop {
        let clause = code.lists[place as usize];
        if clause == NONE {
            return (place, clause);
        }
        let ClauseCode { guard, test, .. } = &code.clauses[clause as usize];
        let fits = guard.is_none_or(|(at, wants)| {
            let ctor = ctor_of(code, store, args[at as usize]);
            ctor == wants || ctor == NO_CTOR
        });
        let side = |s: Side| match s {
            Side::Param(p) => args[p as usize],
            Side::Const(c) => c,
        };
        let holds = |t: &Test| {
            let (x, y) = (side(t.sides[0]), side(t.sides[1]));
            match x.ints(y) {
                Some((x, y)) => compare(t.op, x, y),
                // Of a variable, or of a term that would have to be put together, the clause itself decides.
                None => match (store.whole(code, x), store.whole(code, y)) {
                    (Some(x), Some(y)) => compare_values(t.op, x, y),
                    _ => true,
                },
            }
        };
        if fits && test.as_ref().is_none_or(holds) {
            return (place, clause);
        }
        place += 1;
    }
}

/// Whether the comparison holds.
#[inline(always)]
fn compare(op: IntOp, x: i64, y: i64) -> bool {
    match op {
        IntOp::Lt => x < y,
        IntOp::Le => x <= y,
        IntOp::Eq => x == y,
        IntOp::Ne => x != y,
        IntOp::Add | IntOp::Sub | IntOp::Mul => unreachable!("no comparison"),
    }
}

#[cold]
fn compare_values(op: IntOp, x: &Term, y: &Term) -> bool {
    match op {
        IntOp::Eq => x == y,
        IntOp::Ne => x != y,
        IntOp::Lt => canon_cmp(x, y).is_lt(),
        IntOp::Le => canon_cmp(x, y).is_le(),
        IntOp::Add | IntOp::Sub | IntOp::Mul => unreachable!("no comparison"),
    }
}

/// The sum, the difference or the product of two small integers, if it is one as well.
#[inline(always)]
fn compute(op: IntOp, x: i64, y: i64) -> Option<Cell> {
    match op {
        IntOp::Add => Cell::int(x + y),
        IntOp::Sub => Cell::int(x - y),
        IntOp::Mul => x.checked_mul(y).and_then(Cell::int),
        IntOp::Lt | IntOp::Le | IntOp::Eq | IntOp::Ne => unreachable!("no value"),
    }
}

/// S-BUILTIN for a functional built-in or a test, which has at most one completion: whether it has
/// one and its equation holds. A call whose `+` positions are not ground is not realized and has
/// none, which a well-moded program never makes. The value goes to `out`, or is unified with the last
/// argument.
fn completes(
    code: &Code,
    store: &mut Store,
    b: &Builtin,
    (args, out): (&[Arg], Option<Dst>),
    regs: &mut [Cell],
    base: u32,
) -> bool {
    // Arithmetic and comparisons of small integers, and comparisons of values that need not be
    // put together: no term is made.
    if let [x, y, last @ ..] = args {
        let (x, y) = (store.read(code, *x, regs, base), store.read(code, *y, regs, base));
        let ints = x.ints(y).or_else(|| store.int(code, x).zip(store.int(code, y)));
        if let Some((n, m)) = ints {
            match (b.small(n, m), out, last) {
                (Some(Small::None), ..) => return false,
                (Some(Small::Holds), ..) => return true,
                (Some(Small::One(v)), Some(to), _) => {
                    let v = store.integer(v);
                    store.put(to, v, regs, base);
                    return true;
                }
                (Some(Small::One(v)), None, [last]) => {
                    let last = store.read(code, *last, regs, base);
                    return store.unify_int(code, last, v);
                }
                _ => {}
            }
        } else if let (Some(v), Some(w)) = (store.whole(code, x), store.whole(code, y)) {
            if let Some(holds) = b.compare(v, w) {
                return holds;
            }
        }
    }
    // The `+` positions come first in every row of the table but that of `member`.
    const EMPTY: Term = Term::Int(Integer::ZERO);
    let mut inputs = [EMPTY; 3];
    let n = b.params.iter().filter(|(m, _)| *m == Mode::In).count();
    for (v, a) in inputs.iter_mut().zip(&args[..n]) {
        match store.resolve(code, store.read(code, *a, regs, base)) {
            Some(t) => *v = t,
            None => return false,
        }
    }
    match (b.complete(&inputs[..n]), out, &args[n..]) {
        (Ok(Completions::Holds), ..) => true,
        (Ok(Completions::One(v)), Some(to), _) => {
            let v = store.value(v);
            store.put(to, v, regs, base);
            true
        }
        (Ok(Completions::One(v)), None, [last]) => {
            let last = store.read(code, *last, regs, base);
            store.unify_value(code, last, &v)
        }
        _ => false,
    }
}

/// The same for [`Op::Change`]. `spent`: the arguments of which nothing reads the value any more, a bit for each, if it stands
/// at the place `floor` of the table or above.
fn changes(
    code: &Code,
    store: &mut Store,
    b: &Builtin,
    (args, out): (&[Arg], Option<Dst>),
    (spent, floor): (u8, u32),
    regs: &mut [Cell],
    base: u32,
) -> bool {
    // One of them is the element or the other set, and the last argument may be the value.
    let [x, y, last @ ..] = args else { return false };
    let read = |a: &Arg| store.resolve(code, store.read(code, *a, regs, base));
    let (Some(first), Some(second)) = (read(x), read(y)) else { return false };
    let mut inputs = [first, second];
    // The store lets go of what nothing reads any more, once both inputs are there.
    for (_, a) in [x, y].into_iter().enumerate().filter(|(i, _)| spent >> i & 1 == 1) {
        if let Content::Val(place) = store.read(code, *a, regs, base).see() {
            if place >= floor {
                store.vals[place as usize] = Term::Int(Integer::ZERO);
            }
        }
    }
    let Ok(Completions::One(v)) = b.complete_with(&mut inputs) else { return false };
    match (out, last) {
        (Some(to), _) => {
            let v = store.value(v);
            store.put(to, v, regs, base);
            true
        }
        (None, [last]) => {
            let last = store.read(code, *last, regs, base);
            store.unify_value(code, last, &v)
        }
        _ => false,
    }
}

/// The answer to a query that is one functional built-in or test, without a search: whether it holds, its
/// value then bound for good. `None` for any other query, and where a failing equation could leave
/// a part of a term bound: that is for a search, which takes bindings back. `unread` says which of some arguments stand at
/// places that nothing reads after the query; it is asked only about sets that the query changes.
pub fn at_once(
    code: &Code,
    store: &mut Store,
    query: GoalId,
    base: u32,
    unread: impl FnOnce(&Store, &[Arg], u8) -> u8,
) -> Option<bool> {
    let holds = match code.op(code.goal(query).at) {
        Op::Compare(op, [x, y], b) => {
            match store.read(code, *x, &[], base).ints(store.read(code, *y, &[], base)) {
                Some((x, y)) => compare(*op, x, y),
                None => completes(code, store, b, (&[*x, *y], None), &mut [], base),
            }
        }
        Op::Builtin(b, args, None) => {
            let last = store.read(code, *args.last()?, &[], base);
            if b.kind == Kind::Functional && matches!(last.see(), Content::Code(..)) {
                return None;
            }
            completes(code, store, b, (args, None), &mut [], base)
        }
        op @ Op::Change(_, _, None, _) => change_at_once(code, store, op, base, unread)?,
        _ => return None,
    };
    count_calls(1);
    Some(holds)
}

/// [`at_once`] for a set that is made of another one: apart, so that all other queries do not pay for it.
#[cold]
#[inline(never)]
fn change_at_once(
    code: &Code,
    store: &mut Store,
    op: &Op,
    base: u32,
    unread: impl FnOnce(&Store, &[Arg], u8) -> u8,
) -> Option<bool> {
    let Op::Change(b, args, _, spent) = op else { return None };
    let last = store.read(code, *args.last()?, &[], base);
    if matches!(last.see(), Content::Code(..)) {
        return None;
    }
    // If the value is there already the query may fail, and the message about that shows the set as it is.
    let spent = if store.whole(code, last).is_none() { unread(store, args, *spent) } else { 0 };
    Some(changes(code, store, b, (args, None), (spent, 0), &mut [], base))
}

/// The elements of the set value that the term denotes, if it denotes one.
fn elements(code: &Code, store: &Store, set: Cell) -> Option<Elems> {
    match store.whole(code, set)? {
        Term::Set(elems) => Some(elems.clone()),
        _ => None,
    }
}

/// A new frame of so many unbound cells.
#[inline(always)]
fn frame(store: &mut Store, slots: u32) -> u32 {
    const FEW: usize = 4;
    let base = store.cells.len();
    let end = base + slots as usize;
    if store.cells.capacity() - base < (slots as usize).max(FEW) {
        store.widen((slots as usize).max(FEW));
    }
    if slots as usize <= FEW {
        // Most frames are small: this takes a few instructions, and filling any number a call.
        store.cells.extend_from_slice(&[Cell::UNBOUND; FEW]);
        store.cells.truncate(end);
    } else {
        store.cells.resize(end, Cell::UNBOUND);
    }
    base as u32
}

/// A frame of its own for the arguments of a call that has to wait.
fn kept(store: &mut Store, args: &[Cell]) -> u32 {
    let base = store.cells.len() as u32;
    if store.cells.capacity() - store.cells.len() < args.len() {
        store.widen(args.len());
    }
    store.cells.extend_from_slice(args);
    base
}

/// Gives back the room of a vector that has far more than the search may use before the next
/// collection.
fn trim<T>(v: &mut Vec<T>, limit: usize) {
    if v.capacity() / 2 > limit {
        v.shrink_to(limit);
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
    /// `collect` is [`Config::collect`](crate::Config::collect).
    pub fn start(code: &Code, store: &mut Store, query: GoalId, base: u32, collect: Option<usize>) -> Search {
        let cells = store.cells.len() as u32;
        let trail = store.trail.len() as u32;
        let vals = store.vals.len() as u32;
        // Every binding of a variable of the task is undone when the search backtracks.
        store.trail_limit = cells;
        let Lists { konts, choices } = lanes::lists();
        // A cell is smaller than the resources that `collect` counts.
        let least = collect.map_or(usize::MAX, |n| n.saturating_mul(4));
        Search {
            at: code.goal(query).at,
            base,
            kont: NO_KONT,
            konts,
            choices,
            cells,
            trail,
            vals,
            backtrack: false,
            credit: 0,
            subs: Vec::new(),
            limit: least,
            least,
            patience: GROWTH,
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

    /// The first place of the table of values that no choice point can return to: backtracking cuts the table back at
    /// least to here.
    fn floor(&self) -> u32 {
        self.choices.back().map_or(self.vals, |c| c.vals)
    }

    /// [`Op::Change`]: a set that is made of another one. Not a part of the loop in [`Search::go`]: with it there, programs
    /// without sets took up to 5 % more instructions.
    #[cold]
    #[inline(never)]
    fn change(&self, code: &Code, store: &mut Store, op: &Op, regs: &mut [Cell], base: u32) -> bool {
        let Op::Change(b, args, out, spent) = op else { unreachable!("asked for a change only") };
        changes(code, store, b, (args, *out), (*spent, self.floor()), regs, base)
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

    /// Returns to the newest choice point and takes its next alternative, with the arguments of its call in
    /// `regs`. `false` if there is none: the search is exhausted, and the store is as it was before the
    /// search.
    fn retry(&mut self, code: &Code, store: &mut Store, regs: &mut [Cell]) -> bool {
        loop {
            let Some(top) = self.choices.back().copied() else {
                store.undo_to(self.trail as usize);
                store.cells.truncate(self.cells as usize);
                store.vals.truncate(self.vals as usize);
                return false;
            };
            store.undo_to(top.trail as usize);
            store.cells.truncate(top.cells as usize);
            store.vals.truncate(top.vals as usize);
            self.konts.truncate(top.konts as usize);
            store.trail_limit = top.cells;
            self.kont = top.kont;
            let first = top.next as usize;
            match code.op(top.at) {
                Op::Last(CallCode { callee: Callee::Pred(p), entry, args, .. }) => {
                    match &code.pred(*p).body {
                        PredBody::Clauses => {
                            for (to, a) in regs.iter_mut().zip(args) {
                                *to = store.read(code, *a, &[], top.base);
                            }
                            // The clause was found to match when the choice point was made, or left here;
                            // the choice point ends when no one after it may.
                            let clause = &code.clauses[code.lists[first] as usize];
                            let entry = &code.entries[*entry as usize];
                            let (after, more) = next_clause(code, store, entry, regs, top.next + 1);
                            if more != NONE {
                                self.taken(store, after, false);
                            } else {
                                self.pop_choice(store);
                                // The arguments are in registers now. (A part that was handed over begins with them:
                                // they are among the cells below its own, which stay.)
                                let end = top.base.wrapping_add(args.len() as u32);
                                if end == top.cells && top.base >= self.cells {
                                    store.cells.truncate(top.base as usize);
                                }
                            }
                            (self.at, self.base) = (clause.at, frame(store, clause.slots));
                        }
                        PredBody::Rows(rows) => {
                            // The rows that match, in canonical order: one branch each.
                            let mark = store.trail.len();
                            let mut i = first;
                            let kept = rows.as_rows();
                            while i < rows.len() {
                                let mut cells = (0..).map(|w| Cell::to(top.base.wrapping_add(w)));
                                let same = match kept {
                                    Some(kept) => {
                                        cells.zip(&kept[i]).all(|(a, v)| store.unify_value(code, a, v))
                                    }
                                    None => rows.cells(i).all(|v| {
                                        cells.next().is_some_and(|a| store.unify_value(code, a, &v))
                                    }),
                                };
                                if same {
                                    break;
                                }
                                store.undo_to(mark);
                                store.vals.truncate(top.vals as usize);
                                i += 1;
                            }
                            if i >= rows.len() {
                                self.pop_choice(store);
                                continue;
                            }
                            self.taken(store, (i + 1) as u32, i + 1 == rows.len());
                            self.at = RETURN;
                        }
                    }
                }
                Op::Last(CallCode { callee: Callee::Builtin(_), .. }) => {
                    // S-BUILTIN for a built-in with several completions (`member` is the only one): one
                    // branch per completion, in ascending canonical order. They are the elements of the
                    // set, which every return to the choice point looks at where they are.
                    let (out, set) = (Cell::to(top.base), Cell::to(top.base.wrapping_add(1)));
                    let elements = elements(code, store, set).unwrap_or_default();
                    let mark = store.trail.len();
                    let mut i = first;
                    while let Some(element) = elements.get(i) {
                        if store.unify_value(code, out, element) {
                            break;
                        }
                        store.undo_to(mark);
                        store.vals.truncate(top.vals as usize);
                        i += 1;
                    }
                    if i >= elements.len() {
                        self.pop_choice(store);
                        continue;
                    }
                    self.taken(store, (i + 1) as u32, i + 1 == elements.len());
                    self.at = RETURN;
                }
                // The mark of a sub-search: it is exhausted, and its bindings are undone.
                Op::Not(_) => {
                    // S-NOT: the search of the negated call found no answer, so the call
                    // holds and the branch goes on.
                    debug_assert_eq!(self.subs.last().map(|s| s.at as usize + 1), Some(self.choices.len()));
                    self.pop_choice(store);
                    self.subs.pop();
                    (self.at, self.base) = (top.at + 1, top.base);
                }
                Op::Agg(agg) => {
                    // S-AGG: the value over the set of the tuples found, equated with the
                    // destination; without a value, or if the equation fails, the branch
                    // fails.
                    debug_assert_eq!(self.subs.last().map(|s| s.at as usize + 1), Some(self.choices.len()));
                    self.pop_choice(store);
                    let mut tuples = self.subs.pop().map(|sub| sub.tuples).unwrap_or_default();
                    tuples.sort_by(|a, b| tuple_cmp(a, b));
                    tuples.dedup_by(|a, b| tuple_cmp(a, b).is_eq());
                    let dest = store.read(code, agg.dest, &[], top.base);
                    match agg.kind.apply(agg.ty.as_ref(), &tuples) {
                        Ok(Some(v)) if store.unify_value(code, dest, &v) => {
                            (self.at, self.base) = (top.at + 1, top.base);
                        }
                        _ => continue,
                    }
                }
                _ => unreachable!("a choice point is a call"),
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
        // A small `least` is there for the tests, which want a collection at every chance.
        let look = self.least.clamp(1, LOOK) as u32;
        let found = loop {
            if self.size(store) > self.limit {
                self.collect(code, store);
            }
            let given = look.min(*budget);
            let mut left = given;
            let found = self.steps(code, store, &mut left, &mut calls);
            *budget -= given - left;
            if found != Found::Paused || *budget == 0 {
                break found;
            }
        };
        self.credit += u64::from(before - *budget);
        count_calls(calls);
        found
    }

    /// The cells, trail entries, continuations and choice points of the search: what a collection
    /// looks at, at most.
    pub fn size(&self, store: &Store) -> usize {
        store.cells.len() - self.cells as usize + store.trail.len() - self.trail as usize + store.vals.len()
            - self.vals as usize
            + self.konts.len()
            + self.choices.len()
    }

    /// Gives back what the search cannot reach any more, if that looks worth the work, and says when
    /// to look again.
    #[cold]
    fn collect(&mut self, code: &Code, store: &mut Store) {
        if self.backtrack {
            // The next move returns to the newest choice point: what it gives up is not looked at.
            let Some(top) = self.choices.back() else { return };
            store.undo_to(top.trail as usize);
            store.cells.truncate(top.cells as usize);
            store.vals.truncate(top.vals as usize);
            self.konts.truncate(top.konts as usize);
        }
        let mut live = vec![false; self.konts.len()];
        let left = self.at_least(code, &mut live);
        let before = self.size(store);
        // `Some(0)` of the configuration, for the tests: always, and again at the next step.
        if self.least == 0 {
            self.give_back(code, store, &live);
        } else if 2 * left > before {
            // A recursion that has still to go on at every level, or a choice point at every step:
            // most of the search is needed.
            self.limit = before.saturating_mul(1 + GROWTH);
        } else {
            self.give_back(code, store, &live);
            let after = self.size(store);
            self.patience = if 2 * after > before { (2 * self.patience).min(PATIENCE) } else { GROWTH };
            self.limit = after.saturating_add(self.least.max(after.saturating_mul(self.patience)));
            trim(&mut store.cells, self.limit);
            trim(&mut store.trail, self.limit);
            trim(&mut store.vals, self.limit);
            trim(&mut self.konts, self.limit);
        }
    }

    /// Notes the continuations that the search can still reach, and returns a size that a
    /// collection will leave at least, without looking at a cell: these continuations and the
    /// choice points, and the cells of frames that the goals of one or of the other read.
    fn at_least(&self, code: &Code, live: &mut [bool]) -> usize {
        let mut konts = 0;
        // The cells of the continuations from this one on that were not reached before: each of them
        // belongs to another frame.
        let mut follow = |mut kont: u32| {
            let mut cells = 0;
            while kont != NO_KONT && !std::mem::replace(&mut live[kont as usize], true) {
                let k = self.konts[kont as usize];
                konts += 1;
                cells += code.op_slots[k.at as usize].cells(k.base, self.cells).len();
                kont = k.parent;
            }
            cells
        };
        let mut behind = if self.backtrack { 0 } else { follow(self.kont) };
        // Choice points may share a frame: one that lies after all before it does not.
        let (mut open, mut end) = (0, self.cells);
        for c in &self.choices {
            behind = behind.max(follow(c.kont));
            let cells = code.op_slots[c.at as usize].cells(c.base, end);
            open += cells.len();
            end = end.max(cells.end);
        }
        konts + self.choices.len() + behind.max(open)
    }

    /// Gives back the cells, the continuations and the trail entries that nothing the search will
    /// still do can reach (`frames`), and moves the others together, in their order. `live` are the
    /// continuations it can reach.
    fn give_back(&mut self, code: &Code, store: &mut Store, live: &[bool]) {
        // What the search starts from: the goal at hand, the continuations, the choice points, and
        // the variables of the task that it has bound.
        let mut reached = Reached::new(code, &store.cells, self.cells);
        if !self.backtrack {
            reached.body(self.at, self.base);
        }
        for (k, _) in self.konts.iter().zip(live).filter(|(_, live)| **live) {
            reached.body(k.at, k.base);
        }
        for c in &self.choices {
            reached.body(c.at, c.base);
        }
        // (A cell of the task that was only marked is bound to a term of the task.)
        let task = u64::from(self.cells);
        for entry in store.trail[self.trail as usize..].iter().filter(|e| **e < task) {
            reached.content(*entry as u32);
        }
        let places = reached.places();
        let base = |at: At, base: u32| places.base(code.op_slots[at as usize], base);

        // The continuations. One that is given back has the place of the next that is kept.
        let mut to = Vec::with_capacity(live.len() + 1);
        let mut kept = 0;
        let moved = |to: &[u32], kont: u32| if kont == NO_KONT { NO_KONT } else { to[kont as usize] };
        for (i, live) in live.iter().enumerate() {
            to.push(kept);
            if *live {
                let k = self.konts[i];
                // The one behind it is older, so its place is known.
                self.konts[kept as usize] =
                    Kont { at: k.at, base: base(k.at, k.base), parent: moved(&to, k.parent) };
                kept += 1;
            }
        }
        to.push(kept);
        self.konts.truncate(kept as usize);

        // The trail. The entries since a choice point are undone on the return to it or to an
        // older one, and both give the cells after it back: the entries are needed only for the
        // cells before it. Those before the first choice point are needed for the cells of the
        // task (`commit`, and `retry` when the search is exhausted).
        let mut kept = self.trail as usize;
        let mut from = kept;
        let mut keep = |store: &mut Store, until: usize, cells: u32| {
            for at in from..until {
                let entry = store.trail[at];
                let cell = (entry & !MARK) as u32;
                if cell < cells && places.is_read(cell) {
                    store.trail[kept] = entry & MARK | u64::from(places.of(cell));
                    kept += 1;
                }
            }
            from = until;
            kept
        };
        let mut before = self.cells;
        for c in &mut self.choices {
            c.trail = keep(store, c.trail as usize, before) as u32;
            before = c.cells;
            c.base = base(c.at, c.base);
            c.kont = moved(&to, c.kont);
            c.cells = places.of(c.cells);
            c.konts = to[c.konts as usize];
        }
        let end = store.trail.len();
        let kept = keep(store, end, before);
        store.trail.truncate(kept);

        // The cells of the task that refer to cells of the search, then those of the search.
        for entry in store.trail[self.trail as usize..].iter().filter(|e| **e < task) {
            let cell = &mut store.cells[*entry as usize];
            *cell = places.moved(code, *cell);
        }
        places.slide(code, &mut store.cells);
        self.give_back_values(store);
        store.trail_limit = self.choices.back().map_or(self.cells, |c| c.cells);
        if !self.backtrack {
            self.base = base(self.at, self.base);
            self.kont = moved(&to, self.kont);
        }
    }

    /// Gives back the values made since the search began that no cell names any more, and moves the others
    /// together, in their order.
    fn give_back_values(&mut self, store: &mut Store) {
        let from = self.vals as usize;
        if store.vals.len() == from {
            return;
        }
        // The cells of the search, and those of the task that it has bound.
        let task = u64::from(self.cells);
        let bound = store.trail[self.trail as usize..].iter().filter(|e| **e < task).map(|e| *e as usize);
        let cells: Vec<usize> = bound.chain(self.cells as usize..store.cells.len()).collect();
        // Where each value goes: how many before it are kept.
        let mut to = vec![0u32; store.vals.len() - from + 1];
        for cell in &cells {
            if let Content::Val(place) = store.cells[*cell].see() {
                if let Some(i) = (place as usize).checked_sub(from) {
                    to[i + 1] = 1;
                }
            }
        }
        let mut i = 0;
        store.vals.retain(|_| {
            i += 1;
            i <= from || to[i - from] == 1
        });
        let mut kept = 0;
        for n in &mut to {
            kept += *n;
            *n = kept;
        }
        for cell in cells {
            if let Content::Val(place) = store.cells[cell].see() {
                if let Some(i) = (place as usize).checked_sub(from) {
                    store.cells[cell] = Cell::val(self.vals + to[i]);
                }
            }
        }
        for c in &mut self.choices {
            c.vals = self.vals + to[c.vals as usize - from];
        }
    }

    /// Takes steps, a call or a return to a choice point each, until the budget is used up.
    fn steps(&mut self, code: &Code, store: &mut Store, budget: &mut u32, calls: &mut u64) -> Found {
        if *budget == 0 {
            return Found::Paused;
        }
        // The registers mean nothing between two turns, so they are on the stack of the worker. In the search, on the heap, those of
        // two workers would share a line of the cache, which both write at every step.
        const FEW: usize = 32;
        let n = code.registers as usize;
        let (mut few, mut many);
        let regs: &mut [Cell] = if n <= FEW {
            few = [Cell::UNBOUND; FEW];
            &mut few[..n]
        } else {
            many = vec![Cell::UNBOUND; n];
            &mut many
        };
        // A step is a call or a return to a choice point. So the steps are counted here as calls, before and not after, since
        // `go` takes off the returns.
        *calls += u64::from(*budget);
        let found = self.go(code, store, regs, budget, calls);
        *calls -= u64::from(*budget);
        found
    }

    fn go(
        &mut self,
        code: &Code,
        store: &mut Store,
        regs: &mut [Cell],
        budget: &mut u32,
        calls: &mut u64,
    ) -> Found {
        loop {
            if self.backtrack {
                if *budget == 0 {
                    return Found::Paused;
                }
                *budget -= 1;
                *calls -= 1;
                if !self.retry(code, store, regs) {
                    return Found::Exhausted;
                }
            }
            let (mut at, mut base) = (self.at, self.base);
            // Until an equation, a test or a call fails.
            loop {
                let op = code.op(at);
                at += 1;
                // What a call calls, once its continuation is noted.
                let call = match op {
                    Op::Take { from, ctor, parts } => {
                        let x = store.read(code, *from, regs, base);
                        if store.take(code, x, *ctor, parts, regs, base) {
                            continue;
                        }
                        break;
                    }
                    Op::Match { of, term, ctor, parts, check, ground } => {
                        let x = store.read(code, *of, regs, base);
                        let m = Pattern { term: *term, ctor: *ctor, parts, check: *check, ground: *ground };
                        if store.meet(code, x, m, regs, base) {
                            continue;
                        }
                        break;
                    }
                    Op::Last(call) => call,
                    Op::Call(call) => {
                        self.push_kont(at, base);
                        call
                    }
                    Op::Early { of, term, open } => {
                        let x = store.read(code, *of, regs, base);
                        let apart = |a: &Arg| {
                            let a = store.read(code, *a, regs, base);
                            a.is_ref() && a != x
                        };
                        if x.is_ref() && open.iter().all(apart) {
                            store.bind(x.high(), Cell::code(*term, base));
                        } else {
                            at += 1;
                        }
                        continue;
                    }
                    Op::Done => {
                        if self.kont == NO_KONT {
                            self.backtrack = true;
                            return Found::Answer;
                        }
                        let k = self.konts[self.kont as usize];
                        // It goes if it is the newest and no choice point returns to it.
                        let older = self.choices.back().map_or(0, |c| c.konts as usize);
                        if self.kont as usize + 1 == self.konts.len() && older < self.konts.len() {
                            self.konts.pop();
                        }
                        (at, base, self.kont) = (k.at, k.base, k.parent);
                        continue;
                    }
                    Op::Compare(op, [x, y], b) => {
                        *calls += 1;
                        let sides = store.read(code, *x, regs, base).ints(store.read(code, *y, regs, base));
                        let holds = match sides {
                            Some((x, y)) => compare(*op, x, y),
                            None => completes(code, store, b, (&[*x, *y], None), regs, base),
                        };
                        if holds {
                            continue;
                        }
                        break;
                    }
                    Op::Compute(op, [x, y], to, b) => {
                        *calls += 1;
                        let sides = store.read(code, *x, regs, base).ints(store.read(code, *y, regs, base));
                        if let Some(v) = sides.and_then(|(x, y)| compute(*op, x, y)) {
                            store.put(*to, v, regs, base);
                            continue;
                        }
                        if completes(code, store, b, (&[*x, *y], Some(*to)), regs, base) {
                            continue;
                        }
                        break;
                    }
                    Op::Builtin(b, args, out) => {
                        // A functional built-in or a test: at most one completion, so no choice
                        // point. Its equations are made at once; if there is no completion, or
                        // an equation fails, the search backtracks (S-BUILTIN, §5).
                        *calls += 1;
                        if completes(code, store, b, (args, *out), regs, base) {
                            continue;
                        }
                        break;
                    }
                    Op::Change(..) => {
                        *calls += 1;
                        if self.change(code, store, op, regs, base) {
                            continue;
                        }
                        break;
                    }
                    Op::Keep(reg, slot) => {
                        store.put(Dst::Slot(*slot), regs[*reg as usize], regs, base);
                        continue;
                    }
                    Op::Move(to, from) => {
                        let content = store.read(code, *from, regs, base);
                        store.put(*to, content, regs, base);
                        continue;
                    }
                    Op::Unify(a, b) => {
                        let (a, b) = (store.read(code, *a, regs, base), store.read(code, *b, regs, base));
                        if store.unify_read(code, a, b) {
                            continue;
                        }
                        break;
                    }
                    // S-NOT and S-AGG: the search of the call, above its mark.
                    Op::Not(_) | Op::Agg(_) => {
                        let call = match op {
                            Op::Agg(agg) => &agg.atom,
                            Op::Not(call) => call,
                            _ => unreachable!("one of the two"),
                        };
                        self.open_sub(store, at - 1, base);
                        if let Callee::Builtin(b) = call.callee {
                            if b.kind != Kind::Several {
                                *calls += 1;
                                if completes(code, store, b, (&call.args, None), regs, base) {
                                    self.answered(code, store);
                                }
                                break;
                            }
                        }
                        self.push_kont(ANSWERED, base);
                        call
                    }
                    Op::Answered => {
                        self.answered(code, store);
                        break;
                    }
                };
                // S-CALL, and S-BUILTIN for `member`. The arguments that are not in their registers yet. Those that the
                // modes say are ground are marked, so that no occurs check looks inside them.
                for put in &call.puts {
                    let content = store.read(code, put.from, regs, base);
                    regs[put.to as usize] = if put.ground { content.grounded() } else { content };
                }
                let entry = &code.entries[call.entry as usize];
                if *budget == 0 {
                    (self.at, self.base) = (entry.enter, kept(store, &regs[..entry.arity as usize]));
                    return Found::Paused;
                }
                *budget -= 1;
                if entry.switch == ROWS {
                    // A table or `member`: every return to the choice point takes the next row or element.
                    let args = kept(store, &regs[..entry.arity as usize]);
                    self.push_choice(store, entry.enter, args, 0);
                    break;
                }
                if entry.switch != NONE {
                    let ctor = ctor_of(code, store, regs[entry.switch as usize]);
                    if let Some(one) = entry.alone.iter().find(|one| one.ctor == ctor) {
                        (at, base) = (one.at, frame(store, one.slots));
                        continue;
                    }
                }
                let list = clauses_for(code, store, entry, regs);
                let mut clause = code.lists[list as usize];
                // A choice point only if more than one clause may match. One alone finds out by itself.
                if clause != NONE && code.lists[list as usize + 1] != NONE {
                    let place;
                    (place, clause) = next_clause(code, store, entry, regs, list);
                    if clause != NONE {
                        let (after, more) = next_clause(code, store, entry, regs, place + 1);
                        if more != NONE {
                            let args = kept(store, &regs[..entry.arity as usize]);
                            self.push_choice(store, entry.enter, args, after);
                        }
                    }
                }
                if clause == NONE {
                    break;
                }
                // A fresh variant of the clause is a new frame.
                let clause = &code.clauses[clause as usize];
                (at, base) = (clause.at, frame(store, clause.slots));
            }
            self.backtrack = true;
        }
    }

    /// The search goes on at `at` in the frame at `base` when the call that comes now has succeeded.
    #[inline]
    fn push_kont(&mut self, at: At, base: u32) {
        self.konts.push(Kont { at, base, parent: self.kont });
        self.kont = (self.konts.len() - 1) as u32;
    }

    /// A choice point for the operation at `at` in the frame at `base`, with the state to return to and
    /// the alternative to take then.
    fn push_choice(&mut self, store: &mut Store, at: At, base: u32, next: u32) {
        let cells = store.cells.len() as u32;
        self.choices.push_back(Choice {
            at,
            base,
            kont: self.kont,
            next,
            trail: store.trail.len() as u32,
            cells,
            konts: self.konts.len() as u32,
            vals: store.vals.len() as u32,
        });
        store.trail_limit = cells;
    }

    /// Opens the sub-search of the negated call or the aggregate at `at`: its mark is a
    /// choice point with no alternative, which backtracking reaches when the sub-search is
    /// exhausted (`retry`).
    fn open_sub(&mut self, store: &mut Store, at: At, base: u32) {
        self.subs.push(Sub { at: self.choices.len() as u32, tuples: Vec::new() });
        self.push_choice(store, at, base, 0);
    }

    /// An answer of the innermost sub-search.
    fn answered(&mut self, code: &Code, store: &mut Store) {
        let Some(sub) = self.subs.last_mut() else {
            unreachable!("`Answered` ends a sub-search only");
        };
        let mark = self.choices[sub.at as usize];
        match code.op(mark.at) {
            Op::Agg(agg) => {
                // The values of the tuple, read in the frame of the aggregate's clause. They
                // are ground in a well-moded program (spec/ERRATA.md, E2); a tuple that is
                // not is no answer, as an unrealized call of a built-in is none.
                let tuple: Option<Vec<Term>> = agg
                    .tuple
                    .iter()
                    .map(|slot| store.resolve(code, Cell::to(mark.base.wrapping_add(*slot))))
                    .collect();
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
        let detached = store.detach_since(code, self.cells, self.trail, self.vals);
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
            + u64::from(oldest.konts)
            + u64::from(oldest.vals);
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
        let vals = store.vals[..choice.vals as usize].to_vec();
        // Another worker writes these lists while this one goes on beside them: with room to spare, what the two write is not in the
        // same line of the cache.
        let mut konts = Vec::with_capacity((choice.konts as usize).max(64));
        konts.extend_from_slice(&self.konts[..choice.konts as usize]);
        let mut choices = VecDeque::with_capacity(16);
        choices.push_back(Choice { trail: 0, ..choice });
        let copy = Store::with_cells(store.cells_at(choice.cells, choice.trail), vals, choice.cells);
        let search = Search {
            at: choice.at,
            base: choice.base,
            kont: choice.kont,
            konts,
            choices,
            cells: choice.cells,
            trail: 0,
            vals: choice.vals,
            backtrack: true,
            credit: 0,
            subs: Vec::new(),
            // The copy is the part's beginning: its cells stay where they are.
            limit: self.least.saturating_add(choice.konts as usize),
            least: self.least,
            patience: GROWTH,
        };
        Some((search, copy))
    }
}
