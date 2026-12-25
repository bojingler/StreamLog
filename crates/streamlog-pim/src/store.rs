//! The binding store of a task.
//!
//! The specification applies substitutions eagerly to the process of a task (§3.1). Here a
//! task keeps its code fixed and records bindings instead: every variable of every frame is
//! a cell, and a substitution is the content of the cells. Variables are local to a task,
//! so a store is never shared.
//!
//! A cell is bound to a term of the code together with the frame it is read in (structure
//! sharing), or to a ground value that arrived at run time. Search undoes bindings through
//! the trail.
//!
//! The base of a frame is a number modulo 2³²: a cell is the sum of base and slot, and a frame
//! that a search has moved to the beginning of the store, without the slots that nothing reads any
//! more, may have a base below zero (`frames`).
//!
//! The occurs check of unification (§1.7) is exact, but it does not look inside a term that
//! is known to be ground: a cell bound to such a term is marked (`Cell::Ground`). Without
//! the marks, a list built one cell at a time, as `app` builds its result, is walked to its
//! end at every cell, and the naive reverse costs a cube instead of a square. A mark is set
//! when a cell is bound to a term found ground, and then it goes with the binding; or later,
//! when a check finds a bound cell's term ground. The term may be ground only through
//! bindings that backtracking undoes, so the mark is undone with them: a cell created after
//! the newest choice point goes away itself, and the mark of an older one is recorded on the
//! trail like a binding (see `mark`).

use crate::code::{CTerm, Code, Part, Pattern, TermId};
use crate::lanes;
use std::collections::{HashMap, HashSet};
use std::hash::Hash;
use std::sync::Arc;
use streamlog_core::Term;

/// On the trail, the bit above every cell's number that tells the mark of a bound cell
/// ([`Cell::Ground`]) from a binding.
pub const MARK: u64 = 1 << 32;

#[derive(Clone, Debug)]
pub enum Cell {
    Unbound,
    /// Bound to another variable.
    Ref(u32),
    /// Bound to a term of the code, read in the frame at this base.
    Code(TermId, u32),
    /// Bound to a term of the code, read in the frame at this base, in which no variable is
    /// unbound: the occurs check does not look inside it.
    Ground(TermId, u32),
    /// Bound to an integer in the range of `i64`: a value like those below, which most counters and
    /// indices of a program are, without an allocation.
    Int(i64),
    /// Bound to a ground value.
    Val(Arc<Term>),
    /// A promise variable: the write capability of this future.
    Cap(u32),
}

/// A term at run time, before it is looked at.
#[derive(Clone, Debug)]
pub enum Tm {
    Code(TermId, u32),
    Cell(u32),
    Val(Arc<Term>),
}

/// What the occurs check found in a term.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Scan {
    /// The variable occurs in it.
    Occurs,
    /// The variable does not occur in it, but another unbound variable or a write
    /// capability does.
    Open,
    /// The term is ground.
    Ground,
}

/// A term at run time with its bindings followed: an unbound variable, a term of the code
/// that is not a slot, or a ground value.
#[derive(Clone, Debug)]
pub enum View {
    Var(u32),
    Code(TermId, u32),
    Int(i64),
    Val(Arc<Term>),
    Cap(u32),
}

/// The same as it stands in the store (`'s`) or the code (`'c`): nothing is copied or counted.
#[derive(Clone, Copy)]
enum Seen<'s, 'c> {
    Var(u32),
    Code(TermId, u32, &'c CTerm),
    Int(i64),
    Val(&'s Arc<Term>),
    Cap(u32),
}

/// The integer, if the term is one in the range of `i64`.
fn small(t: &Term) -> Option<i64> {
    match t {
        Term::Int(n) => n.small(),
        _ => None,
    }
}

impl Cell {
    /// The content of a cell bound to this value.
    pub fn of(v: Term) -> Cell {
        match small(&v) {
            Some(n) => Cell::Int(n),
            None => Cell::Val(Arc::new(v)),
        }
    }
}

/// Room for a frame of `slots` cells in a list that was used before, or in a new one if it is too
/// small, or much larger than needed: the task may wait with it for long, and there may be
/// a million like it.
pub fn room(cells: &mut Vec<Cell>, slots: u32) {
    let slots = slots as usize;
    debug_assert!(cells.is_empty());
    if cells.capacity() < slots || cells.capacity() > 2 * slots + 8 {
        *cells = Vec::with_capacity(slots);
    }
}

/// The room of so many cells is large: a worker keeps one such room for the next search that needs
/// it ([`lanes::keep_room`]).
pub const LARGE: usize = 1 << 10;

/// A room of a store is given to the worker when the store ends.
impl Drop for Store {
    fn drop(&mut self) {
        if self.cells.capacity() >= LARGE {
            lanes::keep_room(&mut self.cells);
        }
    }
}

#[derive(Clone, Debug, Default)]
pub struct Store {
    pub cells: Vec<Cell>,
    /// The cells bound since the choice points that may still need them unbound.
    pub trail: Vec<u64>,
    /// A binding of a cell below this index is recorded on the trail. Zero outside search.
    pub trail_limit: u32,
    /// The work stacks of `unify` and of the occurs check, empty between calls. They are
    /// kept so that a unification allocates nothing once they have grown: allocating and
    /// freeing them at every call took about 40 % of a worker's time under glibc.
    pairs: Vec<(Tm, Tm)>,
    steps: Vec<ScanStep>,
}

/// What a walk has gone into, so that it goes into nothing twice.
///
/// Cells share: `node(X, X)` with `X` bound to `node(Y, Y)`, and so on, is a term of a few
/// cells and, written out, of more nodes than anyone can visit. A walk that forgot where it had
/// been would take the time of the tree (and `resolve`, until 0.4.9, its memory too).
///
/// Without sharing a walk meets each term of each frame at most once, so it takes few steps for
/// every cell of the store. Only a walk that takes more begins to remember; all others pay for
/// a counter.
pub struct Met<K> {
    /// The steps left before it begins.
    free: usize,
    seen: Option<HashSet<K>>,
}

impl<K: Hash + Eq> Met<K> {
    pub fn new(free: usize) -> Met<K> {
        Met { free, seen: None }
    }

    /// Whether the walk has been here, as far as it remembers.
    pub fn again(&mut self, key: impl FnOnce() -> K) -> bool {
        if self.free > 0 {
            self.free -= 1;
            return false;
        }
        !self.seen.get_or_insert_default().insert(key())
    }
}

/// A step of the occurs check (`Store::scan`).
#[derive(Clone, Debug)]
enum ScanStep {
    Term(TermId, u32),
    /// The term under the bound cell has been looked at; it is ground if no unbound
    /// variable or write capability was found since `open` was this count.
    Close {
        cell: u32,
        id: TermId,
        base: u32,
        open: usize,
    },
}

/// Takes back what an entry of the trail records: a binding, or the mark of a bound cell. A cell
/// beyond the end is one that the caller's copy does not have.
fn undo(cells: &mut [Cell], entry: u64) {
    let Some(cell) = cells.get_mut((entry & !MARK) as usize) else { return };
    if entry & MARK == 0 {
        *cell = Cell::Unbound;
    } else if let Cell::Ground(id, base) = *cell {
        *cell = Cell::Code(id, base);
    }
}

impl Store {
    /// Makes room for so many more cells.
    #[cold]
    pub fn widen(&mut self, slots: usize) {
        if self.cells.capacity() >= LARGE {
            lanes::take_room(&mut self.cells);
        }
        self.cells.reserve(slots);
    }

    /// A store of these cells, with an empty trail.
    pub fn with_cells(cells: Vec<Cell>, trail_limit: u32) -> Store {
        let mut store = Store::default();
        (store.cells, store.trail_limit) = (cells, trail_limit);
        store
    }

    /// Forgets everything in it.
    pub fn clear(&mut self) {
        self.cells.clear();
        self.trail.clear();
        self.trail_limit = 0;
    }

    /// Whether the room it takes is small.
    pub fn is_small(&self) -> bool {
        const FEW: usize = 64;
        let most = self.cells.capacity().max(self.trail.capacity());
        most.max(self.pairs.capacity()).max(self.steps.capacity()) <= FEW
    }

    /// A new frame of `n` unbound cells; returns its base.
    pub fn alloc(&mut self, n: u32) -> u32 {
        let base = self.cells.len() as u32;
        self.cells.resize(self.cells.len() + n as usize, Cell::Unbound);
        base
    }

    pub fn bind(&mut self, cell: u32, to: Cell) {
        if cell < self.trail_limit {
            self.trail.push(u64::from(cell));
        }
        self.cells[cell as usize] = to;
    }

    /// Unbinds the cells recorded on the trail above `len`, and takes back the marks recorded there.
    pub fn undo_to(&mut self, len: usize) {
        while self.trail.len() > len {
            let entry = self.trail.pop().expect("nonempty");
            undo(&mut self.cells, entry);
        }
    }

    /// The cells as they were at a choice point that had `cells` of them and a trail of length `trail`.
    pub fn cells_at(&self, cells: u32, trail: u32) -> Vec<Cell> {
        let mut then = self.cells[..cells as usize].to_vec();
        for entry in self.trail[trail as usize..].iter().rev() {
            undo(&mut then, *entry);
        }
        then
    }

    /// Makes the cells below `cells` that were bound since the trail had length `trail` independent
    /// of the cells above, and takes those bindings off the trail. Whether that was possible: not
    /// if a term leaves a variable of the cells above. Each content is a term equal to the one it
    /// replaces, so those that come later may read those that came before.
    pub fn detach_since(&mut self, code: &Code, cells: u32, trail: u32) -> bool {
        let mut all = true;
        for k in trail as usize..self.trail.len() {
            let entry = self.trail[k];
            if entry < u64::from(cells) {
                match self.detach(code, &Tm::Cell(entry as u32)) {
                    Some(content) => self.cells[entry as usize] = content,
                    None => all = false,
                }
            }
        }
        self.trail.truncate(trail as usize);
        all
    }

    /// Follows the bindings of a cell until it is an unbound variable or has a shape.
    #[inline]
    fn chase<'s, 'c>(&'s self, code: &'c Code, mut cell: u32) -> Seen<'s, 'c> {
        loop {
            match &self.cells[cell as usize] {
                Cell::Unbound => return Seen::Var(cell),
                Cell::Ref(next) => cell = *next,
                Cell::Code(id, base) | Cell::Ground(id, base) => match code.term(*id) {
                    CTerm::Slot(slot) => cell = base.wrapping_add(*slot),
                    t => return Seen::Code(*id, *base, t),
                },
                Cell::Int(n) => return Seen::Int(*n),
                Cell::Val(v) => return Seen::Val(v),
                Cell::Cap(f) => return Seen::Cap(*f),
            }
        }
    }

    /// The same for a term of the code.
    #[inline]
    fn look<'s, 'c>(&'s self, code: &'c Code, id: TermId, base: u32) -> Seen<'s, 'c> {
        match code.term(id) {
            CTerm::Slot(slot) => self.chase(code, base.wrapping_add(*slot)),
            t => Seen::Code(id, base, t),
        }
    }

    fn see<'s, 'c>(&'s self, code: &'c Code, t: &'s Tm) -> Seen<'s, 'c> {
        match t {
            Tm::Val(v) => Seen::Val(v),
            Tm::Cell(cell) => self.chase(code, *cell),
            Tm::Code(id, base) => self.look(code, *id, *base),
        }
    }

    /// Follows the bindings of a term until it is an unbound variable or has a shape.
    pub fn view(&self, code: &Code, t: &Tm) -> View {
        match self.see(code, t) {
            Seen::Var(cell) => View::Var(cell),
            Seen::Code(id, base, _) => View::Code(id, base),
            Seen::Int(n) => View::Int(n),
            Seen::Val(v) => View::Val(v.clone()),
            Seen::Cap(f) => View::Cap(f),
        }
    }

    /// The content for a cell that is to stand for the term: used to pass arguments.
    pub fn param(&self, code: &Code, t: &Tm) -> Cell {
        match t {
            Tm::Code(id, base) => self.arg(code, *id, *base),
            Tm::Cell(cell) => self.held(code, *cell).unwrap_or_else(Cell::Ref),
            Tm::Val(v) => Cell::Val(v.clone()),
        }
    }

    /// The same for a term of the code.
    #[inline]
    pub fn arg(&self, code: &Code, id: TermId, base: u32) -> Cell {
        self.content(code, id, base).unwrap_or_else(Cell::Ref)
    }

    /// The content for a cell that is to stand for the term of the code, or the unbound variable that
    /// the term is.
    #[inline]
    fn content(&self, code: &Code, id: TermId, base: u32) -> Result<Cell, u32> {
        match code.term(id) {
            CTerm::Slot(slot) => self.held(code, base.wrapping_add(*slot)),
            CTerm::Ground(t) => Ok(small(t).map_or(Cell::Ground(id, base), Cell::Int)),
            CTerm::Closed(..) => Ok(Cell::Ground(id, base)),
            CTerm::Ctor(..) => Ok(Cell::Code(id, base)),
        }
    }

    /// What the last cell holds to which the bindings of this one lead, or that cell if it is unbound.
    /// A mark ([`Cell::Ground`]) goes with it: what is ground now is ground as long as the binding
    /// made with this content stands, since that is newer than all the bindings the term relies on.
    #[inline]
    fn held(&self, code: &Code, mut cell: u32) -> Result<Cell, u32> {
        loop {
            match &self.cells[cell as usize] {
                Cell::Unbound => return Err(cell),
                Cell::Ref(next) => cell = *next,
                bound @ (Cell::Code(id, base) | Cell::Ground(id, base)) => match code.term(*id) {
                    CTerm::Slot(slot) => cell = base.wrapping_add(*slot),
                    _ => return Ok(bound.clone()),
                },
                bound => return Ok(bound.clone()),
            }
        }
    }

    /// The steps a walk over a term may take before it begins to remember where it has been
    /// (see [`Met`]).
    fn free_steps(&self) -> usize {
        1024 + 8 * self.cells.len()
    }

    // None of the walks over terms below recurses: a term may be deeper than the thread's
    // stack (a list of a million elements is a term a million deep), so each keeps its work
    // on a stack in the heap.

    /// The occurs check: whether the unbound variable `var` occurs in the term of the code,
    /// and if not, whether the term is ground. Marks the bound cells it finds ground where
    /// that is safe (see `mark`). The arguments are looked at from left to right, and the
    /// check stops at the first occurrence.
    fn scan(&mut self, code: &Code, var: u32, id: TermId, base: u32) -> Scan {
        // Most terms are seen through at one look.
        match self.content(code, id, base) {
            Ok(Cell::Ground(..) | Cell::Int(_) | Cell::Val(_)) => return Scan::Ground,
            Err(cell) => return if cell == var { Scan::Occurs } else { Scan::Open },
            Ok(_) => {}
        }
        let mut steps = std::mem::take(&mut self.steps);
        let found = self.scan_with(code, var, id, base, &mut steps);
        steps.clear();
        self.steps = steps;
        found
    }

    fn scan_with(&mut self, code: &Code, var: u32, id: TermId, base: u32, steps: &mut Vec<ScanStep>) -> Scan {
        let mut open = 0;
        // Terms below bound cells, and whether they were found ground, once the walk is long
        // (see `Met`; here the answer is needed again).
        let mut free = self.free_steps();
        let mut found: Option<HashMap<(TermId, u32), bool>> = None;
        steps.push(ScanStep::Term(id, base));
        while let Some(step) = steps.pop() {
            let (id, base) = match step {
                ScanStep::Term(id, base) => (id, base),
                ScanStep::Close { cell, id, base, open: before } => {
                    if open == before {
                        self.mark(cell, id, base);
                    }
                    if free == 0 {
                        found.get_or_insert_default().insert((id, base), open == before);
                    }
                    continue;
                }
            };
            match code.term(id) {
                CTerm::Ground(_) | CTerm::Closed(..) => {}
                CTerm::Ctor(_, args) => steps.extend(args.iter().rev().map(|a| ScanStep::Term(*a, base))),
                CTerm::Slot(slot) => {
                    let mut cell = base.wrapping_add(*slot);
                    loop {
                        match &self.cells[cell as usize] {
                            Cell::Unbound if cell == var => return Scan::Occurs,
                            Cell::Unbound | Cell::Cap(_) => {
                                open += 1;
                                break;
                            }
                            Cell::Ref(next) => cell = *next,
                            Cell::Ground(..) | Cell::Int(_) | Cell::Val(_) => break,
                            Cell::Code(id, base) => {
                                let (id, base) = (*id, *base);
                                free = free.saturating_sub(1);
                                match found.as_ref().and_then(|found| found.get(&(id, base))) {
                                    Some(true) => self.mark(cell, id, base),
                                    Some(false) => open += 1,
                                    None => {
                                        steps.push(ScanStep::Close { cell, id, base, open });
                                        steps.push(ScanStep::Term(id, base));
                                    }
                                }
                                break;
                            }
                        }
                    }
                }
            }
        }
        if open == 0 { Scan::Ground } else { Scan::Open }
    }

    /// Marks a bound cell whose term the occurs check found ground. The term may be ground only
    /// through bindings made since an older choice point. A cell created after the newest choice
    /// point (at or above `trail_limit`) is removed by backtracking to any choice point that
    /// exists now, and a choice point made later undoes only later bindings, so its mark needs no
    /// record. The mark of an older cell goes on the trail, above every binding it relies on, and
    /// is taken back before any of them. Without it, a search that walks a long list while an
    /// older alternative is open checks the rest of the list anew at every element, which costs
    /// the square of its length. A write capability is not a term (§1.3): the variable never
    /// occurs in it, and a term holding one is not marked.
    ///
    /// Marking such a term would change nothing, so no test can tell the two readings
    /// apart: a cell holding a capability becomes unbound again only when its binding is
    /// undone (`undo_to`, or the copy of the store in `Search::split`), the same undoing
    /// removes every mark made after that binding, and nothing but the occurs check reads a
    /// mark (`chase` reads a marked cell as a bound one). The plainer reading is kept.
    fn mark(&mut self, cell: u32, id: TermId, base: u32) {
        if cell < self.trail_limit {
            self.trail.push(u64::from(cell) | MARK);
        }
        self.cells[cell as usize] = Cell::Ground(id, base);
    }

    /// Unifies a term of the code with a ground value. `v` must not borrow from this store.
    pub fn unify_value(&mut self, code: &Code, id: TermId, base: u32, v: &Term) -> bool {
        // The stack holds parts of `v`, so it cannot be kept in the store; it allocates only
        // when a constructor is taken apart.
        let mut stack = Vec::new();
        let mut met = Met::new(self.free_steps());
        let mut next = Some((id, base, v));
        while let Some((id, base, v)) = next.take().or_else(|| stack.pop()) {
            match code.term(id) {
                CTerm::Ground(t) => {
                    if t != v {
                        return false;
                    }
                }
                CTerm::Slot(slot) => match self.chase(code, base.wrapping_add(*slot)) {
                    Seen::Var(cell) => {
                        self.bind(cell, small(v).map_or_else(|| Cell::Val(Arc::new(v.clone())), Cell::Int))
                    }
                    Seen::Code(id, base, _) => stack.push((id, base, v)),
                    Seen::Int(n) => {
                        if small(v) != Some(n) {
                            return false;
                        }
                    }
                    Seen::Val(w) => {
                        if **w != *v {
                            return false;
                        }
                    }
                    Seen::Cap(_) => return false,
                },
                CTerm::Ctor(c, args) | CTerm::Closed(c, args) => match v {
                    Term::Ctor(d, vs) if c == d && args.len() == vs.len() => {
                        if met.again(|| (id, base, vs.as_ptr() as usize)) {
                            continue;
                        }
                        stack.extend(args.iter().zip(vs).rev().map(|(a, w)| (*a, base, w)));
                    }
                    _ => return false,
                },
            }
        }
        true
    }

    /// Unifies a term of the code with an integer.
    pub fn unify_int(&mut self, code: &Code, id: TermId, base: u32, n: i64) -> bool {
        match self.look(code, id, base) {
            Seen::Var(cell) => {
                self.bind(cell, Cell::Int(n));
                true
            }
            Seen::Int(m) => m == n,
            Seen::Val(v) => small(v) == Some(n),
            Seen::Code(_, _, CTerm::Ground(t)) => small(t) == Some(n),
            Seen::Code(..) | Seen::Cap(_) => false,
        }
    }

    /// The integer that the term is, if it is one in the range of `i64`.
    #[inline]
    pub fn int(&self, code: &Code, id: TermId, base: u32) -> Option<i64> {
        match self.look(code, id, base) {
            Seen::Int(n) => Some(n),
            Seen::Val(v) => small(v),
            Seen::Code(_, _, CTerm::Ground(t)) => small(t),
            _ => None,
        }
    }

    /// The value that the term is, if it stands somewhere as a whole.
    pub fn whole<'a>(&'a self, code: &'a Code, id: TermId, base: u32) -> Option<&'a Term> {
        match self.look(code, id, base) {
            Seen::Val(v) => Some(v),
            Seen::Code(_, _, CTerm::Ground(t)) => Some(t),
            _ => None,
        }
    }

    /// The equation `a = b` of a goal read in the frame at `base`, with its pattern: the same as
    /// [`Store::unify`], which it leaves to it if the variable is not bound to a constructor of the
    /// code.
    pub fn take_apart(&mut self, code: &Code, pattern: &Pattern, a: TermId, b: TermId, base: u32) -> bool {
        let (from, args) = match self.chase(code, base.wrapping_add(pattern.slot)) {
            Seen::Var(var) => return self.put_together(code, var, pattern, base),
            // It was put together by this very term.
            Seen::Code(id, from, _) if id == pattern.term && from == base => return true,
            Seen::Code(_, from, CTerm::Ctor(c, args) | CTerm::Closed(c, args)) => {
                if *c != pattern.ctor || args.len() != pattern.parts.len() {
                    return false;
                }
                (from, args)
            }
            Seen::Code(_, _, CTerm::Ground(Term::Ctor(c, args))) if args.is_empty() => {
                return *c == pattern.ctor && pattern.parts.is_empty();
            }
            _ => return self.unify(code, &Tm::Code(a, base), &Tm::Code(b, base)),
        };
        for (part, arg) in pattern.parts.iter().zip(args) {
            let holds = match part {
                Part::First(slot) => self.first(code, base.wrapping_add(*slot), *arg, from),
                Part::Term(t) => self.unify(code, &Tm::Code(*t, base), &Tm::Code(*arg, from)),
            };
            if !holds {
                return false;
            }
        }
        true
    }

    /// Binds the unbound variable to the term of the pattern, unless it occurs in it. It does not in
    /// the variables that occur for the first time, which are unbound.
    fn put_together(&mut self, code: &Code, var: u32, pattern: &Pattern, base: u32) -> bool {
        let mut ground = true;
        for part in &pattern.parts {
            match part {
                Part::First(_) => ground = false,
                Part::Term(t) => match self.scan(code, var, *t, base) {
                    Scan::Occurs => return false,
                    Scan::Open => ground = false,
                    Scan::Ground => {}
                },
            }
        }
        let term = if ground { Cell::Ground(pattern.term, base) } else { Cell::Code(pattern.term, base) };
        self.bind(var, term);
        true
    }

    /// Unifies the unbound cell `cell`, to which nothing refers yet, with the term.
    fn first(&mut self, code: &Code, cell: u32, id: TermId, base: u32) -> bool {
        match self.content(code, id, base) {
            // A write capability is not a term (§1.3).
            Ok(Cell::Cap(_)) => return false,
            Ok(content) => self.bind(cell, content),
            // The younger variable points to the older one, as in `unify_step`.
            Err(var) if var < cell => self.bind(cell, Cell::Ref(var)),
            Err(var) => self.bind(var, Cell::Ref(cell)),
        }
        true
    }

    /// Most general unifier with occurs check (§1.7), recorded in the cells. The pairs of
    /// arguments are unified from left to right, depth first. On failure the bindings made
    /// so far stay; the caller undoes them through the trail or discards the task. Set
    /// values and names unify as atoms.
    pub fn unify(&mut self, code: &Code, a: &Tm, b: &Tm) -> bool {
        let mut stack = std::mem::take(&mut self.pairs);
        let unified = self.unify_with(code, a, b, &mut stack);
        stack.clear();
        self.pairs = stack;
        unified
    }

    fn unify_with(&mut self, code: &Code, a: &Tm, b: &Tm, stack: &mut Vec<(Tm, Tm)>) -> bool {
        let mut met = Met::new(self.free_steps());
        if !self.unify_step(code, a, b, stack, &mut met) {
            return false;
        }
        while let Some((a, b)) = stack.pop() {
            if !self.unify_step(code, &a, &b, stack, &mut met) {
                return false;
            }
        }
        true
    }

    /// Unifies two terms as far as it can without their arguments, and pushes the pairs of
    /// arguments still to be unified, the first on top. A pair met again adds nothing: its
    /// arguments are unified already, or are on the stack, and what is bound stays bound.
    fn unify_step(
        &mut self,
        code: &Code,
        a: &Tm,
        b: &Tm,
        stack: &mut Vec<(Tm, Tm)>,
        met: &mut Met<(TermId, u32, TermId, u32)>,
    ) -> bool {
        match (self.see(code, a), self.see(code, b)) {
            (Seen::Var(x), Seen::Var(y)) => {
                // The younger variable points to the older one, so that discarding the
                // younger frames never leaves a dangling reference.
                if x < y {
                    self.bind(y, Cell::Ref(x));
                } else if y < x {
                    self.bind(x, Cell::Ref(y));
                }
                true
            }
            (Seen::Var(x), Seen::Code(id, base, t)) | (Seen::Code(id, base, t), Seen::Var(x)) => {
                // A mark set with the binding is undone with it.
                let to = match t {
                    CTerm::Ground(_) | CTerm::Closed(..) => Cell::Ground(id, base),
                    _ => match self.scan(code, x, id, base) {
                        Scan::Occurs => return false,
                        Scan::Open => Cell::Code(id, base),
                        Scan::Ground => Cell::Ground(id, base),
                    },
                };
                self.bind(x, to);
                true
            }
            (Seen::Var(x), Seen::Int(n)) | (Seen::Int(n), Seen::Var(x)) => {
                self.bind(x, Cell::Int(n));
                true
            }
            (Seen::Var(x), Seen::Val(v)) | (Seen::Val(v), Seen::Var(x)) => {
                let v = v.clone();
                self.bind(x, Cell::Val(v));
                true
            }
            (Seen::Int(n), Seen::Int(m)) => n == m,
            (Seen::Int(n), Seen::Val(v)) | (Seen::Val(v), Seen::Int(n)) => small(v) == Some(n),
            (Seen::Code(_, _, t), Seen::Int(n)) | (Seen::Int(n), Seen::Code(_, _, t)) => {
                matches!(t, CTerm::Ground(t) if small(t) == Some(n))
            }
            (Seen::Val(v), Seen::Val(w)) => Arc::ptr_eq(v, w) || **v == **w,
            (Seen::Code(id, base, _), Seen::Val(v)) | (Seen::Val(v), Seen::Code(id, base, _)) => {
                let v = v.clone();
                self.unify_value(code, id, base, &v)
            }
            // The same term of the code read in the same frame: the same term, which unifies
            // with itself and binds nothing. Without this, the equation that repeats an output
            // pattern at the end of a body (`docs/syntax.md`, *Patterns and clause sets*)
            // walked the whole output built so far, and a list built by a recursive clause
            // cost a square of its length (the naive reverse a cube).
            (Seen::Code(i1, b1, _), Seen::Code(i2, b2, _)) if i1 == i2 && b1 == b2 => true,
            (Seen::Code(i1, b1, t), Seen::Code(i2, b2, u)) => match (t, u) {
                (CTerm::Ground(t), CTerm::Ground(u)) => t == u,
                (CTerm::Ground(t), _) => self.unify_value(code, i2, b2, t),
                (_, CTerm::Ground(u)) => self.unify_value(code, i1, b1, u),
                // The same closed term of the code, in whatever frame.
                (CTerm::Closed(..), CTerm::Closed(..)) if i1 == i2 => true,
                (CTerm::Ctor(c, xs) | CTerm::Closed(c, xs), CTerm::Ctor(d, ys) | CTerm::Closed(d, ys)) => {
                    if c != d || xs.len() != ys.len() {
                        return false;
                    }
                    if met.again(|| (i1, b1, i2, b2)) {
                        return true;
                    }
                    stack.extend(xs.iter().zip(ys).rev().map(|(x, y)| (Tm::Code(*x, b1), Tm::Code(*y, b2))));
                    true
                }
                // `look` never returns a slot.
                (CTerm::Slot(_), _) | (_, CTerm::Slot(_)) => false,
            },
            // A write capability is not a term (§1.3).
            (Seen::Cap(_), _) | (_, Seen::Cap(_)) => false,
        }
    }

    /// The same for a term of a few nodes, built without a work list; `Err` if it has more than
    /// `steps`, which also bounds the depth of the recursion.
    fn few(&self, code: &Code, t: Seen, steps: &mut u32) -> Result<Option<Term>, ()> {
        Ok(match t {
            Seen::Var(_) | Seen::Cap(_) => None,
            Seen::Int(n) => Some(Term::int(n)),
            Seen::Val(v) => Some((**v).clone()),
            Seen::Code(_, _, CTerm::Ground(t)) => Some(t.clone()),
            Seen::Code(_, _, CTerm::Slot(_)) => None,
            Seen::Code(_, base, CTerm::Ctor(c, args) | CTerm::Closed(c, args)) => {
                *steps = steps.checked_sub(args.len() as u32 + 1).ok_or(())?;
                let mut built = Vec::with_capacity(args.len());
                for a in args {
                    match self.few(code, self.look(code, *a, base), steps)? {
                        Some(v) => built.push(v),
                        None => return Ok(None),
                    }
                }
                Some(Term::Ctor(c.clone(), built.into()))
            }
        })
    }

    /// The term as a ground value, or `None` if a variable in it is unbound. Parts that the
    /// cells share are shared in the value.
    pub fn resolve(&self, code: &Code, t: &Tm) -> Option<Term> {
        enum Step<'a> {
            Visit(Tm),
            Build(&'a streamlog_core::Ctor, usize, (TermId, u32)),
        }
        // Most terms asked for are one value, or a constructor around a few.
        let mut steps = 32;
        if let Ok(v) = self.few(code, self.see(code, t), &mut steps) {
            return v;
        }
        // The values built of terms of the code, once the walk is long (see `Met`; here the
        // value is needed again).
        let mut free = self.free_steps();
        let mut known: Option<HashMap<(TermId, u32), Term>> = None;
        let mut steps = vec![Step::Visit(t.clone())];
        let mut built: Vec<Term> = Vec::new();
        while let Some(step) = steps.pop() {
            match step {
                Step::Visit(t) => match self.view(code, &t) {
                    View::Var(_) | View::Cap(_) => return None,
                    View::Int(n) => built.push(Term::int(n)),
                    View::Val(v) => built.push((*v).clone()),
                    View::Code(id, base) => match code.term(id) {
                        CTerm::Ground(t) => built.push(t.clone()),
                        CTerm::Ctor(c, args) | CTerm::Closed(c, args) => {
                            free = free.saturating_sub(1);
                            if let Some(v) = known.as_ref().and_then(|known| known.get(&(id, base))) {
                                built.push(v.clone());
                                continue;
                            }
                            steps.push(Step::Build(c, args.len(), (id, base)));
                            steps.extend(args.iter().rev().map(|a| Step::Visit(Tm::Code(*a, base))));
                        }
                        CTerm::Slot(_) => return None,
                    },
                },
                Step::Build(c, n, key) => {
                    let args = built.split_off(built.len() - n);
                    let v = Term::Ctor(c.clone(), args.into());
                    if free == 0 {
                        known.get_or_insert_default().insert(key, v.clone());
                    }
                    built.push(v);
                }
            }
        }
        built.pop()
    }

    /// The unbound variables of the term, in the order of their first occurrence.
    pub fn variables(&self, code: &Code, t: &Tm, out: &mut Vec<u32>) {
        let mut stack = vec![t.clone()];
        let mut met = Met::new(self.free_steps());
        while let Some(t) = stack.pop() {
            match self.view(code, &t) {
                View::Var(cell) => {
                    if !out.contains(&cell) {
                        out.push(cell);
                    }
                }
                View::Int(_) | View::Val(_) | View::Cap(_) => {}
                View::Code(id, base) => {
                    if let CTerm::Ctor(_, args) = code.term(id) {
                        if !met.again(|| (id, base)) {
                            stack.extend(args.iter().rev().map(|a| Tm::Code(*a, base)));
                        }
                    }
                }
            }
        }
    }

    /// The content for a cell that stands for the term and depends on no frame: a ground
    /// value, or a ground term of the code. `None` if the term is not ground.
    pub fn detach(&self, code: &Code, t: &Tm) -> Option<Cell> {
        match self.view(code, t) {
            View::Var(_) => None,
            View::Cap(f) => Some(Cell::Cap(f)),
            View::Int(n) => Some(Cell::Int(n)),
            View::Val(v) => Some(Cell::Val(v)),
            View::Code(id, base) => match code.term(id) {
                CTerm::Ground(_) | CTerm::Closed(..) => Some(Cell::Code(id, 0)),
                _ => self.resolve(code, &Tm::Code(id, base)).map(Cell::of),
            },
        }
    }
}
