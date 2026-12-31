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
//! A cell is a number of 64 bits ([`Cell`]) and is copied as one. The values stand in a table of the
//! store (`vals`), and a cell holds the place of its value there. The table only grows, except where
//! cells go away together: backtracking cuts it back to what it was at the choice point, a search
//! that ends leaves the values of its answer there and no others, and what gives back the cells of a search or
//! starts a store afresh keeps the values that the cells left still name.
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

use crate::code::{CTerm, Code, NodeId, TermId};
use crate::lanes;
use crate::ops::{Arg, Dst, Part};
use std::collections::{HashMap, HashSet};
use std::hash::Hash;
use streamlog_core::{Integer, Term};

/// On the trail, the bit above every cell's number that tells the mark of a bound cell
/// ([`Cell::Ground`]) from a binding.
pub const MARK: u64 = 1 << 32;

/// The content of a cell: a number whose lowest three bits say what it is, [`Content`] in short.
#[derive(Clone, Copy, PartialEq, Eq)]
pub struct Cell(u64);

/// What a cell holds.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Content {
    Unbound,
    /// Bound to another variable.
    Ref(u32),
    /// Bound to a term of the code, read in the frame at this base.
    Code(TermId, u32),
    /// Bound to a term of the code, read in the frame at this base, in which no variable is
    /// unbound: the occurs check does not look inside it.
    Ground(TermId, u32),
    /// Bound to an integer of at most 61 bits, which most counters and indices of a program are.
    Int(i64),
    /// Bound to the ground value at this place of the table: any other, larger integers among them.
    Val(u32),
    /// A promise variable: the write capability of this future.
    Cap(u32),
}

impl Cell {
    pub const UNBOUND: Cell = Cell(0);
    const REF: u64 = 1;
    const CODE: u64 = 2;
    const GROUND: u64 = 3;
    const INT: u64 = 4;
    const VAL: u64 = 5;
    const CAP: u64 = 6;
    const TAG: u64 = 7;

    /// Bound to another variable.
    #[inline]
    pub fn to(cell: u32) -> Cell {
        Cell(u64::from(cell) << 32 | Cell::REF)
    }

    /// Bound to a term of the code. (Its number has 29 bits: [`crate::code::MOST_TERMS`].)
    #[inline]
    pub fn code(id: TermId, base: u32) -> Cell {
        Cell(u64::from(base) << 32 | u64::from(id) << 3 | Cell::CODE)
    }

    /// The same for a term in which no variable is unbound.
    #[inline]
    pub fn ground(id: TermId, base: u32) -> Cell {
        Cell(u64::from(base) << 32 | u64::from(id) << 3 | Cell::GROUND)
    }

    #[inline]
    pub fn cap(future: u32) -> Cell {
        Cell(u64::from(future) << 32 | Cell::CAP)
    }

    /// Bound to the value at this place.
    #[inline]
    pub fn val(place: u32) -> Cell {
        Cell(u64::from(place) << 32 | Cell::VAL)
    }

    /// Bound to the integer, if it has at most 61 bits.
    #[inline]
    pub fn int(n: i64) -> Option<Cell> {
        ((n << 3) >> 3 == n).then_some(Cell((n << 3) as u64 | Cell::INT))
    }

    #[inline]
    pub fn see(self) -> Content {
        let (high, id) = ((self.0 >> 32) as u32, self.0 as u32 >> 3);
        match self.0 & Cell::TAG {
            Cell::REF => Content::Ref(high),
            Cell::CODE => Content::Code(id, high),
            Cell::GROUND => Content::Ground(id, high),
            Cell::INT => Content::Int(self.0 as i64 >> 3),
            Cell::VAL => Content::Val(high),
            Cell::CAP => Content::Cap(high),
            _ => Content::Unbound,
        }
    }

    /// Whether it refers to another cell.
    #[inline(always)]
    pub fn is_ref(self) -> bool {
        self.0 & Cell::TAG == Cell::REF
    }

    /// Whether it is bound to something in which no variable is unbound, as far as it says itself.
    #[inline(always)]
    fn is_ground(self) -> bool {
        matches!(self.0 & Cell::TAG, Cell::GROUND | Cell::INT | Cell::VAL)
    }

    /// The integers of two cells, if both hold one of at most 61 bits.
    #[inline(always)]
    pub fn ints(self, other: Cell) -> Option<(i64, i64)> {
        let both = self.0 & Cell::TAG == Cell::INT && other.0 & Cell::TAG == Cell::INT;
        both.then_some((self.0 as i64 >> 3, other.0 as i64 >> 3))
    }

    /// Whether it is bound to a term of the code.
    #[inline(always)]
    pub fn is_code(self) -> bool {
        self.0 & (Cell::TAG - 1) == Cell::CODE
    }

    /// The cell, the base, the place or the future.
    #[inline(always)]
    pub fn high(self) -> u32 {
        (self.0 >> 32) as u32
    }

    /// The number of the term of the code.
    #[inline(always)]
    pub fn id(self) -> TermId {
        self.0 as u32 >> 3
    }

    /// The same term, which is known to be ground.
    #[inline(always)]
    pub fn grounded(self) -> Cell {
        if self.0 & Cell::TAG == Cell::CODE { Cell(self.0 | Cell::GROUND) } else { self }
    }

    #[inline]
    pub fn is_unbound(self) -> bool {
        self == Cell::UNBOUND
    }
}

impl std::fmt::Debug for Cell {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        self.see().fmt(f)
    }
}

/// An equation of a variable that may be unbound with a constructor ([`Op::Match`](crate::ops::Op::Match)).
#[derive(Clone, Copy)]
pub struct Pattern<'c> {
    pub term: TermId,
    pub ctor: u32,
    pub parts: &'c [Part],
    pub check: bool,
    pub ground: bool,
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
#[derive(Clone, Copy, Debug)]
pub enum View<'s> {
    Var(u32),
    Code(TermId, u32),
    Int(i64),
    Val(&'s Term),
    Cap(u32),
}

/// The same as it stands in the store or the code (`'c`): a value by its place.
#[derive(Clone, Copy)]
enum Seen<'c> {
    Var(u32),
    Code(TermId, u32, &'c CTerm),
    Int(i64),
    Val(u32),
    Cap(u32),
}

/// The integer, if the term is one in the range of `i64`.
fn small(t: &Term) -> Option<i64> {
    match t {
        Term::Int(n) => n.small(),
        _ => None,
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
    /// The values that cells are bound to.
    pub vals: Vec<Term>,
    /// The cells bound since the choice points that may still need them unbound.
    pub trail: Vec<u64>,
    /// A binding of a cell below this index is recorded on the trail. Zero outside search.
    pub trail_limit: u32,
    /// The work stacks of `unify` and of the occurs check, empty between calls. They are
    /// kept so that a unification allocates nothing once they have grown: allocating and
    /// freeing them at every call took about 40 % of a worker's time under glibc.
    pairs: Vec<(Cell, Cell)>,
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
        *cell = Cell::UNBOUND;
    } else if let Content::Ground(id, base) = cell.see() {
        *cell = Cell::code(id, base);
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

    /// A store of these cells and values, with an empty trail.
    pub fn with_cells(cells: Vec<Cell>, vals: Vec<Term>, trail_limit: u32) -> Store {
        let mut store = Store::default();
        (store.cells, store.vals, store.trail_limit) = (cells, vals, trail_limit);
        store
    }

    /// The content of a cell bound to this value, which goes into the table if it has to.
    pub fn value(&mut self, v: Term) -> Cell {
        match small(&v).and_then(Cell::int) {
            Some(cell) => cell,
            None => {
                self.vals.push(v);
                Cell::val(self.vals.len() as u32 - 1)
            }
        }
    }

    /// The same for an integer.
    #[inline]
    pub fn integer(&mut self, n: i64) -> Cell {
        match Cell::int(n) {
            Some(cell) => cell,
            None => self.value(Term::int(n)),
        }
    }

    /// Takes the values that these cells name out of the table into an empty one, and puts their new
    /// places into the cells. All other cells lose their values.
    pub fn carry(&mut self, cells: &mut [Cell], into: &mut Vec<Term>) {
        debug_assert!(into.is_empty());
        // Where a value has gone that another cell has named before.
        let mut gone: Vec<(u32, u32)> = Vec::new();
        for cell in cells {
            let Content::Val(from) = cell.see() else { continue };
            let to = match gone.iter().find(|(old, _)| *old == from) {
                Some((_, new)) => *new,
                None => {
                    into.push(std::mem::replace(&mut self.vals[from as usize], Term::Int(Integer::ZERO)));
                    gone.push((from, into.len() as u32 - 1));
                    into.len() as u32 - 1
                }
            };
            *cell = Cell::val(to);
        }
    }

    /// Forgets everything in it.
    pub fn clear(&mut self) {
        self.cells.clear();
        self.vals.clear();
        self.trail.clear();
        self.trail_limit = 0;
    }

    /// Whether the room it takes is small.
    pub fn is_small(&self) -> bool {
        const FEW: usize = 64;
        let most = self.cells.capacity().max(self.trail.capacity()).max(self.vals.capacity());
        most.max(self.pairs.capacity()).max(self.steps.capacity()) <= FEW
    }

    /// A new frame of `n` unbound cells; returns its base.
    pub fn alloc(&mut self, n: u32) -> u32 {
        let base = self.cells.len() as u32;
        self.cells.resize(self.cells.len() + n as usize, Cell::UNBOUND);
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
    /// `vals` is the length of the table when they began: if all are independent, the values that came
    /// since go away but for those of these cells.
    pub fn detach_since(&mut self, code: &Code, cells: u32, trail: u32, vals: u32) -> bool {
        let mut all = true;
        let end = self.vals.len() as u32;
        for k in trail as usize..self.trail.len() {
            let entry = self.trail[k];
            if entry < u64::from(cells) {
                match self.detach(code, Cell::to(entry as u32)) {
                    Some(content) => {
                        // A value of the search moves behind all of them.
                        self.cells[entry as usize] = match content.see() {
                            Content::Val(place) if (vals..end).contains(&place) => {
                                self.vals.push(self.vals[place as usize].clone());
                                Cell::val(self.vals.len() as u32 - 1)
                            }
                            _ => content,
                        };
                    }
                    None => all = false,
                }
            }
        }
        if all && end > vals {
            self.vals.drain(vals as usize..end as usize);
            for k in trail as usize..self.trail.len() {
                let entry = self.trail[k];
                if entry < u64::from(cells) {
                    if let Content::Val(place) = self.cells[entry as usize].see() {
                        // The trail names a cell once: it was unbound before.
                        if place >= end {
                            self.cells[entry as usize] = Cell::val(place - (end - vals));
                        }
                    }
                }
            }
        }
        self.trail.truncate(trail as usize);
        all
    }

    /// Which of the arguments that `spent` names are sets at a place that nothing names which these nodes will read, each
    /// in its frame, nor those after it in its body. To find out may not take as long as to copy the sets: then the
    /// answer is none, and for small ones it is not worth a look.
    pub fn unread(
        &self,
        code: &Code,
        (args, base): (&[Arg], u32),
        mut spent: u8,
        later: impl Iterator<Item = (NodeId, u32)>,
    ) -> u8 {
        const SMALL: usize = 16;
        let mut size = 0;
        let mut places: Vec<Option<u32>> = vec![None; args.len()];
        for (i, a) in args.iter().enumerate() {
            let Content::Val(place) = self.read(code, *a, &[], base).see() else { continue };
            places[i] = Some(place);
            if let (1, Term::Set(set)) = (spent >> i & 1, &self.vals[place as usize]) {
                size = size.max(set.len());
            }
        }
        if size < SMALL {
            return 0;
        }
        let mut steps = size / 4;
        let mut met = Met::new(steps);
        let mut todo: Vec<Cell> = Vec::new();
        for (node, base) in later {
            let live = &code.live[node as usize];
            if live.len() > steps {
                return 0;
            }
            todo.extend(live.iter().map(|slot| Cell::to(base + slot)));
            while let Some(t) = todo.pop() {
                let Some(left) = steps.checked_sub(1) else { return 0 };
                steps = left;
                match t.see() {
                    Content::Ref(cell) => todo.push(self.cells[cell as usize]),
                    Content::Code(id, base) | Content::Ground(id, base) => match code.term(id) {
                        CTerm::Slot(slot) => todo.push(self.cells[base.wrapping_add(*slot) as usize]),
                        CTerm::Ctor(_, args) if !met.again(|| (id, base)) => {
                            todo.extend(args.iter().map(|a| Cell::code(*a, base)));
                        }
                        CTerm::Ctor(..) | CTerm::Ground(_) | CTerm::Closed(..) => {}
                    },
                    Content::Val(place) => {
                        for i in (0..args.len()).filter(|i| places[*i] == Some(place)) {
                            spent &= !(1 << i);
                        }
                        if spent == 0 {
                            return 0;
                        }
                    }
                    Content::Unbound | Content::Int(_) | Content::Cap(_) => {}
                }
            }
        }
        spent
    }

    /// Follows the bindings of a cell until it is an unbound variable or has a shape.
    #[inline]
    fn chase<'c>(&self, code: &'c Code, mut cell: u32) -> Seen<'c> {
        loop {
            match self.cells[cell as usize].see() {
                Content::Unbound => return Seen::Var(cell),
                Content::Ref(next) => cell = next,
                // A cell never holds a term of the code that is a slot: what binds it looks through.
                Content::Code(id, base) | Content::Ground(id, base) => {
                    return Seen::Code(id, base, code.term(id));
                }
                Content::Int(n) => return Seen::Int(n),
                Content::Val(place) => return Seen::Val(place),
                Content::Cap(f) => return Seen::Cap(f),
            }
        }
    }

    /// The same for a term of the code.
    #[inline]
    fn look<'c>(&self, code: &'c Code, id: TermId, base: u32) -> Seen<'c> {
        match code.term(id) {
            CTerm::Slot(slot) => self.chase(code, base.wrapping_add(*slot)),
            t => Seen::Code(id, base, t),
        }
    }

    fn see<'c>(&self, code: &'c Code, t: Cell) -> Seen<'c> {
        match t.see() {
            Content::Ref(cell) => self.chase(code, cell),
            Content::Code(id, base) | Content::Ground(id, base) => self.look(code, id, base),
            Content::Int(n) => Seen::Int(n),
            Content::Val(place) => Seen::Val(place),
            Content::Cap(f) => Seen::Cap(f),
            Content::Unbound => unreachable!("the content of an unbound cell is no term"),
        }
    }

    /// Follows the bindings of a term until it is an unbound variable or has a shape.
    pub fn view(&self, code: &Code, t: Cell) -> View<'_> {
        match self.see(code, t) {
            Seen::Var(cell) => View::Var(cell),
            Seen::Code(id, base, _) => View::Code(id, base),
            Seen::Int(n) => View::Int(n),
            Seen::Val(place) => View::Val(&self.vals[place as usize]),
            Seen::Cap(f) => View::Cap(f),
        }
    }

    /// The content for a cell that is to stand for the term: used to pass arguments.
    pub fn param(&self, code: &Code, t: Cell) -> Cell {
        match t.see() {
            Content::Code(id, base) => self.arg(code, id, base),
            Content::Ref(cell) => self.follow(cell),
            _ => t,
        }
    }

    /// The same for a term of the code.
    #[inline]
    pub fn arg(&self, code: &Code, id: TermId, base: u32) -> Cell {
        self.content(code, id, base).unwrap_or_else(Cell::to)
    }

    /// The content for a cell that is to stand for the term of the code, or the unbound variable that
    /// the term is.
    #[inline]
    fn content(&self, code: &Code, id: TermId, base: u32) -> Result<Cell, u32> {
        match code.term(id) {
            CTerm::Slot(slot) => self.held(base.wrapping_add(*slot)),
            CTerm::Ground(t) => Ok(small(t).and_then(Cell::int).unwrap_or(Cell::ground(id, base))),
            CTerm::Closed(..) => Ok(Cell::ground(id, base)),
            CTerm::Ctor(..) => Ok(Cell::code(id, base)),
        }
    }

    /// What the last cell holds to which the bindings of this one lead, or that cell if it is unbound.
    /// A mark ([`Cell::Ground`]) goes with it: what is ground now is ground as long as the binding
    /// made with this content stands, since that is newer than all the bindings the term relies on.
    #[inline]
    fn held(&self, mut cell: u32) -> Result<Cell, u32> {
        loop {
            let bound = self.cells[cell as usize];
            if bound.0 & Cell::TAG != Cell::REF {
                return if bound.is_unbound() { Err(cell) } else { Ok(bound) };
            }
            cell = bound.high();
        }
    }

    /// The same as a term: a reference to the unbound cell.
    #[inline]
    fn follow(&self, mut cell: u32) -> Cell {
        loop {
            let bound = self.cells[cell as usize];
            if bound.0 & Cell::TAG != Cell::REF {
                return if bound.is_unbound() { Cell::to(cell) } else { bound };
            }
            cell = bound.high();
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
        match self.content(code, id, base).map(Cell::see) {
            Ok(Content::Ground(..) | Content::Int(_) | Content::Val(_)) => return Scan::Ground,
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
                        match self.cells[cell as usize].see() {
                            Content::Unbound if cell == var => return Scan::Occurs,
                            Content::Unbound | Content::Cap(_) => {
                                open += 1;
                                break;
                            }
                            Content::Ref(next) => cell = next,
                            Content::Ground(..) | Content::Int(_) | Content::Val(_) => break,
                            Content::Code(id, base) => {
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
        self.cells[cell as usize] = Cell::ground(id, base);
    }

    /// Unifies a term with a ground value. `v` must not borrow from this store.
    pub fn unify_value(&mut self, code: &Code, t: Cell, v: &Term) -> bool {
        // The stack holds parts of `v`, so it cannot be kept in the store; it allocates only
        // when a constructor is taken apart.
        let mut stack = Vec::new();
        let mut met = Met::new(self.free_steps());
        let mut next = Some((t, v));
        while let Some((t, v)) = next.take().or_else(|| stack.pop()) {
            match self.see(code, t) {
                Seen::Var(cell) => {
                    let value = match small(v) {
                        Some(n) => self.integer(n),
                        None => self.value(v.clone()),
                    };
                    self.bind(cell, value);
                }
                Seen::Int(n) => {
                    if small(v) != Some(n) {
                        return false;
                    }
                }
                Seen::Val(place) => {
                    if self.vals[place as usize] != *v {
                        return false;
                    }
                }
                Seen::Cap(_) => return false,
                Seen::Code(id, base, t) => match t {
                    CTerm::Ground(t) => {
                        if t != v {
                            return false;
                        }
                    }
                    // `see` never returns a slot.
                    CTerm::Slot(_) => return false,
                    CTerm::Ctor(c, args) | CTerm::Closed(c, args) => match v {
                        Term::Ctor(d, vs) if c == d && args.len() == vs.len() => {
                            if met.again(|| (id, base, vs.as_ptr() as usize)) {
                                continue;
                            }
                            stack.extend(args.iter().zip(vs).rev().map(|(a, w)| (Cell::code(*a, base), w)));
                        }
                        _ => return false,
                    },
                },
            }
        }
        true
    }

    /// Unifies a term with an integer.
    pub fn unify_int(&mut self, code: &Code, t: Cell, n: i64) -> bool {
        match self.see(code, t) {
            Seen::Var(cell) => {
                let n = self.integer(n);
                self.bind(cell, n);
                true
            }
            Seen::Int(m) => m == n,
            Seen::Val(place) => small(&self.vals[place as usize]) == Some(n),
            Seen::Code(_, _, CTerm::Ground(t)) => small(t) == Some(n),
            Seen::Code(..) | Seen::Cap(_) => false,
        }
    }

    /// The integer that the term is, if it is one in the range of `i64`.
    #[inline]
    pub fn int(&self, code: &Code, t: Cell) -> Option<i64> {
        match self.see(code, t) {
            Seen::Int(n) => Some(n),
            Seen::Val(place) => small(&self.vals[place as usize]),
            Seen::Code(_, _, CTerm::Ground(t)) => small(t),
            _ => None,
        }
    }

    /// The value that the term is, if it stands somewhere as a whole.
    pub fn whole<'a>(&'a self, code: &'a Code, t: Cell) -> Option<&'a Term> {
        match self.see(code, t) {
            Seen::Val(place) => Some(&self.vals[place as usize]),
            Seen::Code(_, _, CTerm::Ground(t)) => Some(t),
            _ => None,
        }
    }

    /// What an operand of an operation stands for, its bindings followed: what a cell may hold,
    /// or a reference to an unbound variable.
    #[inline(always)]
    pub fn read(&self, code: &Code, a: Arg, regs: &[Cell], base: u32) -> Cell {
        match a {
            Arg::Reg(r) => {
                let cell = regs[r as usize];
                if cell.is_ref() { self.follow(cell.high()) } else { cell }
            }
            Arg::Slot(s) => self.follow(base.wrapping_add(s)),
            Arg::Fresh(s) => Cell::to(base.wrapping_add(s)),
            Arg::Const(i) => code.consts[i as usize],
            Arg::Term(id) => Cell::code(id, base),
            Arg::Ground(id) => Cell::ground(id, base),
        }
    }

    /// Puts the content where the operation wants it.
    #[inline(always)]
    pub fn put(&mut self, to: Dst, content: Cell, regs: &mut [Cell], base: u32) {
        match to {
            Dst::Reg(r) => regs[r as usize] = content,
            Dst::Slot(s) => self.bind(base.wrapping_add(s), content),
            Dst::Nowhere => {}
        }
    }

    /// [`Op::Take`](crate::ops::Op::Take): the ground term `x` against `c(…)`. Its parts are ground as it is.
    #[inline(always)]
    pub fn take(
        &mut self,
        code: &Code,
        x: Cell,
        ctor: u32,
        parts: &[Part],
        regs: &mut [Cell],
        base: u32,
    ) -> bool {
        if !x.is_code() {
            return self.take_value(code, x, ctor, parts, regs, base);
        }
        let head = &code.heads[x.id() as usize];
        if head.ctor != ctor {
            return false;
        }
        for (part, arg) in parts.iter().zip(head.args(&code.parts)) {
            let content = self.read(code, *arg, &[], x.high()).grounded();
            match part {
                Part::First(to) => self.put(*to, content, regs, base),
                Part::Same(a) => {
                    let a = self.read(code, *a, regs, base);
                    if !self.unify(code, a, content) {
                        return false;
                    }
                }
            }
        }
        true
    }

    /// The same for a value. An unbound variable is not ground, and nothing else has a constructor.
    #[cold]
    fn take_value(
        &mut self,
        code: &Code,
        x: Cell,
        ctor: u32,
        parts: &[Part],
        regs: &mut [Cell],
        base: u32,
    ) -> bool {
        let Content::Val(place) = x.see() else { return false };
        let Term::Ctor(c, args) = &self.vals[place as usize] else { return false };
        if c.idx != ctor {
            return false;
        }
        let args = args.clone();
        for (part, arg) in parts.iter().zip(&args) {
            match part {
                Part::First(Dst::Nowhere) => {}
                Part::First(to) => {
                    let content = self.value(arg.clone());
                    self.put(*to, content, regs, base);
                }
                Part::Same(a) => {
                    let a = self.read(code, *a, regs, base);
                    if !self.unify_value(code, a, arg) {
                        return false;
                    }
                }
            }
        }
        true
    }

    /// [`Op::Match`](crate::ops::Op::Match): `x = c(…)`, where the constructor is the term `m.term` of the
    /// code. An unbound `x` is bound to it; otherwise its parts are taken one by one.
    #[inline(always)]
    pub fn meet(&mut self, code: &Code, x: Cell, m: Pattern, regs: &mut [Cell], base: u32) -> bool {
        // `x` was read, so a reference leads to an unbound variable.
        if x.is_ref() && !m.check {
            let to = if m.ground { Cell::ground(m.term, base) } else { Cell::code(m.term, base) };
            self.bind(x.high(), to);
            return true;
        }
        self.meet_bound(code, x, m, regs, base)
    }

    fn meet_bound(&mut self, code: &Code, x: Cell, m: Pattern, regs: &mut [Cell], base: u32) -> bool {
        let (from, args) = match self.see(code, x) {
            Seen::Var(var) => {
                let ground = match m.check.then(|| self.scan(code, var, m.term, base)) {
                    Some(Scan::Occurs) => return false,
                    Some(Scan::Open) => false,
                    Some(Scan::Ground) => true,
                    None => m.ground,
                };
                self.bind(var, if ground { Cell::ground(m.term, base) } else { Cell::code(m.term, base) });
                return true;
            }
            // It was put together by this very term.
            Seen::Code(id, from, _) if id == m.term && from == base => return true,
            Seen::Code(id, ..) if code.heads[id as usize].ctor != m.ctor => return false,
            Seen::Code(_, from, CTerm::Ctor(_, args) | CTerm::Closed(_, args)) => (from, args),
            Seen::Code(..) => return m.parts.is_empty(),
            Seen::Val(place) => {
                let v = self.vals[place as usize].clone();
                return self.unify_value(code, Cell::code(m.term, base), &v);
            }
            Seen::Int(_) | Seen::Cap(_) => return false,
        };
        for (part, arg) in m.parts.iter().zip(args) {
            let holds = match part {
                Part::First(Dst::Slot(s)) => self.first(code, base.wrapping_add(*s), *arg, from),
                Part::First(to) => {
                    let content = self.arg(code, *arg, from);
                    self.put(*to, content, regs, base);
                    true
                }
                Part::Same(a) => {
                    let a = self.read(code, *a, regs, base);
                    self.unify(code, a, Cell::code(*arg, from))
                }
            };
            if !holds {
                return false;
            }
        }
        true
    }

    /// Unifies the unbound cell `cell`, to which nothing refers yet, with the term.
    fn first(&mut self, code: &Code, cell: u32, id: TermId, base: u32) -> bool {
        match self.content(code, id, base) {
            // A write capability is not a term (§1.3).
            Ok(content) if matches!(content.see(), Content::Cap(_)) => return false,
            Ok(content) => self.bind(cell, content),
            // The younger variable points to the older one, as in `unify_step`.
            Err(var) if var < cell => self.bind(cell, Cell::to(var)),
            Err(var) => self.bind(var, Cell::to(cell)),
        }
        true
    }

    /// Most general unifier with occurs check (§1.7), recorded in the cells. The pairs of
    /// arguments are unified from left to right, depth first. On failure the bindings made
    /// so far stay; the caller undoes them through the trail or discards the task. Set
    /// values and names unify as atoms.
    #[inline(always)]
    pub fn unify_read(&mut self, code: &Code, a: Cell, b: Cell) -> bool {
        // Both were read, so a reference leads to an unbound variable; and nothing occurs in a ground term.
        let (x, t) = if a.is_ref() { (a, b) } else { (b, a) };
        if x.is_ref() && t.is_ground() {
            self.bind(x.high(), t);
            return true;
        }
        self.unify(code, a, b)
    }

    /// The same for terms whose bindings are still to be followed.
    pub fn unify(&mut self, code: &Code, a: Cell, b: Cell) -> bool {
        let mut stack = std::mem::take(&mut self.pairs);
        let unified = self.unify_with(code, a, b, &mut stack);
        stack.clear();
        self.pairs = stack;
        unified
    }

    fn unify_with(&mut self, code: &Code, a: Cell, b: Cell, stack: &mut Vec<(Cell, Cell)>) -> bool {
        let mut met = Met::new(self.free_steps());
        if !self.unify_step(code, a, b, stack, &mut met) {
            return false;
        }
        while let Some((a, b)) = stack.pop() {
            if !self.unify_step(code, a, b, stack, &mut met) {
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
        a: Cell,
        b: Cell,
        stack: &mut Vec<(Cell, Cell)>,
        met: &mut Met<(TermId, u32, TermId, u32)>,
    ) -> bool {
        match (self.see(code, a), self.see(code, b)) {
            (Seen::Var(x), Seen::Var(y)) => {
                // The younger variable points to the older one, so that discarding the
                // younger frames never leaves a dangling reference.
                if x < y {
                    self.bind(y, Cell::to(x));
                } else if y < x {
                    self.bind(x, Cell::to(y));
                }
                true
            }
            (Seen::Var(x), Seen::Code(id, base, t)) | (Seen::Code(id, base, t), Seen::Var(x)) => {
                // A mark set with the binding is undone with it.
                let to = match t {
                    CTerm::Ground(_) | CTerm::Closed(..) => Cell::ground(id, base),
                    _ => match self.scan(code, x, id, base) {
                        Scan::Occurs => return false,
                        Scan::Open => Cell::code(id, base),
                        Scan::Ground => Cell::ground(id, base),
                    },
                };
                self.bind(x, to);
                true
            }
            (Seen::Var(x), Seen::Int(n)) | (Seen::Int(n), Seen::Var(x)) => {
                let n = self.integer(n);
                self.bind(x, n);
                true
            }
            (Seen::Var(x), Seen::Val(place)) | (Seen::Val(place), Seen::Var(x)) => {
                self.bind(x, Cell::val(place));
                true
            }
            (Seen::Int(n), Seen::Int(m)) => n == m,
            (Seen::Int(n), Seen::Val(place)) | (Seen::Val(place), Seen::Int(n)) => {
                small(&self.vals[place as usize]) == Some(n)
            }
            (Seen::Code(_, _, t), Seen::Int(n)) | (Seen::Int(n), Seen::Code(_, _, t)) => {
                matches!(t, CTerm::Ground(t) if small(t) == Some(n))
            }
            (Seen::Val(v), Seen::Val(w)) => v == w || self.vals[v as usize] == self.vals[w as usize],
            (Seen::Code(id, base, _), Seen::Val(place)) | (Seen::Val(place), Seen::Code(id, base, _)) => {
                let v = self.vals[place as usize].clone();
                self.unify_value(code, Cell::code(id, base), &v)
            }
            // The same term of the code read in the same frame: the same term, which unifies
            // with itself and binds nothing. Without this, the equation that repeats an output
            // pattern at the end of a body (`docs/language/syntax.md`, *Patterns and clause sets*)
            // walked the whole output built so far, and a list built by a recursive clause
            // cost a square of its length (the naive reverse a cube).
            (Seen::Code(i1, b1, _), Seen::Code(i2, b2, _)) if i1 == i2 && b1 == b2 => true,
            (Seen::Code(i1, b1, t), Seen::Code(i2, b2, u)) => match (t, u) {
                (CTerm::Ground(t), CTerm::Ground(u)) => t == u,
                (CTerm::Ground(t), _) => self.unify_value(code, Cell::code(i2, b2), t),
                (_, CTerm::Ground(u)) => self.unify_value(code, Cell::code(i1, b1), u),
                // The same closed term of the code, in whatever frame.
                (CTerm::Closed(..), CTerm::Closed(..)) if i1 == i2 => true,
                (CTerm::Ctor(c, xs) | CTerm::Closed(c, xs), CTerm::Ctor(d, ys) | CTerm::Closed(d, ys)) => {
                    if c != d || xs.len() != ys.len() {
                        return false;
                    }
                    if met.again(|| (i1, b1, i2, b2)) {
                        return true;
                    }
                    stack.extend(
                        xs.iter().zip(ys).rev().map(|(x, y)| (Cell::code(*x, b1), Cell::code(*y, b2))),
                    );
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
            Seen::Val(place) => Some(self.vals[place as usize].clone()),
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
    pub fn resolve(&self, code: &Code, t: Cell) -> Option<Term> {
        enum Step<'a> {
            Visit(Cell),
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
        let mut steps = vec![Step::Visit(t)];
        let mut built: Vec<Term> = Vec::new();
        while let Some(step) = steps.pop() {
            match step {
                Step::Visit(t) => match self.view(code, t) {
                    View::Var(_) | View::Cap(_) => return None,
                    View::Int(n) => built.push(Term::int(n)),
                    View::Val(v) => built.push(v.clone()),
                    View::Code(id, base) => match code.term(id) {
                        CTerm::Ground(t) => built.push(t.clone()),
                        CTerm::Ctor(c, args) | CTerm::Closed(c, args) => {
                            free = free.saturating_sub(1);
                            if let Some(v) = known.as_ref().and_then(|known| known.get(&(id, base))) {
                                built.push(v.clone());
                                continue;
                            }
                            steps.push(Step::Build(c, args.len(), (id, base)));
                            steps.extend(args.iter().rev().map(|a| Step::Visit(Cell::code(*a, base))));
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
    pub fn variables(&self, code: &Code, t: Cell, out: &mut Vec<u32>) {
        let mut stack = vec![t];
        let mut met = Met::new(self.free_steps());
        while let Some(t) = stack.pop() {
            match self.view(code, t) {
                View::Var(cell) => {
                    if !out.contains(&cell) {
                        out.push(cell);
                    }
                }
                View::Int(_) | View::Val(_) | View::Cap(_) => {}
                View::Code(id, base) => {
                    if let CTerm::Ctor(_, args) = code.term(id) {
                        if !met.again(|| (id, base)) {
                            stack.extend(args.iter().rev().map(|a| Cell::code(*a, base)));
                        }
                    }
                }
            }
        }
    }

    /// The content for a cell that stands for the term and depends on no frame: a ground
    /// value, or a ground term of the code. `None` if the term is not ground.
    pub fn detach(&mut self, code: &Code, t: Cell) -> Option<Cell> {
        match self.see(code, t) {
            Seen::Var(_) => None,
            Seen::Cap(f) => Some(Cell::cap(f)),
            Seen::Int(n) => Some(self.integer(n)),
            Seen::Val(place) => Some(Cell::val(place)),
            Seen::Code(id, _, CTerm::Ground(_) | CTerm::Closed(..)) => Some(Cell::code(id, 0)),
            Seen::Code(id, base, _) => {
                let v = self.resolve(code, Cell::code(id, base))?;
                Some(self.value(v))
            }
        }
    }

    /// The same for a cell of another store, whose value is copied.
    pub fn detach_into(&self, code: &Code, t: Cell, other: &mut Store) -> Option<Cell> {
        Some(match self.see(code, t) {
            Seen::Var(_) => return None,
            Seen::Cap(f) => Cell::cap(f),
            Seen::Int(n) => other.integer(n),
            Seen::Val(place) => other.value(self.vals[place as usize].clone()),
            Seen::Code(id, _, CTerm::Ground(_) | CTerm::Closed(..)) => Cell::code(id, 0),
            Seen::Code(id, base, _) => other.value(self.resolve(code, Cell::code(id, base))?),
        })
    }
}
