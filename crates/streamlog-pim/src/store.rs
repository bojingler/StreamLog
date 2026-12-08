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
//! The occurs check of unification (§1.7) is exact, but it does not look inside a term that
//! is known to be ground: a cell bound to such a term is marked (`Cell::Ground`). Without
//! the marks, a list built one cell at a time, as `app` builds its result, is walked to its
//! end at every cell, and the naive reverse costs a cube instead of a square. A mark is set
//! when a cell is bound to a term found ground, and then it goes with the binding; or later,
//! when a check finds a bound cell's term ground, but only on a cell created after the
//! newest choice point, which backtracking removes together with every binding the mark
//! relies on (see `scan_cell`).

use crate::code::{CTerm, Code, TermId};
use std::sync::Arc;
use streamlog_core::Term;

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
    Val(Arc<Term>),
    Cap(u32),
}

#[derive(Clone, Debug, Default)]
pub struct Store {
    pub cells: Vec<Cell>,
    /// The cells bound since the choice points that may still need them unbound.
    pub trail: Vec<u32>,
    /// A binding of a cell below this index is recorded on the trail. Zero outside search.
    pub trail_limit: u32,
}

impl Store {
    /// A new frame of `n` unbound cells; returns its base.
    pub fn alloc(&mut self, n: u32) -> u32 {
        let base = self.cells.len() as u32;
        self.cells.resize(self.cells.len() + n as usize, Cell::Unbound);
        base
    }

    pub fn bind(&mut self, cell: u32, to: Cell) {
        if cell < self.trail_limit {
            self.trail.push(cell);
        }
        self.cells[cell as usize] = to;
    }

    /// Unbinds the cells recorded on the trail above `len`.
    pub fn undo_to(&mut self, len: usize) {
        while self.trail.len() > len {
            let cell = self.trail.pop().expect("nonempty");
            self.cells[cell as usize] = Cell::Unbound;
        }
    }

    fn chase(&self, mut cell: u32) -> View {
        loop {
            match &self.cells[cell as usize] {
                Cell::Unbound => return View::Var(cell),
                Cell::Ref(next) => cell = *next,
                Cell::Code(id, base) | Cell::Ground(id, base) => return View::Code(*id, *base),
                Cell::Val(v) => return View::Val(v.clone()),
                Cell::Cap(f) => return View::Cap(*f),
            }
        }
    }

    /// Follows the bindings of a term until it is an unbound variable or has a shape.
    pub fn view(&self, code: &Code, t: &Tm) -> View {
        let mut at = match t {
            Tm::Val(v) => return View::Val(v.clone()),
            Tm::Cell(cell) => self.chase(*cell),
            Tm::Code(id, base) => View::Code(*id, *base),
        };
        loop {
            match at {
                View::Code(id, base) => match code.term(id) {
                    CTerm::Slot(slot) => at = self.chase(base + slot),
                    _ => return View::Code(id, base),
                },
                other => return other,
            }
        }
    }

    /// The content for a cell that is to stand for the term: used to pass arguments.
    pub fn param(&self, code: &Code, t: &Tm) -> Cell {
        match self.view(code, t) {
            View::Var(cell) => Cell::Ref(cell),
            View::Code(id, base) => Cell::Code(id, base),
            View::Val(v) => Cell::Val(v),
            View::Cap(f) => Cell::Cap(f),
        }
    }

    /// The occurs check: whether the unbound variable `var` occurs in the term of the code,
    /// and if not, whether the term is ground. Marks the bound cells it finds ground where
    /// that is safe (`scan_cell`).
    fn scan(&mut self, code: &Code, var: u32, id: TermId, base: u32) -> Scan {
        match code.term(id) {
            CTerm::Ground(_) => Scan::Ground,
            CTerm::Ctor(_, args) => {
                let mut found = Scan::Ground;
                for a in args {
                    match self.scan(code, var, *a, base) {
                        Scan::Occurs => return Scan::Occurs,
                        Scan::Open => found = Scan::Open,
                        Scan::Ground => {}
                    }
                }
                found
            }
            CTerm::Slot(slot) => self.scan_cell(code, var, base + slot),
        }
    }

    /// The occurs check at a cell. A cell bound to a term found ground is marked only if it
    /// was created after the newest choice point (it is at or above `trail_limit`): the
    /// term may be ground only through bindings made since an older choice point, but
    /// backtracking to any choice point that exists now removes the cell itself, and a
    /// choice point made later undoes only later bindings. A cell below the limit is left as
    /// it is. A write capability is not a term (§1.3): the variable never occurs in it, and
    /// a term holding one is not marked.
    fn scan_cell(&mut self, code: &Code, var: u32, mut cell: u32) -> Scan {
        let (id, base) = loop {
            match &self.cells[cell as usize] {
                Cell::Unbound if cell == var => return Scan::Occurs,
                Cell::Unbound | Cell::Cap(_) => return Scan::Open,
                Cell::Ref(next) => cell = *next,
                Cell::Ground(..) | Cell::Val(_) => return Scan::Ground,
                Cell::Code(id, base) => break (*id, *base),
            }
        };
        let found = self.scan(code, var, id, base);
        if found == Scan::Ground && cell >= self.trail_limit {
            self.cells[cell as usize] = Cell::Ground(id, base);
        }
        found
    }

    /// Unifies a term of the code with a ground value. `v` must not borrow from this store.
    pub fn unify_value(&mut self, code: &Code, id: TermId, base: u32, v: &Term) -> bool {
        match code.term(id) {
            CTerm::Ground(t) => t == v,
            CTerm::Slot(slot) => match self.chase(base + slot) {
                View::Var(cell) => {
                    self.bind(cell, Cell::Val(Arc::new(v.clone())));
                    true
                }
                View::Code(id, base) => self.unify_value(code, id, base, v),
                View::Val(w) => *w == *v,
                View::Cap(_) => false,
            },
            CTerm::Ctor(c, args) => match v {
                Term::Ctor(d, vs) => {
                    c == d
                        && args.len() == vs.len()
                        && args.iter().zip(vs).all(|(a, w)| self.unify_value(code, *a, base, w))
                }
                _ => false,
            },
        }
    }

    /// Most general unifier with occurs check (§1.7), recorded in the cells. On failure the
    /// bindings made so far stay; the caller undoes them through the trail or discards the
    /// task. Set values and names unify as atoms.
    pub fn unify(&mut self, code: &Code, a: &Tm, b: &Tm) -> bool {
        match (self.view(code, a), self.view(code, b)) {
            (View::Var(x), View::Var(y)) => {
                // The younger variable points to the older one, so that discarding the
                // younger frames never leaves a dangling reference.
                if x < y {
                    self.bind(y, Cell::Ref(x));
                } else if y < x {
                    self.bind(x, Cell::Ref(y));
                }
                true
            }
            (View::Var(x), View::Code(id, base)) | (View::Code(id, base), View::Var(x)) => {
                // A mark set with the binding is undone with it.
                let to = match self.scan(code, x, id, base) {
                    Scan::Occurs => return false,
                    Scan::Open => Cell::Code(id, base),
                    Scan::Ground => Cell::Ground(id, base),
                };
                self.bind(x, to);
                true
            }
            (View::Var(x), View::Val(v)) | (View::Val(v), View::Var(x)) => {
                self.bind(x, Cell::Val(v));
                true
            }
            (View::Val(v), View::Val(w)) => *v == *w,
            (View::Code(id, base), View::Val(v)) | (View::Val(v), View::Code(id, base)) => {
                self.unify_value(code, id, base, &v)
            }
            (View::Code(i1, b1), View::Code(i2, b2)) => match (code.term(i1), code.term(i2)) {
                (CTerm::Ground(t), CTerm::Ground(u)) => t == u,
                (CTerm::Ground(t), _) => self.unify_value(code, i2, b2, t),
                (_, CTerm::Ground(u)) => self.unify_value(code, i1, b1, u),
                (CTerm::Ctor(c, xs), CTerm::Ctor(d, ys)) => {
                    c == d
                        && xs.len() == ys.len()
                        && xs
                            .iter()
                            .zip(ys)
                            .all(|(x, y)| self.unify(code, &Tm::Code(*x, b1), &Tm::Code(*y, b2)))
                }
                // `view` never returns a slot.
                (CTerm::Slot(_), _) | (_, CTerm::Slot(_)) => false,
            },
            // A write capability is not a term (§1.3).
            (View::Cap(_), _) | (_, View::Cap(_)) => false,
        }
    }

    /// The term as a ground value, or `None` if a variable in it is unbound.
    pub fn resolve(&self, code: &Code, t: &Tm) -> Option<Term> {
        match self.view(code, t) {
            View::Var(_) | View::Cap(_) => None,
            View::Val(v) => Some((*v).clone()),
            View::Code(id, base) => match code.term(id) {
                CTerm::Ground(t) => Some(t.clone()),
                CTerm::Ctor(c, args) => {
                    let mut out = Vec::with_capacity(args.len());
                    for a in args {
                        out.push(self.resolve(code, &Tm::Code(*a, base))?);
                    }
                    Some(Term::Ctor(c.clone(), out))
                }
                CTerm::Slot(_) => None,
            },
        }
    }

    /// The unbound variables of the term, in the order of their first occurrence.
    pub fn variables(&self, code: &Code, t: &Tm, out: &mut Vec<u32>) {
        match self.view(code, t) {
            View::Var(cell) => {
                if !out.contains(&cell) {
                    out.push(cell);
                }
            }
            View::Val(_) | View::Cap(_) => {}
            View::Code(id, base) => {
                if let CTerm::Ctor(_, args) = code.term(id) {
                    for a in args {
                        self.variables(code, &Tm::Code(*a, base), out);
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
            View::Val(v) => Some(Cell::Val(v)),
            View::Code(id, base) => match code.term(id) {
                CTerm::Ground(_) => Some(Cell::Code(id, 0)),
                _ => self.resolve(code, &Tm::Code(id, base)).map(|v| Cell::Val(Arc::new(v))),
            },
        }
    }
}
