//! Pure goals and processes (spec §1.4, §1.5) and continuation threading `▹` (§1.7).

use crate::ids::{Name, Symbol, Var};
use crate::term::{Term, Ty};
use std::collections::BTreeSet;

/// A pure query `p(ū)`.
#[derive(Clone, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub struct Query {
    pub pred: Symbol,
    pub args: Vec<Term>,
}

/// Pure goals `G` (§1.4).
#[derive(Clone, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub enum Goal {
    True,
    Unify(Term, Term, Box<Goal>),
    Call(Query, Box<Goal>),
    Exists(Var, Ty, Box<Goal>),
}

/// A write-capability position `w` (§1.3): `φ!` or a promise variable.
#[derive(Clone, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub enum Cap {
    Fut(Name),
    Var(Var),
}

/// A procedure actual `e` (§1.3): a term or a write capability, directed by the signature.
#[derive(Clone, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub enum Actual {
    Term(Term),
    Cap(Cap),
}

/// The three all-solutions operators (§0 item 5).
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub enum AllKind {
    /// `all`: depth-first search, may diverge.
    Dfs,
    /// `tabled all`: least-fixpoint evaluation, always terminates.
    Tabled,
    /// `@gpu all`: `tabled all` with a placement annotation.
    Gpu,
}

/// Actions `act` (§1.5).
#[derive(Clone, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub enum Action {
    /// `k⟨t⟩`
    Send(Term, Term),
    /// `k(x)`, binds `x`
    Recv(Term, Var),
    /// `t₁ = t₂`
    Unify(Term, Term),
    /// `w := t`
    Bind(Cap, Term),
    /// `wait k(x)`, binds `x`
    Wait(Term, Var),
    /// `q(e₁,…,eₙ)`
    Call(Symbol, Vec<Actual>),
    /// `spawn q(e₁,…,eₙ)`
    Spawn(Symbol, Vec<Actual>),
    /// `once p(ū)`
    Once(Query),
    /// `d = all(t : p(ū))` and its two variants: destination, template, query.
    All(AllKind, Term, Term, Query),
}

/// Processes `P` (§1.5).
#[derive(Clone, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub enum Proc {
    Nil,
    Act(Action, Box<Proc>),
    If(Query, Box<Proc>, Box<Proc>),
    Par(Box<Proc>, Box<Proc>),
    /// `(νc:τ, κ) P`
    NewChan(Name, Ty, u32, Box<Proc>),
    /// `(νφ:τ) P`, binds `φ` and `φ!`
    NewFut(Name, Ty, Box<Proc>),
    /// `(∃x:τ) P`
    Exists(Var, Ty, Box<Proc>),
}

/// A structure-preserving rewriting of the leaves of a goal or process. Binders are
/// announced before their scope is visited.
pub trait Mapper {
    fn term(&mut self, t: &Term) -> Term;
    fn cap(&mut self, c: &Cap) -> Cap {
        c.clone()
    }
    fn bind_var(&mut self, x: &Var) -> Var {
        x.clone()
    }
    fn bind_name(&mut self, n: &Name) -> Name {
        n.clone()
    }
}

impl Query {
    pub fn map(&self, m: &mut dyn Mapper) -> Query {
        Query { pred: self.pred.clone(), args: self.args.iter().map(|t| m.term(t)).collect() }
    }
    pub fn collect_vars(&self, out: &mut BTreeSet<Var>) {
        self.args.iter().for_each(|t| t.collect_vars(out));
    }
    /// The internal tuple `tup(ū)` of the query's arguments (§3.4).
    pub fn tuple(&self) -> Term {
        Term::Tup(self.args.clone())
    }
}

impl Actual {
    pub fn map(&self, m: &mut dyn Mapper) -> Actual {
        match self {
            Actual::Term(t) => Actual::Term(m.term(t)),
            Actual::Cap(c) => Actual::Cap(m.cap(c)),
        }
    }
}

impl Goal {
    pub fn map(&self, m: &mut dyn Mapper) -> Goal {
        match self {
            Goal::True => Goal::True,
            Goal::Unify(a, b, g) => {
                let (a, b) = (m.term(a), m.term(b));
                Goal::Unify(a, b, Box::new(g.map(m)))
            }
            Goal::Call(q, g) => {
                let q = q.map(m);
                Goal::Call(q, Box::new(g.map(m)))
            }
            Goal::Exists(x, ty, g) => {
                let x = m.bind_var(x);
                Goal::Exists(x, ty.clone(), Box::new(g.map(m)))
            }
        }
    }

    /// `G ▹ G'` on pure goals (§1.7). The binders of `self` must be apart from the free
    /// variables of `cont`; fresh variants guarantee it.
    pub fn thread(&self, cont: &Goal) -> Goal {
        match self {
            Goal::True => cont.clone(),
            Goal::Unify(a, b, g) => Goal::Unify(a.clone(), b.clone(), Box::new(g.thread(cont))),
            Goal::Call(q, g) => Goal::Call(q.clone(), Box::new(g.thread(cont))),
            Goal::Exists(x, ty, g) => Goal::Exists(x.clone(), ty.clone(), Box::new(g.thread(cont))),
        }
    }

    /// Free variables.
    pub fn collect_vars(&self, out: &mut BTreeSet<Var>) {
        match self {
            Goal::True => {}
            Goal::Unify(a, b, g) => {
                a.collect_vars(out);
                b.collect_vars(out);
                g.collect_vars(out);
            }
            Goal::Call(q, g) => {
                q.collect_vars(out);
                g.collect_vars(out);
            }
            Goal::Exists(x, _, g) => {
                let mut inner = BTreeSet::new();
                g.collect_vars(&mut inner);
                inner.remove(x);
                out.extend(inner);
            }
        }
    }
}

impl Action {
    /// Maps the action; the caller maps the continuation afterwards, so that the binder of
    /// a receive or a `wait` is announced between the two.
    fn map(&self, m: &mut dyn Mapper) -> Action {
        match self {
            Action::Send(k, t) => {
                let k = m.term(k);
                Action::Send(k, m.term(t))
            }
            Action::Recv(k, x) => {
                let k = m.term(k);
                Action::Recv(k, m.bind_var(x))
            }
            Action::Unify(a, b) => {
                let a = m.term(a);
                Action::Unify(a, m.term(b))
            }
            Action::Bind(w, t) => {
                let w = m.cap(w);
                Action::Bind(w, m.term(t))
            }
            Action::Wait(k, x) => {
                let k = m.term(k);
                Action::Wait(k, m.bind_var(x))
            }
            Action::Call(q, es) => Action::Call(q.clone(), es.iter().map(|e| e.map(m)).collect()),
            Action::Spawn(q, es) => Action::Spawn(q.clone(), es.iter().map(|e| e.map(m)).collect()),
            Action::Once(q) => Action::Once(q.map(m)),
            Action::All(kind, d, t, q) => {
                let d = m.term(d);
                let t = m.term(t);
                Action::All(*kind, d, t, q.map(m))
            }
        }
    }

    /// The variable bound by the action in its continuation: `bv(act)` (§1.7).
    pub fn bound_var(&self) -> Option<&Var> {
        match self {
            Action::Recv(_, x) | Action::Wait(_, x) => Some(x),
            _ => None,
        }
    }

    /// Whether the action is one of the three collection forms.
    pub fn is_collection(&self) -> bool {
        matches!(self, Action::All(..))
    }
}

impl Proc {
    pub fn act(a: Action, p: Proc) -> Proc {
        Proc::Act(a, Box::new(p))
    }

    pub fn map(&self, m: &mut dyn Mapper) -> Proc {
        match self {
            Proc::Nil => Proc::Nil,
            Proc::Act(a, p) => {
                let a = a.map(m);
                Proc::Act(a, Box::new(p.map(m)))
            }
            Proc::If(q, p1, p2) => {
                let q = q.map(m);
                let p1 = p1.map(m);
                Proc::If(q, Box::new(p1), Box::new(p2.map(m)))
            }
            Proc::Par(p, q) => {
                let p = p.map(m);
                Proc::Par(Box::new(p), Box::new(q.map(m)))
            }
            Proc::NewChan(c, ty, cap, p) => {
                let c = m.bind_name(c);
                Proc::NewChan(c, ty.clone(), *cap, Box::new(p.map(m)))
            }
            Proc::NewFut(f, ty, p) => {
                let f = m.bind_name(f);
                Proc::NewFut(f, ty.clone(), Box::new(p.map(m)))
            }
            Proc::Exists(x, ty, p) => {
                let x = m.bind_var(x);
                Proc::Exists(x, ty.clone(), Box::new(p.map(m)))
            }
        }
    }

    /// `B ▹ P` (§1.7): threads the continuation `cont` through the sequential body `self`.
    /// The binders of `self` must be apart from the free variables and names of `cont`;
    /// R-PROC guarantees it by taking a fresh variant. Returns `None` if `self` is not
    /// sequential (contains `|`).
    pub fn thread(&self, cont: &Proc) -> Option<Proc> {
        Some(match self {
            Proc::Nil => cont.clone(),
            Proc::Act(a, p) => Proc::Act(a.clone(), Box::new(p.thread(cont)?)),
            Proc::If(q, p1, p2) => {
                Proc::If(q.clone(), Box::new(p1.thread(cont)?), Box::new(p2.thread(cont)?))
            }
            Proc::Par(..) => return None,
            Proc::NewChan(c, ty, cap, p) => {
                Proc::NewChan(c.clone(), ty.clone(), *cap, Box::new(p.thread(cont)?))
            }
            Proc::NewFut(f, ty, p) => Proc::NewFut(f.clone(), ty.clone(), Box::new(p.thread(cont)?)),
            Proc::Exists(x, ty, p) => Proc::Exists(x.clone(), ty.clone(), Box::new(p.thread(cont)?)),
        })
    }

    /// Sequential: contains no `|`, including inside the branches of conditionals (§1.6).
    pub fn is_sequential(&self) -> bool {
        match self {
            Proc::Nil => true,
            Proc::Act(_, p) | Proc::NewChan(_, _, _, p) | Proc::NewFut(_, _, p) | Proc::Exists(_, _, p) => {
                p.is_sequential()
            }
            Proc::If(_, p1, p2) => p1.is_sequential() && p2.is_sequential(),
            Proc::Par(..) => false,
        }
    }

    /// `fwc(P)`: the free write capabilities of `P` (§3.3), i.e. the futures `φ` such that
    /// `φ!` occurs in `P` outside the scope of a binder `(νφ:τ)` for that same `φ`.
    pub fn fwc(&self) -> BTreeSet<Name> {
        fn cap(c: &Cap, out: &mut BTreeSet<Name>) {
            if let Cap::Fut(n) = c {
                out.insert(n.clone());
            }
        }
        fn go(p: &Proc, out: &mut BTreeSet<Name>) {
            match p {
                Proc::Nil => {}
                Proc::Act(a, p) => {
                    match a {
                        Action::Bind(w, _) => cap(w, out),
                        Action::Call(_, es) | Action::Spawn(_, es) => {
                            for e in es {
                                if let Actual::Cap(c) = e {
                                    cap(c, out);
                                }
                            }
                        }
                        _ => {}
                    }
                    go(p, out);
                }
                Proc::If(_, p1, p2) | Proc::Par(p1, p2) => {
                    go(p1, out);
                    go(p2, out);
                }
                Proc::NewChan(_, _, _, p) | Proc::Exists(_, _, p) => go(p, out),
                Proc::NewFut(f, _, p) => {
                    let mut inner = BTreeSet::new();
                    go(p, &mut inner);
                    inner.remove(f);
                    out.extend(inner);
                }
            }
        }
        let mut out = BTreeSet::new();
        go(self, &mut out);
        out
    }

    /// Free variables, value and promise variables alike.
    pub fn free_vars(&self) -> BTreeSet<Var> {
        struct Fv {
            bound: Vec<Var>,
            free: BTreeSet<Var>,
        }
        impl Fv {
            fn note(&mut self, x: &Var) {
                if !self.bound.contains(x) {
                    self.free.insert(x.clone());
                }
            }
        }
        impl Mapper for Fv {
            fn term(&mut self, t: &Term) -> Term {
                for x in t.vars() {
                    self.note(&x);
                }
                t.clone()
            }
            fn cap(&mut self, c: &Cap) -> Cap {
                if let Cap::Var(x) = c {
                    self.note(x);
                }
                c.clone()
            }
            fn bind_var(&mut self, x: &Var) -> Var {
                // Binder ids are unique within a process, so a bound variable never
                // coincides with a free one and scopes need not be popped.
                self.bound.push(x.clone());
                x.clone()
            }
        }
        let mut fv = Fv { bound: Vec::new(), free: BTreeSet::new() };
        let _ = self.map(&mut fv);
        fv.free
    }

    /// Free names `fn(P)` (§1.7); a write capability `φ!` counts as an occurrence of `φ`.
    pub fn free_names(&self) -> BTreeSet<Name> {
        struct Fnames {
            bound: Vec<Name>,
            free: BTreeSet<Name>,
        }
        impl Mapper for Fnames {
            fn term(&mut self, t: &Term) -> Term {
                let mut ns = BTreeSet::new();
                t.collect_names(&mut ns);
                for n in ns {
                    if !self.bound.contains(&n) {
                        self.free.insert(n);
                    }
                }
                t.clone()
            }
            fn cap(&mut self, c: &Cap) -> Cap {
                if let Cap::Fut(n) = c {
                    if !self.bound.contains(n) {
                        self.free.insert(n.clone());
                    }
                }
                c.clone()
            }
            fn bind_name(&mut self, n: &Name) -> Name {
                self.bound.push(n.clone());
                n.clone()
            }
        }
        let mut f = Fnames { bound: Vec::new(), free: BTreeSet::new() };
        let _ = self.map(&mut f);
        f.free
    }

    /// Replaces one name by another throughout (used when a `ν` binder is executed).
    pub fn rename_name(&self, from: &Name, to: &Name) -> Proc {
        struct R<'a>(&'a Name, &'a Name);
        impl Mapper for R<'_> {
            fn term(&mut self, t: &Term) -> Term {
                t.map_names(&mut |n| if n == self.0 { self.1.clone() } else { n.clone() })
            }
            fn cap(&mut self, c: &Cap) -> Cap {
                match c {
                    Cap::Fut(n) if n == self.0 => Cap::Fut(self.1.clone()),
                    other => other.clone(),
                }
            }
        }
        self.map(&mut R(from, to))
    }
}

impl Goal {
    /// How many goals are nested in this one, itself included, counted without recursion.
    pub fn depth(&self) -> usize {
        let mut depth = 0;
        let mut g = self;
        loop {
            depth += 1;
            match g {
                Goal::True => return depth,
                Goal::Unify(_, _, rest) | Goal::Call(_, rest) | Goal::Exists(_, _, rest) => g = &**rest,
            }
        }
    }

    /// Takes the goal apart without recursion: the goals inside are moved to a stack in the
    /// heap and dropped one by one. A dropped goal otherwise recurses once per step, and a
    /// program may nest more steps than a small stack holds.
    pub fn dismantle(&mut self) {
        let mut stack = vec![std::mem::replace(self, Goal::True)];
        while let Some(mut g) = stack.pop() {
            match &mut g {
                Goal::True => {}
                Goal::Unify(_, _, rest) | Goal::Call(_, rest) | Goal::Exists(_, _, rest) => {
                    stack.push(std::mem::replace(&mut **rest, Goal::True));
                }
            }
        }
    }
}

impl Proc {
    /// How deeply processes are nested in this one, itself included, counted without
    /// recursion.
    pub fn depth(&self) -> usize {
        let mut deepest = 0;
        let mut stack = vec![(self, 1)];
        while let Some((p, d)) = stack.pop() {
            deepest = deepest.max(d);
            match p {
                Proc::Nil => {}
                Proc::Act(_, rest)
                | Proc::NewChan(_, _, _, rest)
                | Proc::NewFut(_, _, rest)
                | Proc::Exists(_, _, rest) => stack.push((&**rest, d + 1)),
                Proc::If(_, a, b) | Proc::Par(a, b) => {
                    stack.push((&**a, d + 1));
                    stack.push((&**b, d + 1));
                }
            }
        }
        deepest
    }

    /// Takes the process apart without recursion, as [`Goal::dismantle`] does a goal.
    pub fn dismantle(&mut self) {
        let mut stack = vec![std::mem::replace(self, Proc::Nil)];
        while let Some(mut p) = stack.pop() {
            match &mut p {
                Proc::Nil => {}
                Proc::Act(_, rest)
                | Proc::NewChan(_, _, _, rest)
                | Proc::NewFut(_, _, rest)
                | Proc::Exists(_, _, rest) => stack.push(std::mem::replace(&mut **rest, Proc::Nil)),
                Proc::If(_, a, b) | Proc::Par(a, b) => {
                    stack.push(std::mem::replace(&mut **a, Proc::Nil));
                    stack.push(std::mem::replace(&mut **b, Proc::Nil));
                }
            }
        }
    }
}
