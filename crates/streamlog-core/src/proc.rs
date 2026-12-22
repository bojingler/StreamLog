//! Pure goals and processes (spec §1.4, §1.5) and continuation threading `▹` (§1.7).

use crate::ids::{Name, Symbol, Var};
use crate::term::{Msg, Term, Ty};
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
    /// `¬p(ū) . G`, a negated call (v0.12).
    Not(Query, Box<Goal>),
    /// `(t = agg{z̄:τ̄ | p(ū)}) . G`, an aggregate (v0.12).
    Agg(Box<Aggregate>, Box<Goal>),
}

/// The four aggregates of §1.4.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub enum AggKind {
    Count,
    Sum,
    Min,
    Max,
}

impl AggKind {
    pub const ALL: [AggKind; 4] = [AggKind::Count, AggKind::Sum, AggKind::Min, AggKind::Max];

    pub fn word(self) -> &'static str {
        match self {
            AggKind::Count => "count",
            AggKind::Sum => "sum",
            AggKind::Min => "min",
            AggKind::Max => "max",
        }
    }

    pub fn from_word(w: &str) -> Option<AggKind> {
        AggKind::ALL.into_iter().find(|k| k.word() == w)
    }

    /// `agg(S)` for a finite set `S` of tuples of values (S-AGG, §3.4), each tuple given
    /// once; `None` where it is undefined (`min` and `max` of no tuple). `count` is the
    /// number of tuples, `sum` the sum of their first components, `min` and `max` the least
    /// and the greatest first component in `≺`. `ty` is the type of the first components,
    /// which decides the addition of `sum`: that of `rat` for `rat`, else that of `int`.
    pub fn apply(self, ty: Option<&Ty>, tuples: &[Vec<Term>]) -> Result<Option<Term>, String> {
        let firsts = || tuples.iter().filter_map(|t| t.first());
        Ok(match self {
            AggKind::Count => Some(Term::Int(crate::int::Integer::from(tuples.len() as i64))),
            AggKind::Sum => {
                let add = crate::builtin::builtin(if ty == Some(&Ty::Rat) { "rat::add" } else { "int::add" })
                    .expect("a built-in");
                let mut acc = Term::Int(crate::int::Integer::from(0i64));
                for v in firsts() {
                    let sum = add.completions(&[acc.clone(), v.clone()])?;
                    acc = sum
                        .into_iter()
                        .next()
                        .and_then(|w| w.into_iter().next())
                        .ok_or_else(|| format!("S-AGG: `{acc} + {v}` has no value"))?;
                }
                Some(acc)
            }
            AggKind::Min => firsts().min_by(|a, b| crate::term::canon_cmp(a, b)).cloned(),
            AggKind::Max => firsts().max_by(|a, b| crate::term::canon_cmp(a, b)).cloned(),
        })
    }
}

/// `(t = agg{z̄:τ̄ | p(ū)})` (§1.4): the tuple `z̄` is bound in the atom only; the other
/// variables of the atom are its group; `dest` is the destination.
#[derive(Clone, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub struct Aggregate {
    pub kind: AggKind,
    pub dest: Term,
    pub tuple: Vec<(Var, Ty)>,
    pub atom: Query,
}

impl Aggregate {
    /// The aggregate with its parts mapped: the destination first, then the tuple announced
    /// as binders, then the atom.
    pub fn map(&self, m: &mut dyn Mapper) -> Aggregate {
        let dest = m.term(&self.dest);
        let tuple = self.tuple.iter().map(|(z, ty)| (m.bind_var(z), m.ty(ty))).collect();
        let atom = m.query(&self.atom);
        Aggregate { kind: self.kind, dest, tuple, atom }
    }

    /// Free variables: the destination's and the group's.
    pub fn collect_vars(&self, out: &mut BTreeSet<Var>) {
        self.dest.collect_vars(out);
        let mut inner = BTreeSet::new();
        self.atom.collect_vars(&mut inner);
        for (z, _) in &self.tuple {
            inner.remove(z);
        }
        out.extend(inner);
    }

    /// The group: the free variables of the atom.
    pub fn group(&self) -> BTreeSet<Var> {
        let mut inner = BTreeSet::new();
        self.atom.collect_vars(&mut inner);
        for (z, _) in &self.tuple {
            inner.remove(z);
        }
        inner
    }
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
    /// `k⟨t ; w₁, …, wₙ⟩` (§1.5, v0.13): the capabilities `w̄` go with the message; none
    /// for `k⟨t⟩`
    Send(Term, Term, Vec<Cap>),
    /// `k(x ; y₁, …, yₙ)`, binds `x` and the promise variables `ȳ`; `k(x)` for `n = 0`
    Recv(Term, Var, Vec<Var>),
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
    /// `group w q(e₁,…,eₙ)` (§1.5, v0.13): the call in a new task and a new group, which
    /// resolves `w` with its outcome
    Group(Cap, Symbol, Vec<Actual>),
    /// `once p(ū)`
    Once(Query),
    /// `d = all(t : p(ū))` and its two variants: destination, template, query.
    All(AllKind, Term, Term, Query),
}

/// A part of a process met by [`Proc::walk`].
#[derive(Clone, Copy, Debug)]
pub enum Part<'a> {
    Term(&'a Term),
    Cap(&'a Cap),
    /// The variable of `∃`, of a receive or of a `wait`.
    BindVar(&'a Var),
    /// The name of a `ν`.
    BindName(&'a Name),
}

/// Processes `P` (§1.5).
#[derive(Clone, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub enum Proc {
    Nil,
    Act(Action, Box<Proc>),
    If(Query, Box<Proc>, Box<Proc>),
    Par(Box<Proc>, Box<Proc>),
    /// `on k(x ; ȳ) then P else Q` (§1.5, v0.13): `P` with a message, binding `x` and `ȳ`
    /// in `P` only; `Q` at the end of the stream
    On(Term, Var, Vec<Var>, Box<Proc>, Box<Proc>),
    /// `(νc:μ, κ) P`, binds `c`, `c⁺` and `c⁻`; `μ` is the message type of the channel
    NewChan(Name, Msg, u32, Box<Proc>),
    /// `(νφ:τ) P`, binds `φ` and `φ!`
    NewFut(Name, Ty, Box<Proc>),
    /// `(∃x:τ) P`
    Exists(Var, Ty, Box<Proc>),
}

/// A structure-preserving rewriting of the leaves of a goal or process. Binders are
/// announced before their scope is visited.
pub trait Mapper {
    fn term(&mut self, t: &Term) -> Term;
    /// A query: its arguments, mapped by [`Mapper::term`], unless overridden.
    fn query(&mut self, q: &Query) -> Query {
        Query { pred: q.pred.clone(), args: q.args.iter().map(|t| self.term(t)).collect() }
    }
    fn cap(&mut self, c: &Cap) -> Cap {
        c.clone()
    }
    fn bind_var(&mut self, x: &Var) -> Var {
        x.clone()
    }
    fn bind_name(&mut self, n: &Name) -> Name {
        n.clone()
    }
    /// The type written in a binder (§1.9: a variant at an instance has the instance's types).
    fn ty(&mut self, t: &Ty) -> Ty {
        t.clone()
    }
}

/// Removes the type ascriptions of every term (§1.3).
pub struct Strip;

impl Mapper for Strip {
    fn term(&mut self, t: &Term) -> Term {
        t.strip()
    }
}

/// Puts types for the type parameters written in binders (§1.6: the variant of a clause at
/// an instance) and leaves every term as it is.
pub struct Instantiate<'s>(pub &'s [((Symbol, bool), Ty)]);

impl Mapper for Instantiate<'_> {
    fn term(&mut self, t: &Term) -> Term {
        t.clone()
    }
    fn ty(&mut self, t: &Ty) -> Ty {
        t.instantiate(self.0)
    }
}

impl Query {
    pub fn map(&self, m: &mut dyn Mapper) -> Query {
        m.query(self)
    }
    pub fn collect_vars(&self, out: &mut BTreeSet<Var>) {
        self.args.iter().for_each(|t| t.collect_vars(out));
    }
    /// The internal tuple `tup(ū)` of the query's arguments (§3.4).
    pub fn tuple(&self) -> Term {
        Term::Tup(self.args.clone().into())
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
                let ty = m.ty(ty);
                Goal::Exists(x, ty, Box::new(g.map(m)))
            }
            Goal::Not(q, g) => {
                let q = m.query(q);
                Goal::Not(q, Box::new(g.map(m)))
            }
            Goal::Agg(a, g) => {
                let a = a.map(m);
                Goal::Agg(Box::new(a), Box::new(g.map(m)))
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
            Goal::Not(q, g) => Goal::Not(q.clone(), Box::new(g.thread(cont))),
            Goal::Agg(a, g) => Goal::Agg(a.clone(), Box::new(g.thread(cont))),
        }
    }

    /// `G ▹ G'` as [`Goal::thread`], on a goal that is given away: its last `0` is replaced
    /// by `cont`, without copying either goal and without recursion.
    pub fn threaded(mut self, cont: Goal) -> Goal {
        let mut g = &mut self;
        while let Goal::Unify(_, _, rest)
        | Goal::Call(_, rest)
        | Goal::Exists(_, _, rest)
        | Goal::Not(_, rest)
        | Goal::Agg(_, rest) = g
        {
            g = rest;
        }
        *g = cont;
        self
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
            Goal::Not(q, g) => {
                q.collect_vars(out);
                g.collect_vars(out);
            }
            Goal::Agg(a, g) => {
                a.collect_vars(out);
                g.collect_vars(out);
            }
        }
    }
}

impl Action {
    /// Maps the action; the caller maps the continuation afterwards, so that the binder of
    /// a receive or a `wait` is announced between the two.
    fn map(&self, m: &mut dyn Mapper) -> Action {
        match self {
            Action::Send(k, t, ws) => {
                let k = m.term(k);
                let t = m.term(t);
                Action::Send(k, t, ws.iter().map(|w| m.cap(w)).collect())
            }
            Action::Recv(k, x, ys) => {
                let k = m.term(k);
                let x = m.bind_var(x);
                Action::Recv(k, x, ys.iter().map(|y| m.bind_var(y)).collect())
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
            Action::Group(w, q, es) => {
                let w = m.cap(w);
                Action::Group(w, q.clone(), es.iter().map(|e| e.map(m)).collect())
            }
            Action::Once(q) => Action::Once(q.map(m)),
            Action::All(kind, d, t, q) => {
                let d = m.term(d);
                let t = m.term(t);
                Action::All(*kind, d, t, q.map(m))
            }
        }
    }

    /// Calls `f` on the parts of the action in the order in which [`Action::map`] meets them.
    fn walk<'a>(&'a self, f: &mut dyn FnMut(Part<'a>)) {
        let actual = |e: &'a Actual| match e {
            Actual::Term(t) => Part::Term(t),
            Actual::Cap(c) => Part::Cap(c),
        };
        match self {
            Action::Send(a, b, ws) => {
                f(Part::Term(a));
                f(Part::Term(b));
                ws.iter().for_each(|w| f(Part::Cap(w)));
            }
            Action::Unify(a, b) => {
                f(Part::Term(a));
                f(Part::Term(b));
            }
            Action::Recv(k, x, ys) => {
                f(Part::Term(k));
                f(Part::BindVar(x));
                ys.iter().for_each(|y| f(Part::BindVar(y)));
            }
            Action::Wait(k, x) => {
                f(Part::Term(k));
                f(Part::BindVar(x));
            }
            Action::Bind(w, t) => {
                f(Part::Cap(w));
                f(Part::Term(t));
            }
            Action::Call(_, es) | Action::Spawn(_, es) => es.iter().for_each(|e| f(actual(e))),
            Action::Group(w, _, es) => {
                f(Part::Cap(w));
                es.iter().for_each(|e| f(actual(e)));
            }
            Action::Once(q) => q.args.iter().for_each(|t| f(Part::Term(t))),
            Action::All(_, d, t, q) => {
                f(Part::Term(d));
                f(Part::Term(t));
                q.args.iter().for_each(|t| f(Part::Term(t)));
            }
        }
    }

    /// The variable bound by the action in its continuation: `bv(act)` (§1.7).
    pub fn bound_var(&self) -> Option<&Var> {
        match self {
            Action::Recv(_, x, _) | Action::Wait(_, x) => Some(x),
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
            Proc::On(k, x, ys, p, q) => {
                let k = m.term(k);
                let x = m.bind_var(x);
                let ys = ys.iter().map(|y| m.bind_var(y)).collect();
                let p = p.map(m);
                Proc::On(k, x, ys, Box::new(p), Box::new(q.map(m)))
            }
            Proc::NewChan(c, msg, cap, p) => {
                let c = m.bind_name(c);
                let msg = msg.map_tys(&mut |t| m.ty(t));
                Proc::NewChan(c, msg, *cap, Box::new(p.map(m)))
            }
            Proc::NewFut(f, ty, p) => {
                let f = m.bind_name(f);
                let ty = m.ty(ty);
                Proc::NewFut(f, ty, Box::new(p.map(m)))
            }
            Proc::Exists(x, ty, p) => {
                let x = m.bind_var(x);
                let ty = m.ty(ty);
                Proc::Exists(x, ty, Box::new(p.map(m)))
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
            Proc::On(k, x, ys, p1, p2) => Proc::On(
                k.clone(),
                x.clone(),
                ys.clone(),
                Box::new(p1.thread(cont)?),
                Box::new(p2.thread(cont)?),
            ),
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
            Proc::If(_, p1, p2) | Proc::On(_, _, _, p1, p2) => p1.is_sequential() && p2.is_sequential(),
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
                        Action::Send(_, _, ws) => ws.iter().for_each(|w| cap(w, out)),
                        Action::Call(_, es) | Action::Spawn(_, es) => {
                            for e in es {
                                if let Actual::Cap(c) = e {
                                    cap(c, out);
                                }
                            }
                        }
                        Action::Group(w, _, es) => {
                            cap(w, out);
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
                Proc::If(_, p1, p2) | Proc::Par(p1, p2) | Proc::On(_, _, _, p1, p2) => {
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
        // Binder ids are unique within a process, so a bound variable never coincides with a
        // free one and scopes need not be closed.
        let (mut bound, mut free) = (BTreeSet::new(), BTreeSet::new());
        self.walk(&mut |part| match part {
            Part::Term(t) => {
                t.all_vars(|x| {
                    if !bound.contains(x) {
                        free.insert(x.clone());
                    }
                    true
                });
            }
            Part::Cap(Cap::Var(x)) => {
                if !bound.contains(x) {
                    free.insert(x.clone());
                }
            }
            Part::BindVar(x) => {
                bound.insert(x);
            }
            Part::Cap(Cap::Fut(_)) | Part::BindName(_) => {}
        });
        free
    }

    /// Free names `fn(P)` (§1.7); a write capability `φ!` counts as an occurrence of `φ`.
    pub fn free_names(&self) -> BTreeSet<Name> {
        let (mut bound, mut free) = (BTreeSet::new(), BTreeSet::new());
        self.walk(&mut |part| match part {
            Part::Term(t) => {
                t.any_subterm(true, |u| {
                    if let Term::Name(n) | Term::End(n, _) = u {
                        if !bound.contains(n) {
                            free.insert(n.clone());
                        }
                    }
                    false
                });
            }
            Part::Cap(Cap::Fut(n)) => {
                if !bound.contains(n) {
                    free.insert(n.clone());
                }
            }
            Part::BindName(n) => {
                bound.insert(n);
            }
            Part::Cap(Cap::Var(_)) | Part::BindVar(_) => {}
        });
        free
    }

    /// Calls `f` on the terms, the capabilities and the binders of the process, in the order
    /// in which [`Proc::map`] meets them, without building anything and without recursion.
    pub fn walk<'a>(&'a self, f: &mut dyn FnMut(Part<'a>)) {
        let mut todo = vec![self];
        while let Some(p) = todo.pop() {
            match p {
                Proc::Nil => {}
                Proc::Act(a, rest) => {
                    a.walk(f);
                    todo.push(rest);
                }
                Proc::If(q, p1, p2) => {
                    q.args.iter().for_each(|t| f(Part::Term(t)));
                    todo.push(p2);
                    todo.push(p1);
                }
                Proc::Par(p1, p2) => {
                    todo.push(p2);
                    todo.push(p1);
                }
                Proc::On(k, x, ys, p1, p2) => {
                    f(Part::Term(k));
                    f(Part::BindVar(x));
                    ys.iter().for_each(|y| f(Part::BindVar(y)));
                    todo.push(p2);
                    todo.push(p1);
                }
                Proc::NewChan(n, _, _, rest) | Proc::NewFut(n, _, rest) => {
                    f(Part::BindName(n));
                    todo.push(rest);
                }
                Proc::Exists(x, _, rest) => {
                    f(Part::BindVar(x));
                    todo.push(rest);
                }
            }
        }
    }

    /// The names that occur in the process other than as the channel of a send: what a task
    /// may receive on, wait for, or hand on.
    pub fn collect_names_not_sent_on(&self, out: &mut BTreeSet<Name>) {
        let mut todo = vec![self];
        while let Some(p) = todo.pop() {
            match p {
                Proc::Nil => {}
                Proc::Act(a, rest) => {
                    match a {
                        Action::Send(_, t, _) => t.collect_names(out),
                        a => a.walk(&mut |part| {
                            if let Part::Term(t) = part {
                                t.collect_names(out);
                            }
                        }),
                    }
                    todo.push(rest);
                }
                Proc::If(q, a, b) => {
                    q.args.iter().for_each(|t| t.collect_names(out));
                    todo.push(a);
                    todo.push(b);
                }
                Proc::On(k, _, _, a, b) => {
                    k.collect_names(out);
                    todo.push(a);
                    todo.push(b);
                }
                Proc::Par(a, b) => {
                    todo.push(a);
                    todo.push(b);
                }
                Proc::NewChan(_, _, _, rest) | Proc::NewFut(_, _, rest) | Proc::Exists(_, _, rest) => {
                    todo.push(rest)
                }
            }
        }
    }

    /// Calls `f` on the procedure of every call, spawn and group in the process.
    pub fn walk_calls(&self, f: &mut dyn FnMut(&Symbol)) {
        let mut todo = vec![self];
        while let Some(p) = todo.pop() {
            match p {
                Proc::Nil => {}
                Proc::Act(a, rest) => {
                    if let Action::Call(q, _) | Action::Spawn(q, _) | Action::Group(_, q, _) = a {
                        f(q);
                    }
                    todo.push(rest);
                }
                Proc::If(_, a, b) | Proc::Par(a, b) | Proc::On(_, _, _, a, b) => {
                    todo.push(a);
                    todo.push(b);
                }
                Proc::NewChan(_, _, _, rest) | Proc::NewFut(_, _, rest) | Proc::Exists(_, _, rest) => {
                    todo.push(rest)
                }
            }
        }
    }

    /// Every construct of specification v0.13 in the process, by kind, in the words of
    /// [`Proc::v013_feature`].
    pub fn v013_features(&self) -> Vec<&'static str> {
        let mut out = Vec::new();
        let mut add = |w: &'static str| {
            if !out.contains(&w) {
                out.push(w);
            }
        };
        self.walk(&mut |part| {
            if let Part::Term(t) = part {
                if t.any_subterm(true, |u| matches!(u, Term::End(..))) {
                    add("a channel end");
                }
            }
        });
        let mut todo = vec![self];
        while let Some(p) = todo.pop() {
            match p {
                Proc::Nil => {}
                Proc::Act(a, rest) => {
                    match a {
                        Action::Send(_, _, ws) if !ws.is_empty() => add("a capability in a message"),
                        Action::Recv(_, _, ys) if !ys.is_empty() => add("a capability in a message"),
                        Action::Group(..) => add("a group"),
                        _ => {}
                    }
                    todo.push(rest);
                }
                Proc::On(_, _, ys, a, b) => {
                    add("a conditional receive `on`");
                    if !ys.is_empty() {
                        add("a capability in a message");
                    }
                    todo.push(a);
                    todo.push(b);
                }
                Proc::If(_, a, b) | Proc::Par(a, b) => {
                    todo.push(a);
                    todo.push(b);
                }
                Proc::NewChan(_, msg, _, rest) => {
                    if !msg.caps.is_empty() {
                        add("a channel whose messages carry capabilities");
                    }
                    if let Some(w) = msg.value.v013_feature() {
                        add(w);
                    }
                    todo.push(rest);
                }
                Proc::NewFut(_, ty, rest) | Proc::Exists(_, ty, rest) => {
                    if let Some(w) = ty.v013_feature() {
                        add(w);
                    }
                    todo.push(rest);
                }
            }
        }
        out
    }

    /// The first construct of specification v0.13 in the process, if any (§1.2, §1.3,
    /// §1.5): an end `c⁺` or `c⁻`, a type `snd`, `rcv` or one whose messages carry
    /// capabilities, a capability in a message, a conditional receive `on`, a group, or a
    /// type of the prelude of v0.13. `None` for a process of v0.12.
    pub fn v013_feature(&self) -> Option<&'static str> {
        let mut found = None;
        self.walk(&mut |part| {
            if let (None, Part::Term(t)) = (found, part) {
                if t.any_subterm(true, |u| matches!(u, Term::End(..))) {
                    found = Some("a channel end");
                }
            }
        });
        if found.is_some() {
            return found;
        }
        let mut todo = vec![self];
        while let Some(p) = todo.pop() {
            match p {
                Proc::Nil => {}
                Proc::Act(a, rest) => {
                    match a {
                        Action::Send(_, _, ws) if !ws.is_empty() => return Some("a capability in a message"),
                        Action::Recv(_, _, ys) if !ys.is_empty() => return Some("a capability in a message"),
                        Action::Group(..) => return Some("a group"),
                        _ => {}
                    }
                    todo.push(rest);
                }
                Proc::On(..) => return Some("a conditional receive `on`"),
                Proc::If(_, a, b) | Proc::Par(a, b) => {
                    todo.push(a);
                    todo.push(b);
                }
                Proc::NewChan(_, msg, _, rest) => {
                    if !msg.caps.is_empty() {
                        return Some("a channel whose messages carry capabilities");
                    }
                    if let Some(what) = msg.value.v013_feature() {
                        return Some(what);
                    }
                    todo.push(rest);
                }
                Proc::NewFut(_, ty, rest) | Proc::Exists(_, ty, rest) => {
                    if let Some(what) = ty.v013_feature() {
                        return Some(what);
                    }
                    todo.push(rest);
                }
            }
        }
        None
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
    /// Whether the goal has a negated call or an aggregate (v0.12, §1.4).
    pub fn has_negation_or_aggregate(&self) -> bool {
        let mut g = self;
        loop {
            match g {
                Goal::True => return false,
                Goal::Not(..) | Goal::Agg(..) => return true,
                Goal::Unify(_, _, rest) | Goal::Call(_, rest) | Goal::Exists(_, _, rest) => g = &**rest,
            }
        }
    }

    /// How many goals are nested in this one, itself included, counted without recursion.
    pub fn depth(&self) -> usize {
        let mut depth = 0;
        let mut g = self;
        loop {
            depth += 1;
            match g {
                Goal::True => return depth,
                Goal::Unify(_, _, rest)
                | Goal::Call(_, rest)
                | Goal::Exists(_, _, rest)
                | Goal::Not(_, rest)
                | Goal::Agg(_, rest) => g = &**rest,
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
                Goal::Unify(_, _, rest)
                | Goal::Call(_, rest)
                | Goal::Exists(_, _, rest)
                | Goal::Not(_, rest)
                | Goal::Agg(_, rest) => {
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
                Proc::If(_, a, b) | Proc::Par(a, b) | Proc::On(_, _, _, a, b) => {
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
                Proc::If(_, a, b) | Proc::Par(a, b) | Proc::On(_, _, _, a, b) => {
                    stack.push(std::mem::replace(&mut **a, Proc::Nil));
                    stack.push(std::mem::replace(&mut **b, Proc::Nil));
                }
            }
        }
    }
}
