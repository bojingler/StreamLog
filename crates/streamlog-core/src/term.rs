//! Types, terms, values and the canonical order `≺` (spec §1.2, §1.3, §1.9).

use crate::Integer;
use crate::ids::{Name, Symbol, Var};
use crate::rat::{Number, Rational};
use crate::sets::{self, Elems, beside};
use std::cmp::Ordering;
use std::collections::{BTreeSet, HashMap, HashSet};
use std::hash::{Hash, Hasher};
use std::sync::Arc;

/// Value types `τ` (§1.2), with type parameters (§1.9).
#[derive(Clone, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub enum Ty {
    Int,
    Rat,
    Str,
    /// An instance `δ(τ₁,…,τₙ)` of a data declaration; no arguments for a declaration
    /// without parameters.
    Data(Symbol, Vec<Ty>),
    /// A type parameter (§1.9): its name as written without the mark, and whether it is
    /// name-free (`⋄α`). The mark is part of the spelling: `α` and `⋄α` are different.
    Param(Symbol, bool),
    /// `ch(μ)`, `snd(μ)` or `rcv(μ)` (§1.2, v0.13): which ends the type gives, and the
    /// message type `μ = τ ; prom(σ₁), …, prom(σₙ)` as `[τ, σ₁, …, σₙ]` (never empty; just
    /// `[τ]` for a message that is a value).
    Ch(Ends, Vec<Ty>),
    Fut(Box<Ty>),
    Set(Box<Ty>),
    /// An unknown of type inference: the checker and the KL1 front-end use it while they
    /// work out the instances of a unit. It never occurs in a program or in a state.
    Meta(u32),
}

/// A message type `μ = τ ; prom(σ₁), …, prom(σₙ)` (§1.2, v0.13): the value type of the
/// messages and the types of the capabilities each carries (none for a value message, the
/// channel type of v0.12).
#[derive(Clone, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub struct Msg {
    pub value: Ty,
    pub caps: Vec<Ty>,
}

impl Msg {
    /// A message that is a value: `μ = τ`.
    pub fn value(t: Ty) -> Msg {
        Msg { value: t, caps: Vec::new() }
    }
    /// The channel type with the given ends and this message type.
    pub fn chan(&self, ends: Ends) -> Ty {
        let mut msg = Vec::with_capacity(1 + self.caps.len());
        msg.push(self.value.clone());
        msg.extend(self.caps.iter().cloned());
        Ty::Ch(ends, msg)
    }
    /// The message type of a channel type.
    pub fn of(ty: &Ty) -> Option<(Ends, Msg)> {
        match ty {
            Ty::Ch(e, msg) if !msg.is_empty() => {
                Some((*e, Msg { value: msg[0].clone(), caps: msg[1..].to_vec() }))
            }
            _ => None,
        }
    }
    /// Maps every type in it.
    pub fn map_tys(&self, f: &mut dyn FnMut(&Ty) -> Ty) -> Msg {
        Msg { value: f(&self.value), caps: self.caps.iter().map(f).collect() }
    }
}

/// Which ends a channel type gives (§1.2, v0.13): `ch(μ)` both, through the channel's one
/// name; `snd(μ)` the send end; `rcv(μ)` the receive end.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub enum Ends {
    Both,
    Send,
    Recv,
}

impl Ends {
    /// `ch`, `snd` or `rcv`.
    pub fn word(self) -> &'static str {
        match self {
            Ends::Both => "ch",
            Ends::Send => "snd",
            Ends::Recv => "rcv",
        }
    }
}

/// One end of a channel, `c⁺` or `c⁻` (§1.3, v0.13).
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub enum Pole {
    /// `c⁺`, the send end
    Send,
    /// `c⁻`, the receive end
    Recv,
}

impl Pole {
    /// The type of channel this end gives.
    pub fn ends(self) -> Ends {
        match self {
            Pole::Send => Ends::Send,
            Pole::Recv => Ends::Recv,
        }
    }
    /// `⁺` or `⁻`.
    pub fn mark(self) -> &'static str {
        match self {
            Pole::Send => "⁺",
            Pole::Recv => "⁻",
        }
    }
    /// `^+` or `^-`.
    pub fn ascii(self) -> &'static str {
        match self {
            Pole::Send => "^+",
            Pole::Recv => "^-",
        }
    }
}

impl Ty {
    /// `ch(τ)`, the channel type of v0.12: both ends, messages that are values.
    pub fn ch(t: Ty) -> Ty {
        Ty::Ch(Ends::Both, vec![t])
    }
    /// A channel type with given ends and message type `[τ, σ₁, …]`.
    pub fn chan(ends: Ends, msg: Vec<Ty>) -> Ty {
        debug_assert!(!msg.is_empty());
        Ty::Ch(ends, msg)
    }
    /// The value type of the messages of a channel type.
    pub fn payload(&self) -> Option<&Ty> {
        match self {
            Ty::Ch(_, msg) => msg.first(),
            _ => None,
        }
    }
    /// The types of the capabilities a message of a channel type carries.
    pub fn msg_caps(&self) -> &[Ty] {
        match self {
            Ty::Ch(_, msg) if !msg.is_empty() => &msg[1..],
            _ => &[],
        }
    }
    pub fn fut(t: Ty) -> Ty {
        Ty::Fut(Box::new(t))
    }
    pub fn set(t: Ty) -> Ty {
        Ty::Set(Box::new(t))
    }
    /// The data type `d` of a declaration without parameters.
    pub fn data(d: &str) -> Ty {
        Ty::Data(Symbol::new(d), Vec::new())
    }
    /// The prelude type `list(τ)` (§1.9).
    pub fn list(t: Ty) -> Ty {
        Ty::Data(Symbol::new("list"), vec![t])
    }

    /// The types directly below this one.
    pub fn children(&self) -> &[Ty] {
        match self {
            Ty::Data(_, args) | Ty::Ch(_, args) => args,
            Ty::Fut(t) | Ty::Set(t) => std::slice::from_ref(&**t),
            Ty::Int | Ty::Rat | Ty::Str | Ty::Param(..) | Ty::Meta(_) => &[],
        }
    }

    /// Whether `f` holds of the type or of a type in it.
    pub fn any(&self, f: &mut impl FnMut(&Ty) -> bool) -> bool {
        f(self) || self.children().iter().any(|t| t.any(f))
    }

    /// Closed: no type parameter occurs in it (§1.2).
    pub fn is_closed(&self) -> bool {
        !self.any(&mut |t| matches!(t, Ty::Param(..)))
    }

    /// The type parameters that occur in it, in order of first occurrence.
    pub fn params_into(&self, out: &mut Vec<(Symbol, bool)>) {
        self.any(&mut |t| {
            if let Ty::Param(a, nf) = t {
                if !out.iter().any(|(b, m)| b == a && m == nf) {
                    out.push((a.clone(), *nf));
                }
            }
            false
        });
    }

    /// Replaces the parameters for which `f` gives a type, and the unknowns for which `g`
    /// gives one.
    pub fn map(&self, f: &mut impl FnMut(&Ty) -> Option<Ty>) -> Ty {
        if let Some(t) = f(self) {
            return t;
        }
        match self {
            Ty::Data(d, args) => Ty::Data(d.clone(), args.iter().map(|t| t.map(f)).collect()),
            Ty::Ch(e, msg) => Ty::Ch(*e, msg.iter().map(|t| t.map(f)).collect()),
            Ty::Fut(t) => Ty::fut(t.map(f)),
            Ty::Set(t) => Ty::set(t.map(f)),
            other => other.clone(),
        }
    }

    /// `std::error`, the type of the errors of v0.13 (§1.9).
    pub fn error() -> Ty {
        Ty::Data(Symbol::new("std::error"), Vec::new())
    }

    /// `std::outcome`, what a group reports (§1.9, v0.13).
    pub fn outcome() -> Ty {
        Ty::Data(Symbol::new("std::outcome"), Vec::new())
    }

    /// The first construct of specification v0.13 in the type, if any: an end type `snd` or
    /// `rcv`, a message type with capabilities, or a type of the prelude of v0.13
    /// (`std::outcome`, `std::error`).
    pub fn v013_feature(&self) -> Option<&'static str> {
        let mut found = None;
        self.any(&mut |t| {
            found = match t {
                Ty::Ch(Ends::Send | Ends::Recv, _) => Some("an end type `snd` or `rcv`"),
                Ty::Ch(_, msg) if msg.len() > 1 => Some("a channel whose messages carry capabilities"),
                Ty::Data(d, _) if d.as_str().starts_with("std::") => {
                    Some("the type `std::outcome` or `std::error`")
                }
                _ => None,
            };
            found.is_some()
        });
        found
    }

    /// The type under an instance substitution, given as parameter–type pairs (§1.9).
    pub fn instantiate(&self, sigma: &[((Symbol, bool), Ty)]) -> Ty {
        if sigma.is_empty() {
            return self.clone();
        }
        self.map(&mut |t| match t {
            Ty::Param(a, nf) => sigma.iter().find(|((b, m), _)| b == a && m == nf).map(|(_, t)| t.clone()),
            _ => None,
        })
    }
}

/// Argument modes (§0 item 3): `+` input, ground at call; `−` output, ground on success.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub enum Mode {
    In,
    Out,
}

/// Parameter types `ρ` of procedures (§1.2): a moded value type or a linear write capability.
#[derive(Clone, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub enum ParamTy {
    Val(Mode, Ty),
    Prom(Ty),
}

/// A constructor or constant of a data type. `idx` is its position in the declaration
/// `data δ = …`, which is what the canonical order compares (§1.2).
#[derive(Clone, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub struct Ctor {
    pub name: Symbol,
    pub idx: u32,
}

/// Terms (§1.3). A constant of a data type is a `Ctor` with no arguments.
///
/// A term may be as deep as memory allows: a list of a million elements is a term a million
/// deep. So nothing that looks at subterms recurses: `Clone`, `PartialEq`, `Ord`, `Hash`,
/// `Debug`, `Drop`, the canonical order and the methods below keep their work on a stack
/// in the heap (a recursive version overflows the thread's stack). `Ord` is the order a
/// derived implementation would give, which is not `≺` (see [`canon_cmp`]).
pub enum Term {
    Var(Var),
    Int(Integer),
    /// A rational that is not an integer (§1.2). The rationals that are integers are
    /// `Int`: one value, one term.
    Rat(Arc<Rational>),
    Str(Arc<str>),
    Ctor(Ctor, Args),
    Name(Name),
    /// An end `c⁺` or `c⁻` of the channel `c` (§1.3, v0.13): a name of its own, like `c`.
    End(Name, Pole),
    /// A set value: ascending in `≺`, without duplicates, elements name-free values.
    /// Construct with [`Term::set`].
    Set(Elems),
    /// The internal tuple constructor `tup` of §3.4. Never written in a program.
    Tup(Args),
    /// A type ascription `(t : τ)` (§1.3). It exists only in the annotated view of a program
    /// that the checker reads (`Program::annotated`); the program that runs has none.
    Asc(Box<(Term, Ty)>),
}

/// The arguments of a constructor application or a tuple, shared: a copy of a term counts one
/// reference and copies no argument, however large they are. So taking a list apart, element by
/// element, takes time in its length; with arguments of its own, every rest of the list was
/// copied, and a walk down a list from a message or a built-in took the square (until 0.4.5).
/// Arguments are never changed, so nobody can see the sharing, and they know from the start
/// whether a variable or a name occurs in them: whoever looks for one passes by a value without
/// any in one step.
///
/// No arguments are no allocation: constants are made and copied everywhere, and one shared
/// count for all of them would be written by every worker.
#[derive(Clone, Default)]
pub struct Args {
    terms: Option<Arc<[Term]>>,
    /// A variable occurs in them.
    vars: bool,
    /// The name of a channel or a future, or an end, occurs in them. The elements of set values
    /// do not count: they are name-free (§1.2).
    names: bool,
}

impl Args {
    pub fn as_slice(&self) -> &[Term] {
        self
    }

    /// Lets go of the arguments; if no other term shares them, moves the deep ones to `into` first.
    fn take_unshared(&mut self, into: &mut Vec<Term>) {
        if let Some(mut args) = self.terms.take() {
            if let Some(args) = Arc::get_mut(&mut args) {
                take_deep(args, into);
            }
        }
    }

    /// Whether another term shares them.
    fn has_other_owners(&self) -> bool {
        self.terms.as_ref().is_some_and(|terms| Arc::strong_count(terms) > 1)
    }

    /// Whether these are the same arguments in memory, and so equal.
    pub fn same(&self, other: &Args) -> bool {
        match (&self.terms, &other.terms) {
            (Some(a), Some(b)) => Arc::ptr_eq(a, b),
            (None, None) => true,
            _ => false,
        }
    }
}

impl std::ops::Deref for Args {
    type Target = [Term];
    fn deref(&self) -> &[Term] {
        self.terms.as_deref().unwrap_or(&[])
    }
}

impl From<Vec<Term>> for Args {
    fn from(args: Vec<Term>) -> Args {
        if args.is_empty() {
            return Args::default();
        }
        let (vars, names) = (args.iter().any(Term::has_vars), args.iter().any(Term::has_names));
        Args { terms: Some(Arc::from(args)), vars, names }
    }
}

impl FromIterator<Term> for Args {
    fn from_iter<I: IntoIterator<Item = Term>>(args: I) -> Args {
        Args::from(args.into_iter().collect::<Vec<Term>>())
    }
}

impl<'a> IntoIterator for &'a Args {
    type Item = &'a Term;
    type IntoIter = std::slice::Iter<'a, Term>;
    fn into_iter(self) -> Self::IntoIter {
        self.iter()
    }
}

impl Term {
    /// The integer `n`.
    pub fn int(n: impl Into<Integer>) -> Term {
        Term::Int(n.into())
    }

    /// The number as a value of type `rat`: an `Int` if it is an integer.
    pub fn number(n: Number) -> Term {
        match n {
            Number::Int(i) => Term::Int(i),
            Number::Rat(q) => Term::Rat(Arc::new(q)),
        }
    }

    /// The number this value is, if it is one.
    pub fn as_number(&self) -> Option<Number> {
        match self {
            Term::Int(i) => Some(Number::Int(i.clone())),
            Term::Rat(q) => Some(Number::Rat((**q).clone())),
            _ => None,
        }
    }

    /// The ascription `(t : τ)`.
    pub fn asc(t: Term, ty: Ty) -> Term {
        Term::Asc(Box::new((t, ty)))
    }

    /// The term with its ascriptions removed (§1.3): what §3 runs.
    pub fn strip(&self) -> Term {
        if !self.any_subterm(true, |t| matches!(t, Term::Asc(_))) {
            return self.clone();
        }
        // Recursion here is as deep as ascriptions are nested, not as deep as the term.
        self.rebuild(&mut |t| match t {
            Term::Asc(b) => Some(b.0.strip()),
            Term::Set(elems) => Some(Term::set(elems.iter().map(Term::strip).collect())),
            Term::Ctor(..) | Term::Tup(_) => None,
            atom => Some(atom.clone_atom()),
        })
    }

    /// Builds the canonical set value of the given elements (§1.3).
    pub fn set(mut elems: Vec<Term>) -> Term {
        // The answers of a query mostly are in order already: one look at each says so.
        if !elems.is_sorted_by(|a, b| canon_cmp(a, b) == Ordering::Less) {
            elems.sort_by(canon_cmp);
            elems.dedup();
        }
        Term::Set(elems.into())
    }

    pub fn constant(name: &str, idx: u32) -> Term {
        Term::Ctor(Ctor { name: Symbol::new(name), idx }, Args::default())
    }

    /// Whether a variable occurs in the term; in a set value there is none.
    fn has_vars(&self) -> bool {
        match self {
            Term::Var(_) => true,
            Term::Ctor(_, args) | Term::Tup(args) => args.vars,
            Term::Asc(b) => b.0.has_vars(),
            _ => false,
        }
    }

    /// Whether a name or an end occurs in the term, the elements of set values aside.
    fn has_names(&self) -> bool {
        match self {
            Term::Name(_) | Term::End(..) => true,
            Term::Ctor(_, args) | Term::Tup(args) => args.names,
            Term::Asc(b) => b.0.has_names(),
            _ => false,
        }
    }

    /// Ground: contains no variables (§1.3). Values are ground terms.
    pub fn is_ground(&self) -> bool {
        !self.has_vars()
    }

    pub fn collect_vars(&self, out: &mut BTreeSet<Var>) {
        self.all_vars(|x| {
            out.insert(x.clone());
            true
        });
    }

    /// Calls `f` on every name and every end in a value, from left to right. Set values are
    /// name-free and passed by, as is everything else without a name in it. In a long value,
    /// names in a part that occurs again may be given once only (see [`Parts`]).
    pub fn each_name(&self, mut f: impl FnMut(&Term)) {
        if !self.has_names() {
            return;
        }
        // Only terms with a name in them come here, so no set value does.
        let mut parts = Parts::default();
        let mut stack = vec![self];
        while let Some(t) = stack.pop() {
            match t {
                Term::Name(_) | Term::End(..) => f(t),
                Term::Asc(b) => stack.push(&b.0),
                t if !parts.enter(t) => {}
                t => stack.extend(t.args().iter().rev().filter(|u| u.has_names())),
            }
        }
    }

    pub fn vars(&self) -> BTreeSet<Var> {
        let mut out = BTreeSet::new();
        self.collect_vars(&mut out);
        out
    }

    pub fn collect_names(&self, out: &mut BTreeSet<Name>) {
        self.any_subterm(true, |t| {
            if let Term::Name(n) | Term::End(n, _) = t {
                out.insert(n.clone());
            }
            false
        });
    }

    /// A name-free value: a ground term in which no channel or future name occurs (§1.2).
    pub fn is_name_free_value(&self) -> bool {
        !self.any_subterm(true, |t| matches!(t, Term::Var(_) | Term::Name(_) | Term::End(..)))
    }

    pub fn occurs(&self, x: &Var) -> bool {
        !self.all_vars(|y| y != x)
    }

    /// Replaces variables by `f`, called on them from left to right. Set values contain no
    /// variables and are shared.
    pub fn map_vars(&self, f: &mut dyn FnMut(&Var) -> Term) -> Term {
        self.rebuild(&mut |t| match t {
            Term::Var(x) => Some(f(x)),
            t if !t.has_vars() => Some(t.clone()),
            Term::Ctor(..) | Term::Tup(_) => None,
            atom => Some(atom.clone_atom()),
        })
    }

    /// Replaces names by `f`, called on them from left to right. Set values are name-free
    /// and are shared.
    pub fn map_names(&self, f: &mut dyn FnMut(&Name) -> Name) -> Term {
        self.rebuild(&mut |t| match t {
            Term::Name(n) => Some(Term::Name(f(n))),
            Term::End(n, p) => Some(Term::End(f(n), *p)),
            t if !t.has_names() => Some(t.clone()),
            Term::Ctor(..) | Term::Tup(_) => None,
            atom => Some(atom.clone_atom()),
        })
    }

    /// The arguments of a constructor application or a tuple, the elements of a set value,
    /// and nothing for any other term.
    pub fn subterms(&self) -> sets::Terms<'_> {
        match self {
            Term::Set(elems) => elems.iter(),
            other => other.args().into(),
        }
    }

    /// The arguments of a constructor application or a tuple, and nothing for any other term, a set value among them.
    fn args(&self) -> &[Term] {
        match self {
            Term::Ctor(_, args) | Term::Tup(args) => &args[..],
            Term::Asc(b) => std::slice::from_ref(&b.0),
            Term::Var(_)
            | Term::Int(_)
            | Term::Rat(_)
            | Term::Str(_)
            | Term::Name(_)
            | Term::End(..)
            | Term::Set(_) => &[],
        }
    }

    /// Where the subterms are in memory. It tells two terms that have some apart, unless they share them.
    pub fn place(&self) -> usize {
        match self {
            Term::Set(elems) => elems.address(),
            other => other.args().as_ptr() as usize,
        }
    }

    /// Whether `f` holds of every variable of the term; set values have none. In a long term, the
    /// variables of a part that occurs again may be asked about once only ([`Parts`]). Nothing is
    /// allocated for a term without a constructor application or a tuple in it.
    pub fn all_vars(&self, mut f: impl FnMut(&Var) -> bool) -> bool {
        if let Term::Var(x) = self {
            return f(x);
        }
        if !self.has_vars() {
            return true;
        }
        let mut parts = Parts::default();
        let mut stack: Vec<&Term> = vec![self];
        while let Some(t) = stack.pop() {
            match t {
                Term::Var(x) if !f(x) => return false,
                Term::Var(_) => {}
                t if !parts.enter(t) => {}
                t => stack.extend(t.args().iter().rev().filter(|u| u.has_vars())),
            }
        }
        true
    }

    /// Whether `f` holds of the term or of a subterm, visited in pre-order from left to right
    /// until `f` holds. The elements of set values are visited only if `into_sets`. In a long
    /// term, the subterms of a part that occurs again may be visited once only (see
    /// [`Parts`]): `f` said no to all of them, and would say it again. A term
    /// without subterms is looked at without allocating: most are variables, names and
    /// constants, and the checker and the validator look at every term of a process.
    pub fn any_subterm(&self, into_sets: bool, mut f: impl FnMut(&Term) -> bool) -> bool {
        if f(self) {
            return true;
        }
        let mut parts = Parts::default();
        let mut stack: Vec<&Term> = match self {
            Term::Ctor(..) | Term::Tup(_) | Term::Asc(_) => self.args().iter().rev().collect(),
            Term::Set(elems) if into_sets => elems.iter().rev().collect(),
            _ => return false,
        };
        while let Some(t) = stack.pop() {
            if f(t) {
                return true;
            }
            match t {
                t if !parts.enter(t) => {}
                Term::Ctor(_, args) | Term::Tup(args) => stack.extend(args.iter().rev()),
                Term::Set(elems) if into_sets => {
                    parts.enter_set(elems, || (), |piece| stack.extend(piece.iter().rev()))
                }
                Term::Asc(b) => stack.push(&b.0),
                _ => {}
            }
        }
        false
    }

    /// A copy of a term that is neither a constructor application nor a tuple: nothing in it
    /// is copied but reference counts.
    fn clone_atom(&self) -> Term {
        match self {
            Term::Var(x) => Term::Var(x.clone()),
            Term::Int(n) => Term::Int(n.clone()),
            Term::Rat(q) => Term::Rat(q.clone()),
            Term::Str(s) => Term::Str(s.clone()),
            Term::Name(n) => Term::Name(n.clone()),
            Term::End(n, p) => Term::End(n.clone(), *p),
            Term::Set(elems) => Term::Set(elems.clone()),
            Term::Ctor(..) | Term::Tup(_) | Term::Asc(_) => self.clone(),
        }
    }

    /// Rebuilds the term bottom-up. `leaf` is called on the term and its subterms in pre-order
    /// from left to right and gives the replacement of a subterm, or `None` for a
    /// constructor application or a tuple, which is rebuilt from its rebuilt arguments. `leaf`
    /// gives the same replacement for the same subterm: in a long term, a part that occurs
    /// again is rebuilt once and shared again, or a term of a few shared parts would come back
    /// written out ([`Parts`]).
    fn rebuild(&self, leaf: &mut dyn FnMut(&Term) -> Option<Term>) -> Term {
        enum Step<'a> {
            Visit(&'a Term),
            Ctor(&'a Ctor, &'a Args),
            Tup(&'a Args),
            Asc(&'a Ty),
        }
        let mut entered = 0;
        let mut rebuilt: HashMap<usize, Args> = HashMap::new();
        let mut steps = vec![Step::Visit(self)];
        let mut built: Vec<Term> = Vec::new();
        while let Some(step) = steps.pop() {
            match step {
                Step::Visit(t) => {
                    if let Some(r) = leaf(t) {
                        built.push(r);
                        continue;
                    }
                    let known = |args: &Args| rebuilt.get(&(args.as_ptr() as usize)).cloned();
                    let args = match t {
                        Term::Ctor(c, args) => {
                            if let Some(args) = known(args) {
                                built.push(Term::Ctor(c.clone(), args));
                                continue;
                            }
                            steps.push(Step::Ctor(c, args));
                            args
                        }
                        Term::Tup(args) => {
                            if let Some(args) = known(args) {
                                built.push(Term::Tup(args));
                                continue;
                            }
                            steps.push(Step::Tup(args));
                            args
                        }
                        Term::Asc(b) => {
                            steps.push(Step::Asc(&b.1));
                            steps.push(Step::Visit(&b.0));
                            continue;
                        }
                        atom => {
                            built.push(atom.clone_atom());
                            continue;
                        }
                    };
                    entered += 1;
                    steps.extend(args.iter().rev().map(Step::Visit));
                }
                Step::Ctor(_, args) | Step::Tup(args) => {
                    let new = Args::from(built.split_off(built.len() - args.len()));
                    if entered > SHARING_AFTER && args.has_other_owners() {
                        rebuilt.insert(args.as_ptr() as usize, new.clone());
                    }
                    built.push(match step {
                        Step::Ctor(c, _) => Term::Ctor(c.clone(), new),
                        _ => Term::Tup(new),
                    });
                }
                Step::Asc(ty) => {
                    let t = built.pop().expect("the ascribed term was built");
                    built.push(Term::asc(t, ty.clone()));
                }
            }
        }
        built.pop().unwrap_or(Term::Int(Integer::ZERO))
    }

    /// Whether something else holds the arguments or elements of this term as well.
    fn has_other_owners(&self) -> bool {
        match self {
            Term::Ctor(_, args) | Term::Tup(args) => args.has_other_owners(),
            Term::Set(elems) => elems.has_other_owners(),
            _ => false,
        }
    }

    pub(crate) fn is_compound(&self) -> bool {
        match self {
            Term::Ctor(_, args) | Term::Tup(args) => !args.is_empty(),
            Term::Set(elems) => !elems.is_empty(),
            Term::Asc(_) => true,
            Term::Var(_) | Term::Int(_) | Term::Rat(_) | Term::Str(_) | Term::Name(_) | Term::End(..) => {
                false
            }
        }
    }

    /// Whether dropping the term goes further down than to its subterms.
    fn is_deep(&self) -> bool {
        match self {
            // In this order: of arguments that another term has, too, none is looked at.
            Term::Ctor(_, args) | Term::Tup(args) => {
                !args.has_other_owners() && args.iter().any(Term::is_compound)
            }
            Term::Set(elems) => elems.any_unshared(Term::is_compound),
            Term::Asc(b) => b.0.is_compound(),
            _ => false,
        }
    }

    /// The position of the variant in the declaration, which a derived `Ord` compares first.
    fn variant(&self) -> u8 {
        match self {
            Term::Var(_) => 0,
            Term::Int(_) => 1,
            Term::Str(_) => 2,
            Term::Ctor(..) => 3,
            Term::Name(_) => 4,
            Term::Set(_) => 5,
            Term::Tup(_) => 6,
            Term::Rat(_) => 7,
            Term::End(..) => 9,
            Term::Asc(_) => 8,
        }
    }
}

impl Clone for Term {
    /// Copies nothing of what is below the term but reference counts (see [`Args`]).
    fn clone(&self) -> Term {
        match self {
            Term::Ctor(c, args) => Term::Ctor(c.clone(), args.clone()),
            Term::Tup(args) => Term::Tup(args.clone()),
            // Ascriptions are in the checker's view of a program only, and nested as deep as
            // somebody wrote them.
            Term::Asc(b) => Term::Asc(b.clone()),
            atom => atom.clone_atom(),
        }
    }
}

/// Drops the terms, but moves those that are deep to `into`, the first one last: it is then dropped first, and of
/// a list the element before the rest, so that not every element waits there for the end of the list. Each
/// is gone to once: in a large set that is most of the work.
fn take_deep(terms: &mut [Term], into: &mut Vec<Term>) {
    for t in terms.iter_mut().rev() {
        let t = std::mem::replace(t, Term::Int(Integer::ZERO));
        if t.is_deep() {
            into.push(t);
        }
    }
}

impl Drop for Term {
    /// Most terms are atoms, or have only atoms below them, or somebody else has them too: then there is nothing to do here.
    #[inline]
    fn drop(&mut self) {
        if self.is_compound() && self.is_deep() {
            release(self);
        }
    }
}

/// Moves the deep subterms of a term to a stack in the heap before they are dropped, so
/// that dropping a long list does not recurse once per element. All others are dropped where they are: the
/// stack takes memory, at a moment at which a program may have none to give.
#[inline(never)]
fn release(t: &mut Term) {
    fn take_subterms(t: &mut Term, into: &mut Vec<Term>) {
        match t {
            // Arguments and set values shared with another term are not dropped here.
            Term::Ctor(_, args) | Term::Tup(args) => args.take_unshared(into),
            Term::Set(elems) => elems.unshared().for_each(|elems| take_deep(elems, into)),
            Term::Asc(b) => take_deep(std::slice::from_mut(&mut b.0), into),
            Term::Var(_) | Term::Int(_) | Term::Rat(_) | Term::Str(_) | Term::Name(_) | Term::End(..) => {}
        }
    }
    let mut stack = Vec::new();
    take_subterms(t, &mut stack);
    while let Some(mut t) = stack.pop() {
        take_subterms(&mut t, &mut stack);
        // `t` has no deep subterm left, so dropping it goes two steps down at most.
    }
}

impl PartialEq for Term {
    fn eq(&self, other: &Term) -> bool {
        let mut pairs = Pairs::default();
        let mut stack = vec![(self, other)];
        while let Some((a, b)) = stack.pop() {
            let same = match (a, b) {
                (Term::Var(x), Term::Var(y)) => x == y,
                (Term::Int(x), Term::Int(y)) => x == y,
                (Term::Rat(x), Term::Rat(y)) => x == y,
                (Term::Str(x), Term::Str(y)) => x == y,
                (Term::Name(x), Term::Name(y)) => x == y,
                (Term::End(x, p), Term::End(y, q)) => x == y && p == q,
                (Term::Asc(x), Term::Asc(y)) => x.1 == y.1,
                (Term::Ctor(c, xs), Term::Ctor(d, ys)) => c == d && xs.len() == ys.len(),
                (Term::Tup(xs), Term::Tup(ys)) => xs.len() == ys.len(),
                (Term::Set(xs), Term::Set(ys)) => xs.len() == ys.len(),
                _ => false,
            };
            if !same {
                return false;
            }
            if !a.is_compound() || !pairs.enter(a, b) {
                continue;
            }
            // The first ones last, so that they are looked at first: of a list the element before the rest.
            if let (Term::Set(xs), Term::Set(ys)) = (a, b) {
                let shared = xs.is_cut() || ys.is_cut();
                for (xs, ys) in beside(xs, ys).0.into_iter().rev() {
                    if pairs.enter_beside(xs, ys, shared) {
                        stack.extend(xs.iter().zip(ys).rev());
                    }
                }
            } else {
                stack.extend(a.args().iter().zip(b.args()).rev());
            }
        }
        true
    }
}

impl Eq for Term {}

/// The pairs of terms that a comparison has gone into, so that it goes into none twice.
///
/// A term may hold one part many times and so be small in memory and beyond all measure as a
/// tree: `node(t, t)` made thirty times over has a billion leaves and thirty nodes. Two such
/// terms, made apart, share nothing with each other, and a comparison that forgot where it had
/// been would take the time of the tree. A pair met again needs no second look: the first one
/// either found the parts equal or has ended the comparison, and it is not still going on, since
/// no term is a part of itself.
///
/// Only a part with more than one owner can be met again, except below one that is, and nothing
/// is kept before the comparison has gone into [`SHARING_AFTER`] pairs. So the comparisons
/// that a run makes by the million, of numbers, rows and short terms, pay for a counter.
#[derive(Default)]
struct Pairs {
    entered: usize,
    seen: Option<HashSet<(usize, usize)>>,
}

/// The parts of a term that a walk has gone into, so that it goes into none twice: [`Pairs`]
/// for one term. `K` is what the walk asks about a part besides the part itself, such as the
/// type it must have. The terms must stay as they are while the walk lasts. A part is known by
/// where its arguments are in memory, which is enough: arguments are made for one term and
/// shared by its copies only, so `f(t)` and `g(t)` never have the same.
pub struct Parts<K = ()> {
    entered: usize,
    seen: Option<HashSet<(usize, K)>>,
}

impl<K> Default for Parts<K> {
    fn default() -> Parts<K> {
        Parts { entered: 0, seen: None }
    }
}

impl<K: Hash + Eq> Parts<K> {
    /// Whether to look below `t` with this question: not if the walk is long and has done so.
    pub fn enter_with(&mut self, t: &Term, question: impl FnOnce() -> K) -> bool {
        self.entered += 1;
        if self.entered <= SHARING_AFTER || !t.has_other_owners() {
            return true;
        }
        self.seen.get_or_insert_default().insert((t.place(), question()))
    }

    /// Hands the elements of a set to `each`, a piece at a time, the last one first; but none that another set has too and that was handed over
    /// before with this question.
    pub fn enter_set<'a>(
        &mut self,
        set: &'a Elems,
        question: impl Fn() -> K,
        mut each: impl FnMut(&'a [Term]),
    ) {
        for piece in set.stretches().rev() {
            self.entered += usize::from(set.is_cut());
            if self.entered <= SHARING_AFTER
                || !set.is_cut()
                || self.seen.get_or_insert_default().insert((piece.as_ptr() as usize, question()))
            {
                each(piece);
            }
        }
    }
}

impl<K> Parts<K> {
    /// Whether the walk has gone into so many parts that it remembers them.
    pub(crate) fn is_long(&self) -> bool {
        self.entered > SHARING_AFTER
    }
}

impl Parts {
    /// Whether to look below `t`.
    fn enter(&mut self, t: &Term) -> bool {
        self.enter_with(t, || ())
    }
}

impl<K: Hash + Eq> Parts<K> {
    /// [`Parts::enter_with`] for a walk that also follows the bindings of variables: it comes
    /// back to the term of a variable that occurs twice, although nothing else owns that term.
    pub(crate) fn enter_bound(&mut self, t: &Term, question: impl FnOnce() -> K) -> bool {
        self.entered += 1;
        self.entered <= SHARING_AFTER || self.seen.get_or_insert_default().insert((t.place(), question()))
    }
}

/// How many parts a walk over a term goes into before it begins to remember those it may meet
/// again.
const SHARING_AFTER: usize = 1024;

impl Pairs {
    /// Whether the parts below `a` and `b` are to be compared: not if they are the same in
    /// memory, nor if they have been compared before.
    fn enter(&mut self, a: &Term, b: &Term) -> bool {
        let (x, y) = (a.place(), b.place());
        x != y && self.enter_places((x, y), || a.has_other_owners() || b.has_other_owners())
    }

    /// The same for what lies beside each other in two pieces of sets. It ends where the shorter one does, so where the two begin says all.
    fn enter_beside(&mut self, xs: &[Term], ys: &[Term], shared: bool) -> bool {
        self.enter_places((xs.as_ptr() as usize, ys.as_ptr() as usize), || shared)
    }

    fn enter_places(&mut self, places: (usize, usize), shared: impl FnOnce() -> bool) -> bool {
        self.entered += 1;
        self.entered <= SHARING_AFTER || !shared() || self.seen.get_or_insert_default().insert(places)
    }
}

/// How [`compare`] goes on after looking at two terms.
enum Step<'a> {
    Decided(Ordering),
    /// The terms are equal if these sequences are, compared lexicographically with a proper
    /// prefix being smaller.
    Sequences(&'a [Term], &'a [Term]),
    /// The same for the elements of two sets.
    Sets(&'a Elems, &'a Elems),
}

/// Two sequences that are being compared, and how far.
type Sequences<'a> = (&'a [Term], &'a [Term], usize);

/// Puts the elements of two sets on the stack, piece by piece, the first ones last, and gives those. Only what comes last may be of different
/// length: there the shorter set ends.
#[inline(never)]
fn sets_begin<'a>(
    xs: &'a Elems,
    ys: &'a Elems,
    pairs: &mut Pairs,
    stack: &mut Vec<Sequences<'a>>,
) -> Sequences<'a> {
    if let (Some(xs), Some(ys)) = (xs.whole(), ys.whole()) {
        return (xs, ys, 0);
    }
    let (pieces, (left, right)) = beside(xs, ys);
    stack.push((left, right, 0));
    let pieces = pieces.into_iter().rev().filter(|(xs, ys)| pairs.enter_beside(xs, ys, true));
    stack.extend(pieces.map(|(xs, ys)| (xs, ys, 0)));
    stack.pop().unwrap_or((&[], &[], 0))
}

/// A lexicographic order on terms, without recursion: `look` compares two terms as far as
/// it can without their subterms.
///
/// The sequences being compared are kept in `top`, and the ones it interrupted on a stack
/// that allocates only when a subterm of a subterm is reached: most comparisons (numbers,
/// constants, rows of them) never allocate. Building the dictionary of a bulk query and
/// checking the order of its result compare millions of times. Parts that both terms share, and
/// pairs of parts met before, are passed by ([`Pairs`]).
fn compare<'a>(a: &'a Term, b: &'a Term, look: impl Fn(&'a Term, &'a Term) -> Step<'a>) -> Ordering {
    let mut pairs = Pairs::default();
    let mut stack: Vec<Sequences<'a>>;
    let mut top = match look(a, b) {
        Step::Decided(order) => return order,
        Step::Sequences(..) | Step::Sets(..) if !pairs.enter(a, b) => return Ordering::Equal,
        Step::Sequences(xs, ys) => {
            stack = Vec::new();
            (xs, ys, 0)
        }
        Step::Sets(xs, ys) => {
            stack = Vec::new();
            sets_begin(xs, ys, &mut pairs, &mut stack)
        }
    };
    loop {
        let (xs, ys, i) = top;
        if i == xs.len() || i == ys.len() {
            match xs.len().cmp(&ys.len()) {
                Ordering::Equal => match stack.pop() {
                    Some(below) => {
                        top = below;
                        continue;
                    }
                    None => return Ordering::Equal,
                },
                other => return other,
            }
        }
        top.2 += 1;
        match look(&xs[i], &ys[i]) {
            Step::Decided(Ordering::Equal) => {}
            Step::Decided(other) => return other,
            // Two equal constants: nothing below them to compare.
            Step::Sequences([], []) => {}
            Step::Sequences(..) | Step::Sets(..) if !pairs.enter(&xs[i], &ys[i]) => {}
            Step::Sequences(us, vs) => stack.push(std::mem::replace(&mut top, (us, vs, 0))),
            Step::Sets(us, vs) => {
                stack.push(top);
                top = sets_begin(us, vs, &mut pairs, &mut stack);
            }
        }
    }
}

impl Ord for Term {
    fn cmp(&self, other: &Term) -> Ordering {
        compare(self, other, |a, b| match (a, b) {
            (Term::Var(x), Term::Var(y)) => Step::Decided(x.cmp(y)),
            (Term::Int(x), Term::Int(y)) => Step::Decided(x.cmp(y)),
            (Term::Rat(x), Term::Rat(y)) => Step::Decided((x.num(), x.den()).cmp(&(y.num(), y.den()))),
            (Term::Str(x), Term::Str(y)) => Step::Decided(x.cmp(y)),
            (Term::Name(x), Term::Name(y)) => Step::Decided(x.cmp(y)),
            (Term::End(x, p), Term::End(y, q)) => Step::Decided((x, p).cmp(&(y, q))),
            (Term::Asc(x), Term::Asc(y)) => match x.1.cmp(&y.1) {
                Ordering::Equal => Step::Sequences(std::slice::from_ref(&x.0), std::slice::from_ref(&y.0)),
                other => Step::Decided(other),
            },
            (Term::Ctor(c, xs), Term::Ctor(d, ys)) => match c.cmp(d) {
                Ordering::Equal => Step::Sequences(xs, ys),
                other => Step::Decided(other),
            },
            (Term::Set(xs), Term::Set(ys)) => Step::Sets(xs, ys),
            (Term::Tup(xs), Term::Tup(ys)) => Step::Sequences(xs, ys),
            _ => Step::Decided(a.variant().cmp(&b.variant())),
        })
    }
}

impl PartialOrd for Term {
    fn partial_cmp(&self, other: &Term) -> Option<Ordering> {
        Some(self.cmp(other))
    }
}

/// How many subterms the hash of a term looks at.
const HASHED: usize = 1 << 20;

impl Hash for Term {
    /// Looks at the first [`HASHED`] subterms in pre-order: a term with shared parts may have
    /// more of them than anyone can visit (see [`Pairs`]). Equal terms begin alike, whatever
    /// they share, so they have equal hashes.
    fn hash<H: Hasher>(&self, state: &mut H) {
        let mut stack = vec![self];
        let mut left = HASHED;
        while let Some(t) = stack.pop() {
            if left == 0 {
                return;
            }
            left -= 1;
            state.write_u8(t.variant());
            match t {
                Term::Var(x) => x.hash(state),
                Term::Int(n) => n.hash(state),
                Term::Rat(q) => q.hash(state),
                Term::Str(s) => s.hash(state),
                Term::Name(n) => n.hash(state),
                Term::End(n, p) => (n, p).hash(state),
                Term::Ctor(c, _) => c.hash(state),
                Term::Asc(b) => b.1.hash(state),
                Term::Set(_) | Term::Tup(_) => {}
            }
            let subterms = t.subterms();
            state.write_usize(subterms.len());
            stack.extend(subterms.rev());
        }
    }
}

impl std::fmt::Debug for Term {
    /// The text a derived implementation writes, on one line.
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        enum Piece<'a> {
            Term(&'a Term),
            Text(&'static str),
        }
        let mut stack = vec![Piece::Term(self)];
        while let Some(piece) = stack.pop() {
            let t = match piece {
                Piece::Text(s) => {
                    f.write_str(s)?;
                    continue;
                }
                Piece::Term(t) => t,
            };
            let elems: sets::Terms<'_> = match t {
                Term::Var(x) => {
                    write!(f, "Var({x:?})")?;
                    continue;
                }
                Term::Int(n) => {
                    write!(f, "Int({n:?})")?;
                    continue;
                }
                Term::Rat(q) => {
                    write!(f, "Rat({q})")?;
                    continue;
                }
                Term::Asc(b) => {
                    write!(f, "Asc({:?}, ", b.1)?;
                    stack.push(Piece::Text(")"));
                    stack.push(Piece::Term(&b.0));
                    continue;
                }
                Term::Str(s) => {
                    write!(f, "Str({s:?})")?;
                    continue;
                }
                Term::Name(n) => {
                    write!(f, "Name({n:?})")?;
                    continue;
                }
                Term::End(n, p) => {
                    write!(f, "End({n:?}, {p:?})")?;
                    continue;
                }
                Term::Ctor(c, args) => {
                    write!(f, "Ctor({c:?}, [")?;
                    args.as_slice().into()
                }
                Term::Set(elems) => {
                    f.write_str("Set([")?;
                    elems.iter()
                }
                Term::Tup(args) => {
                    f.write_str("Tup([")?;
                    args.as_slice().into()
                }
            };
            stack.push(Piece::Text("])"));
            for (i, e) in elems.enumerate().rev() {
                stack.push(Piece::Term(e));
                if i > 0 {
                    stack.push(Piece::Text(", "));
                }
            }
        }
        Ok(())
    }
}

pub(crate) fn rank(t: &Term) -> u8 {
    match t {
        Term::Int(_) | Term::Rat(_) => 0,
        Term::Str(_) => 1,
        Term::Ctor(..) => 2,
        Term::Set(_) => 3,
        Term::Tup(_) => 4,
        Term::Name(_) => 5,
        Term::End(..) => 8,
        Term::Var(_) => 6,
        Term::Asc(_) => 7,
    }
}

/// The canonical order `≺` on name-free values (§1.2): the numeric order on `int` and `rat`,
/// which is one order since the integers are rationals, the order of scalar values on
/// strings, declaration order then lexicographic arguments on data types, lexicographic
/// ascending element sequences on sets (a proper prefix being smaller), lexicographic on
/// tuples.
///
/// It is a strict total order on the name-free values of one type. Values of different
/// types, and names, are never compared by a well-typed program; they are given an
/// arbitrary but total order here so that the function is total.
pub fn canon_cmp(a: &Term, b: &Term) -> Ordering {
    match plainly(a, b) {
        Some(order) => order,
        None => canon_cmp_parts(a, b),
    }
}

/// The canonical order of two numbers, or of one constructor over numbers and strings, as most elements of large sets and most rows are.
/// `None` if it takes more to tell.
#[inline]
fn plainly(a: &Term, b: &Term) -> Option<Ordering> {
    match (a, b) {
        (Term::Int(x), Term::Int(y)) => Some(x.cmp(y)),
        (Term::Ctor(c, xs), Term::Ctor(d, ys)) if c.idx == d.idx && c.name == d.name => {
            for (x, y) in xs.iter().zip(ys.iter()) {
                let order = match (x, y) {
                    (Term::Int(x), Term::Int(y)) => x.cmp(y),
                    (Term::Str(x), Term::Str(y)) => x.as_ref().cmp(y.as_ref()),
                    _ => return None,
                };
                if order != Ordering::Equal {
                    return Some(order);
                }
            }
            Some(xs.len().cmp(&ys.len()))
        }
        _ => None,
    }
}

#[inline(never)]
fn canon_cmp_parts(a: &Term, b: &Term) -> Ordering {
    compare(a, b, |a, b| match (a, b) {
        (Term::Int(x), Term::Int(y)) => Step::Decided(x.cmp(y)),
        (Term::Int(_) | Term::Rat(_), Term::Int(_) | Term::Rat(_)) => {
            let (x, y) = (a.as_number().expect("a number"), b.as_number().expect("a number"));
            Step::Decided(x.cmp_num(&y))
        }
        // Rust compares `str` bytewise, which for UTF-8 is the order of code points.
        (Term::Str(x), Term::Str(y)) => Step::Decided(x.as_ref().cmp(y.as_ref())),
        // Constructor arguments and tuples of one type have equal length.
        (Term::Ctor(c, xs), Term::Ctor(d, ys)) => match c.idx.cmp(&d.idx).then_with(|| c.name.cmp(&d.name)) {
            Ordering::Equal => Step::Sequences(xs, ys),
            other => Step::Decided(other),
        },
        (Term::Set(xs), Term::Set(ys)) => Step::Sets(xs, ys),
        (Term::Tup(xs), Term::Tup(ys)) => Step::Sequences(xs, ys),
        (Term::Name(x), Term::Name(y)) => Step::Decided(x.cmp(y)),
        (Term::End(x, p), Term::End(y, q)) => Step::Decided((x, p).cmp(&(y, q))),
        (Term::Var(x), Term::Var(y)) => Step::Decided(x.cmp(y)),
        _ => Step::Decided(rank(a).cmp(&rank(b))),
    })
}

#[cfg(test)]
mod tests {
    use super::*;

    fn c(name: &str, idx: u32) -> Term {
        Term::constant(name, idx)
    }

    #[test]
    fn sets_are_canonical() {
        let s = Term::set(vec![Term::int(2), Term::int(1), Term::int(2)]);
        assert_eq!(s, Term::set(vec![Term::int(1), Term::int(2)]));
        let Term::Set(e) = &s else { panic!() };
        assert_eq!(e.iter().collect::<Vec<_>>(), [&Term::int(1), &Term::int(2)]);
    }

    #[test]
    fn data_order_is_declaration_order() {
        // data node = a | b | c | d, deliberately not alphabetical in the second pair
        assert_eq!(canon_cmp(&c("a", 0), &c("b", 1)), Ordering::Less);
        assert_eq!(canon_cmp(&c("zeta", 0), &c("alpha", 1)), Ordering::Less);
    }

    /// The short way for plain terms and the one for all terms say the same.
    #[test]
    fn plain_terms_are_in_the_order_of_all_terms() {
        let big = |n: i64| Term::Int(Integer::from(i64::MAX).mul(&Integer::from(n)));
        let strings = ["", "a", "ab", "b", "ä", "z\u{10FFFF}"].map(|s| Term::Str(s.into()));
        let numbers = [Term::int(0), Term::int(-7), Term::int(i64::MIN), big(-5), big(5)];
        let mut atoms: Vec<Term> = strings.into_iter().chain(numbers).collect();
        atoms.extend([c("a", 0), c("b", 1), Term::set(vec![Term::int(1)])]);
        let mut terms = atoms.clone();
        for (name, idx) in [("f", 0), ("g", 1), ("a", 1), ("f", 2)] {
            let ctor = |args: Vec<Term>| Term::Ctor(Ctor { name: name.into(), idx }, args.into());
            for x in &atoms {
                terms.push(ctor(vec![x.clone()]));
                terms.extend(atoms.iter().map(|y| ctor(vec![x.clone(), y.clone()])));
                terms.push(ctor(vec![Term::int(0), ctor(vec![x.clone()])]));
            }
        }
        let mut told = 0;
        for a in &terms {
            for b in &terms {
                assert_eq!(canon_cmp(a, b), canon_cmp_parts(a, b), "{a:?} {b:?}");
                told += usize::from(plainly(a, b).is_some());
            }
        }
        assert!(told > 20_000 && told < terms.len() * terms.len(), "{told}");
    }

    #[test]
    fn set_prefix_is_smaller() {
        let s1 = Term::set(vec![Term::int(1)]);
        let s12 = Term::set(vec![Term::int(1), Term::int(2)]);
        let s2 = Term::set(vec![Term::int(2)]);
        assert_eq!(canon_cmp(&s1, &s12), Ordering::Less);
        assert_eq!(canon_cmp(&s12, &s2), Ordering::Less);
        assert_eq!(canon_cmp(&Term::set(vec![]), &s1), Ordering::Less);
    }

    /// One of several references to a large value is dropped 40,000 times. With a look at every element that would
    /// be some four thousand million looks, and without them it is done in milliseconds.
    #[test]
    fn dropping_one_of_several_references_looks_at_no_element() {
        let int = Term::int;
        for pairs in [false, true] {
            let element = |i| if pairs { Term::Tup(vec![int(i), int(i + 1)].into()) } else { int(i) };
            let set = Term::set((0..100_000).map(element).collect());
            let begun = std::time::Instant::now();
            for _ in 0..20_000 {
                drop(Term::Tup(vec![set.clone(), int(1)].into()));
                drop(set.clone());
            }
            let took = begun.elapsed();
            assert!(took.as_secs() < 3, "pairs {pairs}: {took:?}");
        }
    }
}
