//! Types, terms, values and the canonical order `≺` (spec §1.2, §1.3).

use crate::ids::{Name, Symbol, Var};
use std::cmp::Ordering;
use std::collections::BTreeSet;
use std::sync::Arc;

/// Value types `τ` (§1.2).
#[derive(Clone, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub enum Ty {
    Int,
    Str,
    Data(Symbol),
    Ch(Box<Ty>),
    Fut(Box<Ty>),
    Set(Box<Ty>),
}

impl Ty {
    pub fn ch(t: Ty) -> Ty {
        Ty::Ch(Box::new(t))
    }
    pub fn fut(t: Ty) -> Ty {
        Ty::Fut(Box::new(t))
    }
    pub fn set(t: Ty) -> Ty {
        Ty::Set(Box::new(t))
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
#[derive(Clone, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub enum Term {
    Var(Var),
    Int(i64),
    Str(Arc<str>),
    Ctor(Ctor, Vec<Term>),
    Name(Name),
    /// A set value: ascending in `≺`, without duplicates, elements name-free values.
    /// Construct with [`Term::set`].
    Set(Arc<[Term]>),
    /// The internal tuple constructor `tup` of §3.4. Never written in a program.
    Tup(Vec<Term>),
}

impl Term {
    /// Builds the canonical set value of the given elements (§1.3).
    pub fn set(mut elems: Vec<Term>) -> Term {
        elems.sort_by(canon_cmp);
        elems.dedup();
        Term::Set(Arc::from(elems))
    }

    pub fn constant(name: &str, idx: u32) -> Term {
        Term::Ctor(Ctor { name: Symbol::new(name), idx }, Vec::new())
    }

    /// Ground: contains no variables (§1.3). Values are ground terms.
    pub fn is_ground(&self) -> bool {
        match self {
            Term::Var(_) => false,
            Term::Int(_) | Term::Str(_) | Term::Name(_) | Term::Set(_) => true,
            Term::Ctor(_, args) | Term::Tup(args) => args.iter().all(Term::is_ground),
        }
    }

    pub fn collect_vars(&self, out: &mut BTreeSet<Var>) {
        match self {
            Term::Var(x) => {
                out.insert(x.clone());
            }
            Term::Ctor(_, args) | Term::Tup(args) => args.iter().for_each(|a| a.collect_vars(out)),
            Term::Int(_) | Term::Str(_) | Term::Name(_) | Term::Set(_) => {}
        }
    }

    pub fn vars(&self) -> BTreeSet<Var> {
        let mut out = BTreeSet::new();
        self.collect_vars(&mut out);
        out
    }

    pub fn collect_names(&self, out: &mut BTreeSet<Name>) {
        match self {
            Term::Name(n) => {
                out.insert(n.clone());
            }
            Term::Ctor(_, args) | Term::Tup(args) => args.iter().for_each(|a| a.collect_names(out)),
            Term::Set(elems) => elems.iter().for_each(|a| a.collect_names(out)),
            Term::Var(_) | Term::Int(_) | Term::Str(_) => {}
        }
    }

    /// A name-free value: a ground term in which no channel or future name occurs (§1.2).
    pub fn is_name_free_value(&self) -> bool {
        match self {
            Term::Var(_) | Term::Name(_) => false,
            Term::Int(_) | Term::Str(_) => true,
            Term::Ctor(_, args) | Term::Tup(args) => args.iter().all(Term::is_name_free_value),
            Term::Set(elems) => elems.iter().all(Term::is_name_free_value),
        }
    }

    pub fn occurs(&self, x: &Var) -> bool {
        match self {
            Term::Var(y) => x == y,
            Term::Ctor(_, args) | Term::Tup(args) => args.iter().any(|a| a.occurs(x)),
            Term::Int(_) | Term::Str(_) | Term::Name(_) | Term::Set(_) => false,
        }
    }

    /// Replaces variables by `f`. Set values contain no variables and are shared.
    pub fn map_vars(&self, f: &mut dyn FnMut(&Var) -> Term) -> Term {
        match self {
            Term::Var(x) => f(x),
            Term::Ctor(c, args) => Term::Ctor(c.clone(), args.iter().map(|a| a.map_vars(f)).collect()),
            Term::Tup(args) => Term::Tup(args.iter().map(|a| a.map_vars(f)).collect()),
            Term::Int(_) | Term::Str(_) | Term::Name(_) | Term::Set(_) => self.clone(),
        }
    }

    /// Replaces names by `f`. Set values are name-free and are shared.
    pub fn map_names(&self, f: &mut dyn FnMut(&Name) -> Name) -> Term {
        match self {
            Term::Name(n) => Term::Name(f(n)),
            Term::Ctor(c, args) => Term::Ctor(c.clone(), args.iter().map(|a| a.map_names(f)).collect()),
            Term::Tup(args) => Term::Tup(args.iter().map(|a| a.map_names(f)).collect()),
            Term::Var(_) | Term::Int(_) | Term::Str(_) | Term::Set(_) => self.clone(),
        }
    }
}

fn rank(t: &Term) -> u8 {
    match t {
        Term::Int(_) => 0,
        Term::Str(_) => 1,
        Term::Ctor(..) => 2,
        Term::Set(_) => 3,
        Term::Tup(_) => 4,
        Term::Name(_) => 5,
        Term::Var(_) => 6,
    }
}

fn lex(a: &[Term], b: &[Term]) -> Ordering {
    for (x, y) in a.iter().zip(b.iter()) {
        match canon_cmp(x, y) {
            Ordering::Equal => {}
            other => return other,
        }
    }
    // A proper prefix is smaller (sets); tuples and constructor arguments have equal length.
    a.len().cmp(&b.len())
}

/// The canonical order `≺` on name-free values (§1.2): the standard order on base types,
/// declaration order then lexicographic arguments on data types, lexicographic ascending
/// element sequences on sets (a proper prefix being smaller), lexicographic on tuples.
///
/// It is a strict total order on the name-free values of one type. Values of different
/// types, and names, are never compared by a well-typed program; they are given an
/// arbitrary but total order here so that the function is total.
pub fn canon_cmp(a: &Term, b: &Term) -> Ordering {
    match (a, b) {
        (Term::Int(x), Term::Int(y)) => x.cmp(y),
        // Rust compares `str` bytewise, which for UTF-8 is the order of code points.
        (Term::Str(x), Term::Str(y)) => x.as_ref().cmp(y.as_ref()),
        (Term::Ctor(c, xs), Term::Ctor(d, ys)) => {
            c.idx.cmp(&d.idx).then_with(|| c.name.cmp(&d.name)).then_with(|| lex(xs, ys))
        }
        (Term::Set(xs), Term::Set(ys)) => lex(xs, ys),
        (Term::Tup(xs), Term::Tup(ys)) => lex(xs, ys),
        (Term::Name(x), Term::Name(y)) => x.cmp(y),
        (Term::Var(x), Term::Var(y)) => x.cmp(y),
        _ => rank(a).cmp(&rank(b)),
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn c(name: &str, idx: u32) -> Term {
        Term::constant(name, idx)
    }

    #[test]
    fn sets_are_canonical() {
        let s = Term::set(vec![Term::Int(2), Term::Int(1), Term::Int(2)]);
        assert_eq!(s, Term::set(vec![Term::Int(1), Term::Int(2)]));
        let Term::Set(e) = &s else { panic!() };
        assert_eq!(e.as_ref(), &[Term::Int(1), Term::Int(2)]);
    }

    #[test]
    fn data_order_is_declaration_order() {
        // data node = a | b | c | d, deliberately not alphabetical in the second pair
        assert_eq!(canon_cmp(&c("a", 0), &c("b", 1)), Ordering::Less);
        assert_eq!(canon_cmp(&c("zeta", 0), &c("alpha", 1)), Ordering::Less);
    }

    #[test]
    fn set_prefix_is_smaller() {
        let s1 = Term::set(vec![Term::Int(1)]);
        let s12 = Term::set(vec![Term::Int(1), Term::Int(2)]);
        let s2 = Term::set(vec![Term::Int(2)]);
        assert_eq!(canon_cmp(&s1, &s12), Ordering::Less);
        assert_eq!(canon_cmp(&s12, &s2), Ordering::Less);
        assert_eq!(canon_cmp(&Term::set(vec![]), &s1), Ordering::Less);
    }
}
