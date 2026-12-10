//! Types, terms, values and the canonical order `≺` (spec §1.2, §1.3).

use crate::Integer;
use crate::ids::{Name, Symbol, Var};
use std::cmp::Ordering;
use std::collections::BTreeSet;
use std::hash::{Hash, Hasher};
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
///
/// A term may be as deep as memory allows: a list of a million elements is a term a million
/// deep. So nothing that looks at subterms recurses: `Clone`, `PartialEq`, `Ord`, `Hash`,
/// `Debug`, `Drop`, the canonical order and the methods below keep their work on a stack
/// in the heap (a recursive version overflows the thread's stack). `Ord` is the order a
/// derived implementation would give, which is not `≺` (see [`canon_cmp`]).
pub enum Term {
    Var(Var),
    Int(Integer),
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
    /// The integer `n`.
    pub fn int(n: impl Into<Integer>) -> Term {
        Term::Int(n.into())
    }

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
        !self.any_subterm(false, |t| matches!(t, Term::Var(_)))
    }

    pub fn collect_vars(&self, out: &mut BTreeSet<Var>) {
        self.any_subterm(false, |t| {
            if let Term::Var(x) = t {
                out.insert(x.clone());
            }
            false
        });
    }

    pub fn vars(&self) -> BTreeSet<Var> {
        let mut out = BTreeSet::new();
        self.collect_vars(&mut out);
        out
    }

    pub fn collect_names(&self, out: &mut BTreeSet<Name>) {
        self.any_subterm(true, |t| {
            if let Term::Name(n) = t {
                out.insert(n.clone());
            }
            false
        });
    }

    /// A name-free value: a ground term in which no channel or future name occurs (§1.2).
    pub fn is_name_free_value(&self) -> bool {
        !self.any_subterm(true, |t| matches!(t, Term::Var(_) | Term::Name(_)))
    }

    pub fn occurs(&self, x: &Var) -> bool {
        self.any_subterm(false, |t| matches!(t, Term::Var(y) if y == x))
    }

    /// Replaces variables by `f`, called on them from left to right. Set values contain no
    /// variables and are shared.
    pub fn map_vars(&self, f: &mut dyn FnMut(&Var) -> Term) -> Term {
        self.rebuild(&mut |t| match t {
            Term::Var(x) => Some(f(x)),
            Term::Ctor(..) | Term::Tup(_) => None,
            atom => Some(atom.clone_atom()),
        })
    }

    /// Replaces names by `f`, called on them from left to right. Set values are name-free
    /// and are shared.
    pub fn map_names(&self, f: &mut dyn FnMut(&Name) -> Name) -> Term {
        self.rebuild(&mut |t| match t {
            Term::Name(n) => Some(Term::Name(f(n))),
            Term::Ctor(..) | Term::Tup(_) => None,
            atom => Some(atom.clone_atom()),
        })
    }

    /// The arguments of a constructor application or a tuple, the elements of a set value,
    /// and nothing for any other term.
    pub fn subterms(&self) -> &[Term] {
        match self {
            Term::Ctor(_, args) | Term::Tup(args) => args.as_slice(),
            Term::Set(elems) => &elems[..],
            Term::Var(_) | Term::Int(_) | Term::Str(_) | Term::Name(_) => &[],
        }
    }

    /// Whether `f` holds of every variable of the term; set values have none. Nothing is
    /// allocated for a term without a constructor application or a tuple in it.
    pub fn all_vars(&self, mut f: impl FnMut(&Var) -> bool) -> bool {
        !self.any_subterm(false, |t| matches!(t, Term::Var(x) if !f(x)))
    }

    /// Whether `f` holds of the term or of a subterm, visited in pre-order from left to right
    /// until `f` holds. The elements of set values are visited only if `into_sets`. A term
    /// without subterms is looked at without allocating: most are variables, names and
    /// constants, and the checker and the validator look at every term of a process.
    pub fn any_subterm(&self, into_sets: bool, mut f: impl FnMut(&Term) -> bool) -> bool {
        if f(self) {
            return true;
        }
        let below: &[Term] = match self {
            Term::Ctor(_, args) | Term::Tup(args) => &args[..],
            Term::Set(elems) if into_sets => &elems[..],
            _ => return false,
        };
        let mut stack: Vec<&Term> = below.iter().rev().collect();
        while let Some(t) = stack.pop() {
            if f(t) {
                return true;
            }
            match t {
                Term::Ctor(_, args) | Term::Tup(args) => stack.extend(args.iter().rev()),
                Term::Set(elems) if into_sets => stack.extend(elems.iter().rev()),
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
            Term::Str(s) => Term::Str(s.clone()),
            Term::Name(n) => Term::Name(n.clone()),
            Term::Set(elems) => Term::Set(elems.clone()),
            Term::Ctor(..) | Term::Tup(_) => self.clone(),
        }
    }

    /// Rebuilds the term bottom-up. `leaf` is called on the term and its subterms in pre-order
    /// from left to right and gives the replacement of a subterm, or `None` for a
    /// constructor application or a tuple, which is rebuilt from its rebuilt arguments.
    fn rebuild(&self, leaf: &mut dyn FnMut(&Term) -> Option<Term>) -> Term {
        enum Step<'a> {
            Visit(&'a Term),
            Ctor(&'a Ctor, usize),
            Tup(usize),
        }
        let mut steps = vec![Step::Visit(self)];
        let mut built: Vec<Term> = Vec::new();
        while let Some(step) = steps.pop() {
            match step {
                Step::Visit(t) => {
                    if let Some(r) = leaf(t) {
                        built.push(r);
                        continue;
                    }
                    let args = match t {
                        Term::Ctor(c, args) => {
                            steps.push(Step::Ctor(c, args.len()));
                            args
                        }
                        Term::Tup(args) => {
                            steps.push(Step::Tup(args.len()));
                            args
                        }
                        atom => {
                            built.push(atom.clone_atom());
                            continue;
                        }
                    };
                    steps.extend(args.iter().rev().map(Step::Visit));
                }
                Step::Ctor(c, n) => {
                    let args = built.split_off(built.len() - n);
                    built.push(Term::Ctor(c.clone(), args));
                }
                Step::Tup(n) => {
                    let args = built.split_off(built.len() - n);
                    built.push(Term::Tup(args));
                }
            }
        }
        built.pop().unwrap_or(Term::Int(Integer::ZERO))
    }

    fn is_compound(&self) -> bool {
        match self {
            Term::Ctor(_, args) | Term::Tup(args) => !args.is_empty(),
            Term::Set(elems) => !elems.is_empty(),
            Term::Var(_) | Term::Int(_) | Term::Str(_) | Term::Name(_) => false,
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
        }
    }
}

impl Clone for Term {
    fn clone(&self) -> Term {
        match self {
            Term::Ctor(c, args) if !args.iter().any(Term::is_compound) => {
                Term::Ctor(c.clone(), args.iter().map(Term::clone_atom).collect())
            }
            Term::Tup(args) if !args.iter().any(Term::is_compound) => {
                Term::Tup(args.iter().map(Term::clone_atom).collect())
            }
            Term::Ctor(..) | Term::Tup(_) => self.rebuild(&mut |t| match t {
                Term::Ctor(..) | Term::Tup(_) => None,
                atom => Some(atom.clone_atom()),
            }),
            atom => atom.clone_atom(),
        }
    }
}

impl Drop for Term {
    /// Moves the subterms of a deep term to a stack in the heap before they are dropped, so
    /// that dropping a long list does not recurse once per element.
    fn drop(&mut self) {
        fn take_subterms(t: &mut Term, into: &mut Vec<Term>) {
            match t {
                Term::Ctor(_, args) | Term::Tup(args) => into.append(args),
                // A set value shared with another term is not dropped here.
                Term::Set(elems) => {
                    if let Some(elems) = Arc::get_mut(elems) {
                        into.extend(elems.iter_mut().map(|e| std::mem::replace(e, Term::Int(Integer::ZERO))));
                    }
                }
                Term::Var(_) | Term::Int(_) | Term::Str(_) | Term::Name(_) => {}
            }
        }
        if !self.subterms().iter().any(Term::is_compound) {
            return;
        }
        let mut stack = Vec::new();
        take_subterms(self, &mut stack);
        while let Some(mut t) = stack.pop() {
            take_subterms(&mut t, &mut stack);
            // `t` has no subterms left, so dropping it does not recurse.
        }
    }
}

impl PartialEq for Term {
    fn eq(&self, other: &Term) -> bool {
        let mut stack = vec![(self, other)];
        while let Some((a, b)) = stack.pop() {
            let same = match (a, b) {
                (Term::Var(x), Term::Var(y)) => x == y,
                (Term::Int(x), Term::Int(y)) => x == y,
                (Term::Str(x), Term::Str(y)) => x == y,
                (Term::Name(x), Term::Name(y)) => x == y,
                (Term::Ctor(c, xs), Term::Ctor(d, ys)) => c == d && xs.len() == ys.len(),
                (Term::Tup(xs), Term::Tup(ys)) => xs.len() == ys.len(),
                (Term::Set(xs), Term::Set(ys)) => {
                    if Arc::ptr_eq(xs, ys) {
                        continue;
                    }
                    xs.len() == ys.len()
                }
                _ => false,
            };
            if !same {
                return false;
            }
            stack.extend(a.subterms().iter().zip(b.subterms()));
        }
        true
    }
}

impl Eq for Term {}

/// How [`compare`] goes on after looking at two terms.
enum Step<'a> {
    Decided(Ordering),
    /// The terms are equal if these sequences are, compared lexicographically with a proper
    /// prefix being smaller.
    Sequences(&'a [Term], &'a [Term]),
}

/// A lexicographic order on terms, without recursion: `look` compares two terms as far as
/// it can without their subterms.
///
/// The sequences being compared are kept in `top`, and the ones it interrupted on a stack
/// that allocates only when a subterm of a subterm is reached: most comparisons (numbers,
/// constants, rows of them) never allocate. Building the dictionary of a bulk query and
/// checking the order of its result compare millions of times.
fn compare<'a>(a: &'a Term, b: &'a Term, look: impl Fn(&'a Term, &'a Term) -> Step<'a>) -> Ordering {
    let mut top = match look(a, b) {
        Step::Decided(order) => return order,
        Step::Sequences(xs, ys) => (xs, ys, 0),
    };
    let mut stack: Vec<(&[Term], &[Term], usize)> = Vec::new();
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
            Step::Sequences(us, vs) => stack.push(std::mem::replace(&mut top, (us, vs, 0))),
        }
    }
}

impl Ord for Term {
    fn cmp(&self, other: &Term) -> Ordering {
        compare(self, other, |a, b| match (a, b) {
            (Term::Var(x), Term::Var(y)) => Step::Decided(x.cmp(y)),
            (Term::Int(x), Term::Int(y)) => Step::Decided(x.cmp(y)),
            (Term::Str(x), Term::Str(y)) => Step::Decided(x.cmp(y)),
            (Term::Name(x), Term::Name(y)) => Step::Decided(x.cmp(y)),
            (Term::Ctor(c, xs), Term::Ctor(d, ys)) => match c.cmp(d) {
                Ordering::Equal => Step::Sequences(xs, ys),
                other => Step::Decided(other),
            },
            (Term::Set(xs), Term::Set(ys)) => Step::Sequences(xs, ys),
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

impl Hash for Term {
    fn hash<H: Hasher>(&self, state: &mut H) {
        let mut stack = vec![self];
        while let Some(t) = stack.pop() {
            state.write_u8(t.variant());
            match t {
                Term::Var(x) => x.hash(state),
                Term::Int(n) => n.hash(state),
                Term::Str(s) => s.hash(state),
                Term::Name(n) => n.hash(state),
                Term::Ctor(c, _) => c.hash(state),
                Term::Set(_) | Term::Tup(_) => {}
            }
            let subterms = t.subterms();
            state.write_usize(subterms.len());
            stack.extend(subterms.iter().rev());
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
            let elems = match t {
                Term::Var(x) => {
                    write!(f, "Var({x:?})")?;
                    continue;
                }
                Term::Int(n) => {
                    write!(f, "Int({n:?})")?;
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
                Term::Ctor(c, args) => {
                    write!(f, "Ctor({c:?}, [")?;
                    args.as_slice()
                }
                Term::Set(elems) => {
                    f.write_str("Set([")?;
                    &elems[..]
                }
                Term::Tup(args) => {
                    f.write_str("Tup([")?;
                    args.as_slice()
                }
            };
            stack.push(Piece::Text("])"));
            for (i, e) in elems.iter().enumerate().rev() {
                stack.push(Piece::Term(e));
                if i > 0 {
                    stack.push(Piece::Text(", "));
                }
            }
        }
        Ok(())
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

/// The canonical order `≺` on name-free values (§1.2): the standard order on base types,
/// declaration order then lexicographic arguments on data types, lexicographic ascending
/// element sequences on sets (a proper prefix being smaller), lexicographic on tuples.
///
/// It is a strict total order on the name-free values of one type. Values of different
/// types, and names, are never compared by a well-typed program; they are given an
/// arbitrary but total order here so that the function is total.
pub fn canon_cmp(a: &Term, b: &Term) -> Ordering {
    compare(a, b, |a, b| match (a, b) {
        (Term::Int(x), Term::Int(y)) => Step::Decided(x.cmp(y)),
        // Rust compares `str` bytewise, which for UTF-8 is the order of code points.
        (Term::Str(x), Term::Str(y)) => Step::Decided(x.as_ref().cmp(y.as_ref())),
        // Constructor arguments and tuples of one type have equal length.
        (Term::Ctor(c, xs), Term::Ctor(d, ys)) => match c.idx.cmp(&d.idx).then_with(|| c.name.cmp(&d.name)) {
            Ordering::Equal => Step::Sequences(xs, ys),
            other => Step::Decided(other),
        },
        (Term::Set(xs), Term::Set(ys)) => Step::Sequences(xs, ys),
        (Term::Tup(xs), Term::Tup(ys)) => Step::Sequences(xs, ys),
        (Term::Name(x), Term::Name(y)) => Step::Decided(x.cmp(y)),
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
        assert_eq!(e.as_ref(), &[Term::int(1), Term::int(2)]);
    }

    #[test]
    fn data_order_is_declaration_order() {
        // data node = a | b | c | d, deliberately not alphabetical in the second pair
        assert_eq!(canon_cmp(&c("a", 0), &c("b", 1)), Ordering::Less);
        assert_eq!(canon_cmp(&c("zeta", 0), &c("alpha", 1)), Ordering::Less);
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
}
