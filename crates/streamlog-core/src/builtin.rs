//! The built-in predicates of §1.8: their signature schemas and their completions.
//!
//! A built-in is a pure predicate defined by the specification and not by clauses. It has a
//! signature schema, whose types may contain the name-free type parameter `⋄α` (ranging over
//! the name-free value types, §1.9), and an interpretation `⟦b⟧`, given here as the function from the
//! values at its `+` positions to its completions `C_b(v̄)`: the tuples at its `−` positions,
//! in ascending canonical order. The checker instantiates the schema (§2.3), the reference
//! machine applies S-BUILTIN with the completions (§3.4), and the runtime and the bulk
//! engine call the same function, so each built-in is defined once.
//!
//! The completions depend on the values only, not on the instance at which the checker typed
//! the call (B4): `set::card({}, n)` gives `0` whatever the element type of `{}` was taken to
//! be (§4.5, R23).

use crate::Integer;
use crate::ids::Symbol;
use crate::rat::Number;
use crate::sets::{self, Elems};
use crate::term::{Ctor, Mode, Term, Ty, canon_cmp};
use std::cmp::Ordering;

/// The name of the built-in `member : −⋄α × +set(⋄α)`, the first instance of the schema.
pub const MEMBER: &str = "member";

/// A type in a signature schema. The schemas of v0.10 need only these.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Slot {
    /// The name-free type parameter `⋄α`.
    Alpha,
    /// `set(⋄α)`.
    SetOfAlpha,
    /// `list(⋄α)`, the prelude type (§1.9).
    ListOfAlpha,
    Int,
    Rat,
    Str,
}

/// How many completions a built-in can have at one input (§1.8).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Kind {
    /// Any number: a call is a choice point that backtracking re-enters (§5, pure engine).
    Several,
    /// At most one; partial if it can have none.
    Functional,
    /// No `−` position: the completions are `{()}` or `∅`.
    Test,
}

/// A row of the table of §1.8.
#[derive(Debug)]
pub struct Builtin {
    pub name: &'static str,
    pub params: &'static [(Mode, Slot)],
    pub kind: Kind,
    op: Op,
}

#[derive(Clone, Copy, Debug)]
enum Op {
    Member,
    Add,
    Sub,
    Mul,
    Div,
    Mod,
    Lt,
    Le,
    Eq,
    Ne,
    Length,
    Concat,
    Slice,
    Code,
    OfCode,
    OfInt,
    ToInt,
    Insert,
    Union,
    Inter,
    Diff,
    Card,
    Min,
    Max,
    ToList,
    RatAdd,
    RatSub,
    RatMul,
    RatDiv,
    RatMake,
    RatNum,
    RatDen,
    RatOfInt,
    RatFloor,
}

use Mode::{In, Out};
use Slot::{Alpha, Int, ListOfAlpha, Rat, SetOfAlpha, Str};

const fn row(name: &'static str, params: &'static [(Mode, Slot)], kind: Kind, op: Op) -> Builtin {
    Builtin { name, params, kind, op }
}

/// The built-ins of v0.11, in the order of the table of §1.8. The table is closed: a
/// qualified name in a reserved namespace that is not in it is not a predicate.
pub const BUILTINS: &[Builtin] = &[
    row(MEMBER, &[(Out, Alpha), (In, SetOfAlpha)], Kind::Several, Op::Member),
    row("int::add", &[(In, Int), (In, Int), (Out, Int)], Kind::Functional, Op::Add),
    row("int::sub", &[(In, Int), (In, Int), (Out, Int)], Kind::Functional, Op::Sub),
    row("int::mul", &[(In, Int), (In, Int), (Out, Int)], Kind::Functional, Op::Mul),
    row("int::div", &[(In, Int), (In, Int), (Out, Int)], Kind::Functional, Op::Div),
    row("int::mod", &[(In, Int), (In, Int), (Out, Int)], Kind::Functional, Op::Mod),
    row("rat::add", &[(In, Rat), (In, Rat), (Out, Rat)], Kind::Functional, Op::RatAdd),
    row("rat::sub", &[(In, Rat), (In, Rat), (Out, Rat)], Kind::Functional, Op::RatSub),
    row("rat::mul", &[(In, Rat), (In, Rat), (Out, Rat)], Kind::Functional, Op::RatMul),
    row("rat::div", &[(In, Rat), (In, Rat), (Out, Rat)], Kind::Functional, Op::RatDiv),
    row("rat::make", &[(In, Int), (In, Int), (Out, Rat)], Kind::Functional, Op::RatMake),
    row("rat::num", &[(In, Rat), (Out, Int)], Kind::Functional, Op::RatNum),
    row("rat::den", &[(In, Rat), (Out, Int)], Kind::Functional, Op::RatDen),
    row("rat::of_int", &[(In, Int), (Out, Rat)], Kind::Functional, Op::RatOfInt),
    row("rat::floor", &[(In, Rat), (Out, Int)], Kind::Functional, Op::RatFloor),
    row("ord::lt", &[(In, Alpha), (In, Alpha)], Kind::Test, Op::Lt),
    row("ord::le", &[(In, Alpha), (In, Alpha)], Kind::Test, Op::Le),
    row("ord::eq", &[(In, Alpha), (In, Alpha)], Kind::Test, Op::Eq),
    row("ord::ne", &[(In, Alpha), (In, Alpha)], Kind::Test, Op::Ne),
    row("string::length", &[(In, Str), (Out, Int)], Kind::Functional, Op::Length),
    row("string::concat", &[(In, Str), (In, Str), (Out, Str)], Kind::Functional, Op::Concat),
    row("string::slice", &[(In, Str), (In, Int), (In, Int), (Out, Str)], Kind::Functional, Op::Slice),
    row("string::code", &[(In, Str), (In, Int), (Out, Int)], Kind::Functional, Op::Code),
    row("string::of_code", &[(In, Int), (Out, Str)], Kind::Functional, Op::OfCode),
    row("string::of_int", &[(In, Int), (Out, Str)], Kind::Functional, Op::OfInt),
    row("string::to_int", &[(In, Str), (Out, Int)], Kind::Functional, Op::ToInt),
    row("set::insert", &[(In, Alpha), (In, SetOfAlpha), (Out, SetOfAlpha)], Kind::Functional, Op::Insert),
    row("set::union", &[(In, SetOfAlpha), (In, SetOfAlpha), (Out, SetOfAlpha)], Kind::Functional, Op::Union),
    row("set::inter", &[(In, SetOfAlpha), (In, SetOfAlpha), (Out, SetOfAlpha)], Kind::Functional, Op::Inter),
    row("set::diff", &[(In, SetOfAlpha), (In, SetOfAlpha), (Out, SetOfAlpha)], Kind::Functional, Op::Diff),
    row("set::card", &[(In, SetOfAlpha), (Out, Int)], Kind::Functional, Op::Card),
    row("set::min", &[(In, SetOfAlpha), (Out, Alpha)], Kind::Functional, Op::Min),
    row("set::max", &[(In, SetOfAlpha), (Out, Alpha)], Kind::Functional, Op::Max),
    row("set::to_list", &[(In, SetOfAlpha), (Out, ListOfAlpha)], Kind::Functional, Op::ToList),
];

/// The built-in of that name, if the table has one.
pub fn builtin(name: &str) -> Option<&'static Builtin> {
    BUILTINS.iter().find(|b| b.name == name)
}

/// The reserved namespaces of §1.1: the built-ins have qualified names in them, later
/// additions to the prelude will, and nothing can be declared in them.
pub const RESERVED_NAMESPACES: &[&str] =
    &["int", "rat", "string", "ord", "set", "list", "option", "pair", "ch", "fut", "prom", "std"];

/// The namespace of a qualified name `ns::name` (§1.1), or `None` for a plain name.
pub fn namespace(name: &str) -> Option<&str> {
    name.split_once("::").map(|(ns, _)| ns)
}

/// Whether a qualified name is in a reserved namespace (§1.1).
pub fn in_reserved_namespace(name: &str) -> bool {
    namespace(name).is_some_and(|ns| RESERVED_NAMESPACES.contains(&ns))
}

/// What is said about a query of a name in a reserved namespace that is no built-in.
pub fn no_such_builtin(name: &str) -> String {
    format!(
        "`{name}` is in a reserved namespace and is not a built-in: the table of §1.8 has no such name, and nothing can be declared there (§1.1; query)"
    )
}

/// Whether a symbol belongs to the class of built-in symbols (§1.1): `member`, or a
/// qualified name in a reserved namespace, whether or not the table holds it. Such a name
/// cannot be declared, bound or given clauses. A qualified name in any other namespace is a
/// name like any other, which a program may declare (since v0.11).
pub fn is_builtin_symbol(name: &str) -> bool {
    name == MEMBER || in_reserved_namespace(name)
}

/// The completions of a built-in at given inputs, as few as they mostly are.
#[derive(Clone, PartialEq, Eq, Debug)]
pub enum Completions {
    /// None: a test that fails, or a partial built-in without a value here.
    None,
    /// The empty one: a test that holds.
    Holds,
    /// One, for a single `−` position.
    One(Term),
    /// Those of `member`: the elements of its set, one completion each.
    Elements(Elems),
}

/// What an arithmetic built-in or a comparison gives for two small integers ([`Builtin::small`]).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Small {
    None,
    Holds,
    One(i64),
}

/// The built-ins that a machine may compute in one instruction where its integers are small: addition,
/// subtraction and multiplication, and the comparisons ([`Builtin::int_op`]).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum IntOp {
    Add,
    Sub,
    Mul,
    Lt,
    Le,
    Eq,
    Ne,
}

impl Builtin {
    /// Which of the operations of [`IntOp`] it is, if any.
    pub fn int_op(&self) -> Option<IntOp> {
        Some(match self.op {
            Op::Add => IntOp::Add,
            Op::Sub => IntOp::Sub,
            Op::Mul => IntOp::Mul,
            Op::Lt => IntOp::Lt,
            Op::Le => IntOp::Le,
            Op::Eq => IntOp::Eq,
            Op::Ne => IntOp::Ne,
            _ => return None,
        })
    }

    /// The completions at two integers in the range of `i64`, for `int::add`, `sub`, `mul`,
    /// `div` and `mod` and the comparisons: what [`Builtin::complete`] gives, without a term. `None`
    /// if the value is not in that range, or for any other built-in: then `complete` tells.
    pub fn small(&self, x: i64, y: i64) -> Option<Small> {
        let test = |holds: bool| Some(if holds { Small::Holds } else { Small::None });
        // Floored division (§1.8): the remainder is zero or has the sign of the divisor.
        let off = |r: i64| r != 0 && (r < 0) != (y < 0);
        match self.op {
            Op::Add => x.checked_add(y).map(Small::One),
            Op::Sub => x.checked_sub(y).map(Small::One),
            Op::Mul => x.checked_mul(y).map(Small::One),
            Op::Div | Op::Mod if y == 0 => Some(Small::None),
            Op::Div => x.checked_div(y).map(|q| Small::One(q - i64::from(off(x % y)))),
            // Only the quotient of −2^63 by −1 is out of the range, not its remainder, which is 0.
            Op::Mod => Some(Small::One(match x.wrapping_rem(y) {
                r if off(r) => r + y,
                r => r,
            })),
            Op::Lt => test(x < y),
            Op::Le => test(x <= y),
            Op::Eq => test(x == y),
            Op::Ne => test(x != y),
            _ => None,
        }
    }

    /// Whether a comparison holds between two values; `None` for any other built-in.
    pub fn compare(&self, x: &Term, y: &Term) -> Option<bool> {
        match self.op {
            Op::Lt => Some(canon_cmp(x, y) == Ordering::Less),
            Op::Le => Some(canon_cmp(x, y) != Ordering::Greater),
            Op::Eq => Some(x == y),
            Op::Ne => Some(x != y),
            _ => None,
        }
    }

    pub fn arity(&self) -> usize {
        self.params.len()
    }

    /// Whether the schema has the type parameter `⋄α`.
    pub fn is_generic(&self) -> bool {
        self.params.iter().any(|(_, s)| matches!(s, Alpha | SetOfAlpha | ListOfAlpha))
    }

    /// A test has no `−` position (§1.8).
    pub fn is_test(&self) -> bool {
        self.kind == Kind::Test
    }

    /// The instance of the schema at `⋄α = alpha`, as moded parameter types (§1.8).
    pub fn instance(&self, alpha: &Ty) -> Vec<(Mode, Ty)> {
        self.params
            .iter()
            .map(|(m, s)| {
                let t = match s {
                    Alpha => alpha.clone(),
                    SetOfAlpha => Ty::set(alpha.clone()),
                    ListOfAlpha => Ty::list(alpha.clone()),
                    Int => Ty::Int,
                    Rat => Ty::Rat,
                    Str => Ty::Str,
                };
                (*m, t)
            })
            .collect()
    }

    /// The completions `C_b(v̄)` at the values `inputs` of the `+` positions, in order: each a
    /// tuple of values for the `−` positions, ascending in `≺` (§1.8, §3.4). A partial
    /// built-in gives none where it has no completion. An error means that the inputs do not
    /// have the shape of any instance, which a well-typed realized query never produces.
    pub fn completions(&self, inputs: &[Term]) -> Result<Vec<Vec<Term>>, String> {
        Ok(match self.complete(inputs)? {
            Completions::None => Vec::new(),
            Completions::Holds => vec![Vec::new()],
            Completions::One(v) => vec![vec![v]],
            Completions::Elements(elems) => elems.iter().map(|v| vec![v.clone()]).collect(),
        })
    }

    /// The same without a list of lists.
    pub fn complete(&self, inputs: &[Term]) -> Result<Completions, String> {
        let shape = || format!("`{}` was called with inputs it has no instance for: {inputs:?}", self.name);
        let one = |t: Term| Ok(Completions::One(t));
        let test = |holds: bool| Ok(if holds { Completions::Holds } else { Completions::None });
        let none = || Ok(Completions::None);
        match (self.op, inputs) {
            (Op::Member, [Term::Set(s)]) => Ok(Completions::Elements(s.clone())),
            (Op::Add, [Term::Int(x), Term::Int(y)]) => one(Term::Int(x.add(y))),
            (Op::Sub, [Term::Int(x), Term::Int(y)]) => one(Term::Int(x.sub(y))),
            (Op::Mul, [Term::Int(x), Term::Int(y)]) => one(Term::Int(x.mul(y))),
            (Op::Div, [Term::Int(x), Term::Int(y)]) => match x.div_floor(y) {
                Some(q) => one(Term::Int(q)),
                None => none(),
            },
            (Op::Mod, [Term::Int(x), Term::Int(y)]) => match x.mod_floor(y) {
                Some(r) => one(Term::Int(r)),
                None => none(),
            },
            (Op::Lt | Op::Le | Op::Eq | Op::Ne, [x, y]) => test(self.compare(x, y) == Some(true)),
            (Op::Length, [Term::Str(s)]) => one(Term::Int(count(s.chars().count()))),
            (Op::Concat, [Term::Str(x), Term::Str(y)]) => one(Term::Str(format!("{x}{y}").into())),
            (Op::Slice, [Term::Str(s), Term::Int(i), Term::Int(n)]) => {
                let len = s.chars().count();
                match (index(i), index(n)) {
                    (Some(i), Some(n)) if i.checked_add(n).is_some_and(|end| end <= len) => {
                        one(Term::Str(s.chars().skip(i).take(n).collect::<String>().into()))
                    }
                    _ => none(),
                }
            }
            (Op::Code, [Term::Str(s), Term::Int(i)]) => match index(i).and_then(|i| s.chars().nth(i)) {
                Some(c) => one(Term::Int(Integer::from(i64::from(u32::from(c))))),
                None => none(),
            },
            (Op::OfCode, [Term::Int(x)]) => {
                match x.small().and_then(|x| u32::try_from(x).ok()).and_then(char::from_u32) {
                    Some(c) => one(Term::Str(c.to_string().into())),
                    None => none(),
                }
            }
            (Op::OfInt, [Term::Int(x)]) => one(Term::Str(x.to_string().into())),
            (Op::ToInt, [Term::Str(s)]) => match Integer::parse(s) {
                Some(x) => one(Term::Int(x)),
                None => none(),
            },
            (Op::Insert, [v, Term::Set(s)]) => one(Term::Set(sets::insert(v.clone(), s.clone()))),
            (Op::Union, [Term::Set(x), Term::Set(y)]) => one(Term::Set(sets::union(x.clone(), y.clone()))),
            (Op::Inter, [Term::Set(x), Term::Set(y)]) => {
                one(Term::Set(sets::merge(x, y, [false, true, false]).into()))
            }
            (Op::Diff, [Term::Set(x), Term::Set(y)]) => one(Term::Set(sets::diff(x.clone(), y))),
            (Op::Card, [Term::Set(s)]) => one(Term::Int(count(s.len()))),
            (Op::Min, [Term::Set(s)]) => match s.first() {
                Some(v) => one(v.clone()),
                None => none(),
            },
            (Op::Max, [Term::Set(s)]) => match s.last() {
                Some(v) => one(v.clone()),
                None => none(),
            },
            (Op::ToList, [Term::Set(s)]) => one(list_of(s.iter())),
            (Op::RatMake, [Term::Int(n), Term::Int(d)]) => match Number::make(n, d) {
                Some(q) => one(Term::number(q)),
                None => none(),
            },
            (Op::RatOfInt, [Term::Int(n)]) => one(Term::Int(n.clone())),
            (op, [x, y]) if matches!(op, Op::RatAdd | Op::RatSub | Op::RatMul | Op::RatDiv) => {
                let (Some(x), Some(y)) = (x.as_number(), y.as_number()) else { return Err(shape()) };
                match op {
                    Op::RatAdd => one(Term::number(x.add(&y))),
                    Op::RatSub => one(Term::number(x.sub(&y))),
                    Op::RatMul => one(Term::number(x.mul(&y))),
                    _ => match x.div(&y) {
                        Some(q) => one(Term::number(q)),
                        None => none(),
                    },
                }
            }
            (op, [x]) if matches!(op, Op::RatNum | Op::RatDen | Op::RatFloor) => {
                let Some(x) = x.as_number() else { return Err(shape()) };
                let (num, den) = x.ratio();
                match op {
                    Op::RatNum => one(Term::Int(num)),
                    Op::RatDen => one(Term::Int(den)),
                    _ => one(Term::Int(x.floor())),
                }
            }
            _ => Err(shape()),
        }
    }

    /// The `+` positions, a bit for each, whose set the value may be made of ([`Builtin::complete_with`]): those of
    /// an operation that mostly changes a few elements of a set.
    pub fn changes(&self) -> u8 {
        match self.op {
            Op::Insert => 0b10,
            Op::Union => 0b11,
            Op::Diff => 0b01,
            _ => 0,
        }
    }

    /// The same as [`Builtin::complete`], but the inputs are handed over: of a set that nobody else holds, the
    /// elements become those of the value, and none is copied.
    pub fn complete_with(&self, inputs: &mut [Term]) -> Result<Completions, String> {
        let take = |t: &mut Term| std::mem::replace(t, Term::Int(Integer::ZERO));
        // The elements, which the input does not hold any more.
        let set = |t: &mut Term| {
            let Term::Set(set) = &*t else { return Elems::default() };
            let set = set.clone();
            take(t);
            set
        };
        let value = match (self.op, &mut *inputs) {
            (Op::Insert, [v, s @ Term::Set(_)]) => sets::insert(take(v), set(s)),
            (Op::Union, [x @ Term::Set(_), y @ Term::Set(_)]) => sets::union(set(x), set(y)),
            (Op::Diff, [x @ Term::Set(_), Term::Set(y)]) => sets::diff(set(x), y),
            _ => return self.complete(inputs),
        };
        Ok(Completions::One(Term::Set(value)))
    }
}

/// The constant `nil` and the constructor `cons` of the prelude type `list` (§1.9), with
/// their positions in its declaration.
pub fn nil() -> Term {
    Term::Ctor(Ctor { name: Symbol::new("nil"), idx: 0 }, Vec::new().into())
}

pub fn cons(head: Term, tail: Term) -> Term {
    Term::Ctor(Ctor { name: Symbol::new("cons"), idx: 1 }, vec![head, tail].into())
}

/// The list of the elements in the order given: `cons(v₁, … cons(vₙ, nil) …)`, built from
/// the end so that a long list costs no recursion.
pub fn list(elems: &[Term]) -> Term {
    list_of(elems.iter())
}

fn list_of<'a>(elems: impl DoubleEndedIterator<Item = &'a Term>) -> Term {
    elems.rev().fold(nil(), |tail, v| cons(v.clone(), tail))
}

/// A count as an integer value.
fn count(n: usize) -> Integer {
    Integer::from(i64::try_from(n).expect("a count of elements fits in 64 bits"))
}

/// A position or a length: a non-negative integer that fits in `usize`. Anything else lies
/// outside every string, so the built-ins that take one have no completion there.
fn index(i: &Integer) -> Option<usize> {
    i.small().and_then(|i| usize::try_from(i).ok())
}

#[cfg(test)]
mod tests {
    use super::*;

    /// The short ways of the runtime give what `complete` gives, at every edge of the range.
    #[test]
    fn the_short_ways_give_the_same() {
        let edges = [i64::MIN, i64::MIN + 1, -(1 << 32), -7, -3, -2, -1, 0, 1, 2, 3, 7, 1 << 32];
        let edges: Vec<i64> = edges.into_iter().chain([i64::MAX - 1, i64::MAX]).collect();
        let mut short = std::collections::BTreeMap::new();
        for b in BUILTINS.iter().filter(|b| b.params.iter().filter(|(m, _)| *m == In).count() == 2) {
            for x in &edges {
                for y in &edges {
                    let long = b.complete(&[int(*x), int(*y)]);
                    let same = match b.small(*x, *y) {
                        None => match &long {
                            // Only what the runtime need not know: a value beyond the range.
                            Ok(Completions::One(Term::Int(v))) => {
                                b.name.starts_with("rat") || v.small().is_none()
                            }
                            _ => !b.name.starts_with("int") && !b.name.starts_with("ord"),
                        },
                        Some(Small::None) => long == Ok(Completions::None),
                        Some(Small::Holds) => long == Ok(Completions::Holds),
                        Some(Small::One(v)) => long == Ok(Completions::One(int(v))),
                    };
                    assert!(same, "{} at {x}, {y}: {:?} and {long:?}", b.name, b.small(*x, *y));
                    *short.entry(b.name).or_insert(0) += usize::from(b.small(*x, *y).is_some());
                }
            }
        }
        short.retain(|_, n| *n > 0);
        let all = [
            "int::add", "int::div", "int::mod", "int::mul", "int::sub", "ord::eq", "ord::le", "ord::lt",
            "ord::ne",
        ];
        assert_eq!(short.into_keys().collect::<Vec<_>>(), all);
    }

    fn int(n: i64) -> Term {
        Term::Int(Integer::from(n))
    }
    fn s(x: &str) -> Term {
        Term::Str(x.into())
    }
    fn set(elems: Vec<Term>) -> Term {
        Term::set(elems)
    }
    fn call(name: &str, inputs: &[Term]) -> Vec<Vec<Term>> {
        builtin(name).unwrap().completions(inputs).unwrap()
    }
    fn value(name: &str, inputs: &[Term]) -> Option<Term> {
        let mut c = call(name, inputs);
        assert!(c.len() <= 1, "{name} is functional");
        c.pop().map(|mut t| t.pop().unwrap())
    }

    #[test]
    fn the_table_is_the_table_of_the_specification() {
        assert_eq!(BUILTINS.len(), 34);
        for b in BUILTINS {
            assert!(is_builtin_symbol(b.name), "{}", b.name);
            assert_eq!(b.is_test(), b.params.iter().all(|(m, _)| *m == In), "{}", b.name);
        }
        assert!(builtin("set::sum").is_none(), "no fold over a set is a built-in; folds use set::to_list");
        assert!(is_builtin_symbol("set::sum") && !is_builtin_symbol("member2"));
    }

    #[test]
    fn qualified_names_outside_the_reserved_namespaces_are_not_built_in() {
        // §1.1 of v0.11: every namespace but the reserved ones is open to declarations.
        for ns in RESERVED_NAMESPACES {
            assert!(is_builtin_symbol(&format!("{ns}::x")), "{ns}");
        }
        assert!(is_builtin_symbol("std::now") && is_builtin_symbol(MEMBER));
        assert!(!is_builtin_symbol("lists::len") && !is_builtin_symbol("len"));
        assert!(!is_builtin_symbol("ints::add") && !is_builtin_symbol("Int::add"));
        assert_eq!(namespace("lists::len"), Some("lists"));
        assert_eq!(namespace("len"), None);
    }

    #[test]
    fn integer_cases_of_the_controls() {
        let big = Term::Int(Integer::parse("18446744073709551616").unwrap());
        assert_eq!(value("int::mul", &[int(4294967296), int(4294967296)]), Some(big)); // B10
        assert_eq!(call("int::div", &[int(7), int(0)]), Vec::<Vec<Term>>::new()); // B11
        assert_eq!(value("int::div", &[int(-7), int(2)]), Some(int(-4))); // B12
        assert_eq!(value("int::mod", &[int(-7), int(2)]), Some(int(1)));
        assert_eq!(value("int::div", &[int(7), int(-2)]), Some(int(-4))); // B13
        assert_eq!(value("int::mod", &[int(7), int(-2)]), Some(int(-1)));
    }

    #[test]
    fn tests_compare_by_the_canonical_order() {
        assert_eq!(call("ord::lt", &[s("Z"), s("a")]), vec![Vec::new()]); // B14
        assert!(call("ord::lt", &[int(1), int(1)]).is_empty()); // B15, R24
        assert_eq!(call("ord::le", &[int(1), int(1)]), vec![Vec::new()]);
        assert!(call("ord::ne", &[set(vec![int(2), int(1)]), set(vec![int(1), int(2)])]).is_empty());
        assert_eq!(call("ord::lt", &[set(vec![int(1)]), set(vec![int(1), int(0)])]), Vec::<Vec<Term>>::new());
        assert_eq!(call("ord::lt", &[set(vec![int(0), int(1)]), set(vec![int(1)])]), vec![Vec::new()]);
    }

    #[test]
    fn strings_count_scalar_values() {
        let st = value("string::concat", &[s("aß"), s("𝄞")]).unwrap();
        assert_eq!(value("string::length", std::slice::from_ref(&st)), Some(int(3))); // B16
        assert_eq!(value("string::slice", &[st.clone(), int(1), int(2)]), Some(s("ß𝄞")));
        assert_eq!(value("string::slice", &[st.clone(), int(3), int(0)]), Some(s("")));
        assert_eq!(value("string::slice", &[st.clone(), int(2), int(2)]), None);
        assert_eq!(value("string::slice", &[st.clone(), int(-1), int(1)]), None);
        assert_eq!(value("string::code", &[st.clone(), int(2)]), Some(int(119070)));
        assert_eq!(value("string::code", &[st, int(3)]), None);
        assert_eq!(value("string::of_code", &[int(223)]), Some(s("ß")));
        assert_eq!(value("string::of_code", &[int(0xD800)]), None);
        assert_eq!(value("string::of_code", &[int(0x110000)]), None);
        assert_eq!(value("string::of_int", &[int(-7)]), Some(s("-7")));
        assert_eq!(value("string::to_int", &[s("-007")]), Some(int(-7)));
        assert_eq!(value("string::to_int", &[s("-0")]), Some(int(0)));
        for bad in ["", "-", "+1", " 1", "1 ", "1a", "٣"] {
            assert_eq!(value("string::to_int", &[s(bad)]), None, "{bad:?}");
        }
    }

    #[test]
    fn sets_stay_canonical() {
        let s12 = set(vec![int(1), int(2)]);
        assert_eq!(value("set::insert", &[int(2), s12.clone()]), Some(s12.clone())); // B17
        assert_eq!(value("set::insert", &[int(0), s12.clone()]), Some(set(vec![int(0), int(1), int(2)])));
        let s23 = set(vec![int(2), int(3)]);
        assert_eq!(value("set::union", &[s12.clone(), s23.clone()]), Some(set(vec![int(1), int(2), int(3)])));
        assert_eq!(value("set::inter", &[s12.clone(), s23.clone()]), Some(set(vec![int(2)])));
        assert_eq!(value("set::diff", &[s12.clone(), s23.clone()]), Some(set(vec![int(1)])));
        assert_eq!(value("set::card", &[set(vec![])]), Some(int(0))); // R23
        assert_eq!(value("set::min", std::slice::from_ref(&s23)), Some(int(2)));
        assert_eq!(value("set::max", &[s23]), Some(int(3)));
        assert_eq!(value("set::min", &[set(vec![])]), None);
        assert_eq!(call("member", &[set(vec![int(2), int(1)])]), vec![vec![int(1)], vec![int(2)]]);
    }

    fn rat(n: i64, d: i64) -> Term {
        Term::number(Number::make(&Integer::from(n), &Integer::from(d)).unwrap())
    }

    #[test]
    fn rationals_are_exact_and_in_lowest_terms() {
        let half = value("rat::make", &[int(2), int(4)]).unwrap(); // B22
        assert_eq!(half, rat(1, 2));
        assert_eq!(value("rat::make", &[int(-1), int(-2)]), Some(rat(1, 2)));
        assert_eq!(value("rat::add", &[half.clone(), rat(1, 3)]), Some(rat(5, 6)));
        let q = value("rat::make", &[int(3), int(-6)]).unwrap(); // B23
        assert_eq!(value("rat::num", std::slice::from_ref(&q)), Some(int(-1)));
        assert_eq!(value("rat::den", std::slice::from_ref(&q)), Some(int(2)));
        assert_eq!(value("rat::mul", &[q, int(-4)]), Some(int(2)));
        assert_eq!(value("rat::floor", &[rat(-7, 2)]), Some(int(-4))); // B24
        assert_eq!(call("rat::make", &[int(1), int(0)]), Vec::<Vec<Term>>::new()); // B25
        assert_eq!(call("rat::div", &[int(1), int(0)]), Vec::<Vec<Term>>::new());
        assert_eq!(value("rat::of_int", &[int(5)]), Some(int(5)));
        assert_eq!(value("rat::num", &[int(5)]), Some(int(5)));
        assert_eq!(value("rat::den", &[int(5)]), Some(int(1)));
        // The integer two and the rational 4/2 are one value (B27, R29).
        assert_eq!(rat(4, 2), int(2));
        assert_eq!(call("ord::eq", &[rat(4, 2), int(2)]), vec![Vec::new()]);
        assert_eq!(call("ord::lt", &[rat(1, 3), rat(1, 2)]), vec![Vec::new()]);
        assert_eq!(call("ord::lt", &[int(0), rat(1, 3)]), vec![Vec::new()]);
        // B26: four literals, three values, the greatest is 1/2.
        let s = set(vec![rat(1, 2), rat(1, 3), int(0), rat(2, 4)]);
        assert_eq!(value("set::card", std::slice::from_ref(&s)), Some(int(3)));
        assert_eq!(value("set::max", &[s]), Some(rat(1, 2)));
    }

    #[test]
    fn to_list_gives_the_elements_in_canonical_order() {
        let l = value("set::to_list", &[set(vec![int(3), int(1), int(2)])]).unwrap(); // B19
        assert_eq!(l.to_string(), "cons(1,cons(2,cons(3,nil)))");
        assert_eq!(value("set::to_list", &[set(vec![])]).unwrap().to_string(), "nil");
    }

    #[test]
    fn inputs_of_the_wrong_shape_are_reported() {
        assert!(builtin("int::add").unwrap().completions(&[s("1"), int(1)]).is_err());
    }
}
