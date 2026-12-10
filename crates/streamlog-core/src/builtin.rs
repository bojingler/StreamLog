//! The built-in predicates of §1.8: their signature schemas and their completions.
//!
//! A built-in is a pure predicate defined by the specification and not by clauses. It has a
//! signature schema, whose types may contain the type variable `α` (ranging over the
//! name-free value types), and an interpretation `⟦b⟧`, given here as the function from the
//! values at its `+` positions to its completions `C_b(v̄)`: the tuples at its `−` positions,
//! in ascending canonical order. The checker instantiates the schema (§2.3), the reference
//! machine applies S-BUILTIN with the completions (§3.4), and the runtime and the bulk
//! engine call the same function, so each built-in is defined once.
//!
//! The completions depend on the values only, not on the instance at which the checker typed
//! the call (B4): `set::card({}, n)` gives `0` whatever the element type of `{}` was taken to
//! be (§4.5, R23).

use crate::Integer;
use crate::term::{Mode, Term, Ty, canon_cmp};
use std::cmp::Ordering;
use std::sync::Arc;

/// The name of the built-in `member : −α × +set(α)`, the first instance of the schema.
pub const MEMBER: &str = "member";

/// A type in a signature schema. The schemas of v0.9 need only these.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Slot {
    /// The type variable `α`, a name-free value type.
    Alpha,
    /// `set(α)`.
    SetOfAlpha,
    Int,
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
}

use Mode::{In, Out};
use Slot::{Alpha, Int, SetOfAlpha, Str};

const fn row(name: &'static str, params: &'static [(Mode, Slot)], kind: Kind, op: Op) -> Builtin {
    Builtin { name, params, kind, op }
}

/// The built-ins of v0.9, in the order of the table of §1.8. The table is closed: a
/// qualified name that is not in it is not a predicate.
pub const BUILTINS: &[Builtin] = &[
    row(MEMBER, &[(Out, Alpha), (In, SetOfAlpha)], Kind::Several, Op::Member),
    row("int::add", &[(In, Int), (In, Int), (Out, Int)], Kind::Functional, Op::Add),
    row("int::sub", &[(In, Int), (In, Int), (Out, Int)], Kind::Functional, Op::Sub),
    row("int::mul", &[(In, Int), (In, Int), (Out, Int)], Kind::Functional, Op::Mul),
    row("int::div", &[(In, Int), (In, Int), (Out, Int)], Kind::Functional, Op::Div),
    row("int::mod", &[(In, Int), (In, Int), (Out, Int)], Kind::Functional, Op::Mod),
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
];

/// The built-in of that name, if the table has one.
pub fn builtin(name: &str) -> Option<&'static Builtin> {
    BUILTINS.iter().find(|b| b.name == name)
}

/// Whether a symbol belongs to the class of built-in symbols (§1.1): `member` or a qualified
/// name `ns::name`, whether or not the table holds it. No declared symbol, variable,
/// constant or constructor may be one.
pub fn is_builtin_symbol(name: &str) -> bool {
    name == MEMBER || name.contains("::")
}

impl Builtin {
    pub fn arity(&self) -> usize {
        self.params.len()
    }

    /// Whether the schema has the type variable `α`.
    pub fn is_generic(&self) -> bool {
        self.params.iter().any(|(_, s)| matches!(s, Alpha | SetOfAlpha))
    }

    /// A test has no `−` position (§1.8).
    pub fn is_test(&self) -> bool {
        self.kind == Kind::Test
    }

    /// The instance of the schema at `α = alpha`, as moded parameter types (§1.8).
    pub fn instance(&self, alpha: &Ty) -> Vec<(Mode, Ty)> {
        self.params
            .iter()
            .map(|(m, s)| {
                let t = match s {
                    Alpha => alpha.clone(),
                    SetOfAlpha => Ty::set(alpha.clone()),
                    Int => Ty::Int,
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
        let shape = || format!("`{}` was called with inputs it has no instance for: {inputs:?}", self.name);
        let one = |t: Term| Ok(vec![vec![t]]);
        let test = |holds: bool| Ok(if holds { vec![Vec::new()] } else { Vec::new() });
        let none = || Ok(Vec::new());
        match (self.op, inputs) {
            (Op::Member, [Term::Set(s)]) => Ok(s.iter().map(|v| vec![v.clone()]).collect()),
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
            (Op::Lt, [x, y]) => test(canon_cmp(x, y) == Ordering::Less),
            (Op::Le, [x, y]) => test(canon_cmp(x, y) != Ordering::Greater),
            (Op::Eq, [x, y]) => test(x == y),
            (Op::Ne, [x, y]) => test(x != y),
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
            (Op::Insert, [v, Term::Set(s)]) => match s.binary_search_by(|e| canon_cmp(e, v)) {
                Ok(_) => one(Term::Set(s.clone())),
                Err(at) => {
                    let mut elems = Vec::with_capacity(s.len() + 1);
                    elems.extend_from_slice(&s[..at]);
                    elems.push(v.clone());
                    elems.extend_from_slice(&s[at..]);
                    one(Term::Set(Arc::from(elems)))
                }
            },
            (Op::Union, [Term::Set(x), Term::Set(y)]) => one(merge(x, y, true, true, true)),
            (Op::Inter, [Term::Set(x), Term::Set(y)]) => one(merge(x, y, false, true, false)),
            (Op::Diff, [Term::Set(x), Term::Set(y)]) => one(merge(x, y, true, false, false)),
            (Op::Card, [Term::Set(s)]) => one(Term::Int(count(s.len()))),
            (Op::Min, [Term::Set(s)]) => match s.first() {
                Some(v) => one(v.clone()),
                None => none(),
            },
            (Op::Max, [Term::Set(s)]) => match s.last() {
                Some(v) => one(v.clone()),
                None => none(),
            },
            _ => Err(shape()),
        }
    }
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

/// One pass over two ascending sets without duplicates: keeps the elements only in the
/// first, those in both, and those only in the second, as the flags say. The result is
/// ascending and has no duplicates, so it is a set value as it stands (§1.3).
fn merge(x: &[Term], y: &[Term], left: bool, both: bool, right: bool) -> Term {
    let (mut i, mut j) = (0, 0);
    let mut out = Vec::new();
    while i < x.len() && j < y.len() {
        match canon_cmp(&x[i], &y[j]) {
            Ordering::Less => {
                if left {
                    out.push(x[i].clone());
                }
                i += 1;
            }
            Ordering::Greater => {
                if right {
                    out.push(y[j].clone());
                }
                j += 1;
            }
            Ordering::Equal => {
                if both {
                    out.push(x[i].clone());
                }
                i += 1;
                j += 1;
            }
        }
    }
    if left {
        out.extend_from_slice(&x[i..]);
    }
    if right {
        out.extend_from_slice(&y[j..]);
    }
    Term::Set(Arc::from(out))
}

#[cfg(test)]
mod tests {
    use super::*;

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
        assert_eq!(BUILTINS.len(), 24);
        for b in BUILTINS {
            assert!(is_builtin_symbol(b.name), "{}", b.name);
            assert_eq!(b.is_test(), b.params.iter().all(|(m, _)| *m == In), "{}", b.name);
        }
        assert!(builtin("set::sum").is_none(), "dropped from the proposal; v0.9 has no fold over a set");
        assert!(is_builtin_symbol("set::sum") && !is_builtin_symbol("member2"));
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

    #[test]
    fn inputs_of_the_wrong_shape_are_reported() {
        assert!(builtin("int::add").unwrap().completions(&[s("1"), int(1)]).is_err());
    }
}
