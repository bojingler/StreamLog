//! The tables that calls of `member` make of set values.

use std::cmp::Ordering;
use std::sync::Arc;
use streamlog_core::threads::in_parts;
use streamlog_core::{Ctor, Term, Ty, Var, canon_cmp};

/// The pattern of a call of `member`, its variables numbered as they first occur, from left to
/// right.
#[derive(Clone, Debug, PartialEq)]
pub enum Pattern {
    Var(usize),
    /// A part without variables.
    Value(Term),
    Ctor(Ctor, Vec<Pattern>),
    Tup(Vec<Pattern>),
}

impl Pattern {
    /// The pattern of a term; `vars` gets the variables that it does not have yet.
    pub fn of(t: &Term, vars: &mut Vec<Var>) -> Pattern {
        let mut all = |args: &[Term]| args.iter().map(|a| Pattern::of(a, vars)).collect();
        match t {
            _ if t.is_ground() => Pattern::Value(t.clone()),
            Term::Ctor(c, args) => Pattern::Ctor(c.clone(), all(args)),
            Term::Tup(args) => Pattern::Tup(all(args)),
            Term::Var(x) => Pattern::Var(vars.iter().position(|y| y == x).unwrap_or_else(|| {
                vars.push(x.clone());
                vars.len() - 1
            })),
            _ => Pattern::Value(t.clone()),
        }
    }

    /// Whether the value matches; `row` gets what the variables take in it. They come in the order
    /// of their numbers, so one that has no value yet is the next one.
    fn matches(&self, v: &Term, row: &mut Vec<Term>) -> bool {
        let mut all = |patterns: &[Pattern], args: &[Term]| {
            patterns.len() == args.len() && patterns.iter().zip(args).all(|(p, a)| p.matches(a, row))
        };
        match (self, v) {
            (Pattern::Ctor(c, patterns), Term::Ctor(d, args)) => c == d && all(patterns, args),
            (Pattern::Tup(patterns), Term::Tup(args)) => all(patterns, args),
            (Pattern::Var(k), _) => match row.get(*k) {
                Some(known) => known == v,
                None => {
                    row.push(v.clone());
                    true
                }
            },
            (Pattern::Value(t), _) => t == v,
            _ => false,
        }
    }
}

/// The call `member(t, S)` as a table: the values that the variables of `t` take in the elements
/// of `S` that match it.
#[derive(Clone, Debug)]
pub struct Elements {
    pub set: Arc<[Term]>,
    pub pattern: Pattern,
    /// The types of the variables.
    pub types: Vec<Ty>,
}

impl Elements {
    /// Whether the two are the same table. Two sets that are equal and not one in memory count as
    /// different: to compare them would take as long as to go through one.
    pub fn same(&self, other: &Elements) -> bool {
        Arc::ptr_eq(&self.set, &other.set) && self.types == other.types && self.pattern == other.pattern
    }

    /// The rows. No two are equal: elements that differ and match the pattern differ at a variable.
    /// They ascend as the elements do, whose parts are compared from left to right too.
    /// The row that an element gives, if it matches.
    pub fn row(&self, element: &Term) -> Option<Vec<Term>> {
        let mut row = Vec::with_capacity(self.types.len());
        self.pattern.matches(element, &mut row).then_some(row)
    }

    pub fn rows(&self) -> Vec<Vec<Term>> {
        let found = in_parts(&self.set, |_, elements| {
            let mut rows = Vec::with_capacity(elements.len());
            rows.extend(elements.iter().filter_map(|element| self.row(element)));
            rows
        });
        let mut found = found.into_iter();
        let first = found.next().unwrap_or_default();
        found.fold(first, |mut all, rows| {
            all.extend(rows);
            all
        })
    }
}

/// Whether two values are equal, which is mostly seen by where they are: the sets of a program that changes one share
/// their elements.
fn is(a: &Term, b: &Term) -> bool {
    match (a, b) {
        (Term::Ctor(c, xs), Term::Ctor(d, ys)) if xs.same(ys) => c == d,
        (Term::Str(x), Term::Str(y)) => Arc::ptr_eq(x, y) || x == y,
        (Term::Int(x), Term::Int(y)) => x == y,
        _ => a == b,
    }
}

/// What two sets do not have in common.
#[derive(Debug, Default, PartialEq)]
pub struct Difference {
    pub gone: Vec<Term>,
    pub come: Vec<Term>,
}

/// What of the set `old` is not in `new`, and what is new there; `None` if that is more than `most` elements. Both ascend.
pub fn difference(old: &Arc<[Term]>, new: &Arc<[Term]>, most: usize) -> Option<Difference> {
    let mut found = Difference::default();
    if Arc::ptr_eq(old, new) {
        return Some(found);
    }
    if old.len().abs_diff(new.len()) > most {
        return None;
    }
    let (mut i, mut j) = (0, 0);
    loop {
        // Long stretches are the same.
        let alike = old[i..].iter().zip(&new[j..]).take_while(|(a, b)| is(a, b)).count();
        (i, j) = (i + alike, j + alike);
        match (old.get(i), new.get(j)) {
            (None, None) => return Some(found),
            (Some(a), b) if b.is_none_or(|b| canon_cmp(a, b) == Ordering::Less) => {
                found.gone.push(a.clone());
                i += 1;
            }
            (_, Some(b)) => {
                found.come.push(b.clone());
                j += 1;
            }
            (Some(_), None) => unreachable!("what is left of the old set is gone"),
        }
        if found.gone.len() + found.come.len() > most {
            return None;
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::conformance::Rng;
    use std::collections::BTreeSet;

    #[test]
    fn two_sets_differ_in_what_only_one_of_them_has() {
        let rng = &mut Rng::new(5);
        for _ in 0..500 {
            let n = 1 + rng.below(20);
            let mut some = || (0..rng.below(20)).map(|_| rng.below(n) as i64).collect::<BTreeSet<i64>>();
            let (old, new) = (some(), some());
            let set = |of: &BTreeSet<i64>| of.iter().map(|x| Term::int(*x)).collect::<Vec<_>>();
            let (a, b): (Arc<[Term]>, Arc<[Term]>) = (set(&old).into(), set(&new).into());
            let gone: BTreeSet<i64> = old.difference(&new).copied().collect();
            let come: BTreeSet<i64> = new.difference(&old).copied().collect();
            let all = gone.len() + come.len();
            let expected = Difference { gone: set(&gone), come: set(&come) };
            assert_eq!(difference(&a, &b, all), Some(expected));
            assert!(all == 0 || difference(&a, &b, all - 1).is_none());
        }
    }
}
