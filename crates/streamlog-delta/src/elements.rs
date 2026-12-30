//! The tables that calls of `member` make of set values.

use streamlog_core::threads::in_parts_of;
use streamlog_core::{Ctor, Elems, Term, Ty, Var};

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
    pub set: Elems,
    pub pattern: Pattern,
    /// The types of the variables.
    pub types: Vec<Ty>,
}

impl Elements {
    /// Whether the two are the same table. Two sets that are equal and not one in memory count as
    /// different: to compare them would take as long as to go through one.
    pub fn same(&self, other: &Elements) -> bool {
        self.set.same(&other.set) && self.types == other.types && self.pattern == other.pattern
    }

    /// The rows. No two are equal: elements that differ and match the pattern differ at a variable.
    /// They ascend as the elements do, whose parts are compared from left to right too.
    /// The row that an element gives, if it matches.
    pub fn row(&self, element: &Term) -> Option<Vec<Term>> {
        let mut row = Vec::with_capacity(self.types.len());
        self.pattern.matches(element, &mut row).then_some(row)
    }

    pub fn rows(&self) -> Vec<Vec<Term>> {
        let stretches: Vec<&[Term]> = self.set.stretches().collect();
        let found = in_parts_of(&stretches, |elements| {
            let mut rows = Vec::with_capacity(elements.iter().map(|stretch| stretch.len()).sum());
            rows.extend(elements.iter().copied().flatten().filter_map(|element| self.row(element)));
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
