//! The reserved spellings of operator notation in a program *as written*. Operator notation is
//! concrete syntax and not part of the specification (§6, item 15; Appendix C): a program as
//! written may hold these forms, and the checker elaborates them into calls of built-ins
//! before anything runs (`streamlog_check::elaborate`; docs/language/syntax.md, *Operators and
//! lists*). No program can spell them, because no identifier starts with `#`.
//!
//! - An arithmetic expression is a [`Term::Ctor`] whose constructor is one of the
//!   [`Arith`] symbols; the constructor's `idx` numbers the occurrence, so that the type the
//!   checker finds for it can be looked up when it is elaborated.
//! - A comparison is a [`Query`] of one of the [`Cmp`] symbols.
//! - A condition, or the query of `once` or of an all form, that is written with notation is
//!   the query `#cond(k)`; its atoms are the goal `k` of [`crate::Program::conds`].

use crate::{Ctor, Integer, Query, Symbol, Term};

/// The arithmetic operators of the notation.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Arith {
    Add,
    Sub,
    Mul,
    /// `/`, on `rat` only.
    Div,
    /// `div`, floored, on `int` only.
    IntDiv,
    /// `mod`, floored, on `int` only.
    Mod,
    /// Negation `-a`.
    Neg,
}

impl Arith {
    pub const ALL: [Arith; 7] =
        [Arith::Add, Arith::Sub, Arith::Mul, Arith::Div, Arith::IntDiv, Arith::Mod, Arith::Neg];

    /// The reserved constructor symbol of the operator.
    pub fn symbol(self) -> &'static str {
        match self {
            Arith::Add => "#add",
            Arith::Sub => "#sub",
            Arith::Mul => "#mul",
            Arith::Div => "#div",
            Arith::IntDiv => "#idiv",
            Arith::Mod => "#mod",
            Arith::Neg => "#neg",
        }
    }

    pub fn of(name: &str) -> Option<Arith> {
        Arith::ALL.into_iter().find(|a| a.symbol() == name)
    }

    /// How the operator is written.
    pub fn spelling(self) -> &'static str {
        match self {
            Arith::Add => "+",
            Arith::Sub | Arith::Neg => "-",
            Arith::Mul => "*",
            Arith::Div => "/",
            Arith::IntDiv => "div",
            Arith::Mod => "mod",
        }
    }

    /// The operator between its operands, with spaces; for negation, the sign.
    pub fn infix(self) -> &'static str {
        match self {
            Arith::Add => " + ",
            Arith::Sub => " - ",
            Arith::Mul => " * ",
            Arith::Div => " / ",
            Arith::IntDiv => " div ",
            Arith::Mod => " mod ",
            Arith::Neg => "-",
        }
    }

    /// Binding strength: negation binds tightest, then the products, then the sums.
    pub fn precedence(self) -> u8 {
        match self {
            Arith::Neg => 3,
            Arith::Mul | Arith::Div | Arith::IntDiv | Arith::Mod => 2,
            Arith::Add | Arith::Sub => 1,
        }
    }

    /// Whether the operation has an answer for all inputs: `+`, `-`, `*` and negation.
    /// Division and remainder have none for a zero divisor.
    pub fn total(self) -> bool {
        matches!(self, Arith::Add | Arith::Sub | Arith::Mul | Arith::Neg)
    }

    /// The built-in the operator stands for, at `int` (`rat` false) or at `rat`. Negation is
    /// a subtraction from zero. `None` where the operator is ill-typed.
    pub fn builtin(self, rat: bool) -> Option<&'static str> {
        Some(match (self, rat) {
            (Arith::Add, false) => "int::add",
            (Arith::Add, true) => "rat::add",
            (Arith::Sub | Arith::Neg, false) => "int::sub",
            (Arith::Sub | Arith::Neg, true) => "rat::sub",
            (Arith::Mul, false) => "int::mul",
            (Arith::Mul, true) => "rat::mul",
            (Arith::Div, true) => "rat::div",
            (Arith::IntDiv, false) => "int::div",
            (Arith::Mod, false) => "int::mod",
            _ => return None,
        })
    }

    /// The expression node `op(args)`, occurrence `id`.
    pub fn node(self, id: u32, args: Vec<Term>) -> Term {
        Term::Ctor(Ctor { name: Symbol::new(self.symbol()), idx: id }, args.into())
    }
}

/// The comparisons of the notation: tests in the canonical order (§1.8).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Cmp {
    Lt,
    Le,
    Gt,
    Ge,
    Eq,
    Ne,
}

impl Cmp {
    pub const ALL: [Cmp; 6] = [Cmp::Lt, Cmp::Le, Cmp::Gt, Cmp::Ge, Cmp::Eq, Cmp::Ne];

    pub fn symbol(self) -> &'static str {
        match self {
            Cmp::Lt => "#<",
            Cmp::Le => "#=<",
            Cmp::Gt => "#>",
            Cmp::Ge => "#>=",
            Cmp::Eq => "#==",
            Cmp::Ne => "#\\==",
        }
    }

    pub fn of(name: &str) -> Option<Cmp> {
        Cmp::ALL.into_iter().find(|c| c.symbol() == name)
    }

    /// How the comparison is written in ASCII.
    pub fn spelling(self) -> &'static str {
        &self.symbol()[1..]
    }

    /// The test it stands for, and whether the operands are swapped: `a > b` is
    /// `ord::lt(b, a)`.
    pub fn builtin(self) -> (&'static str, bool) {
        match self {
            Cmp::Lt => ("ord::lt", false),
            Cmp::Le => ("ord::le", false),
            Cmp::Gt => ("ord::lt", true),
            Cmp::Ge => ("ord::le", true),
            Cmp::Eq => ("ord::eq", false),
            Cmp::Ne => ("ord::ne", false),
        }
    }

    /// The query `a op b` as written.
    pub fn query(self, a: Term, b: Term) -> Query {
        Query { pred: Symbol::new(self.symbol()), args: vec![a, b] }
    }

    /// The call of the built-in it stands for.
    pub fn expand(self, a: Term, b: Term) -> Query {
        let (pred, swap) = self.builtin();
        let args = if swap { vec![b, a] } else { vec![a, b] };
        Query { pred: Symbol::new(pred), args }
    }
}

/// The reserved predicate of a condition written with notation.
pub const COND: &str = "#cond";

/// The query that stands for the condition `k` of [`crate::Program::conds`].
pub fn cond_query(k: usize) -> Query {
    Query { pred: Symbol::new(COND), args: vec![Term::Int(Integer::from(k as i64))] }
}

/// The index of the condition a query stands for, if it is one.
pub fn cond_index(q: &Query) -> Option<usize> {
    if q.pred.as_str() != COND {
        return None;
    }
    match q.args.as_slice() {
        [Term::Int(k)] => k.small().and_then(|k| usize::try_from(k).ok()),
        _ => None,
    }
}

/// The operator, occurrence and operands of an expression node.
pub fn expr(t: &Term) -> Option<(Arith, u32, &[Term])> {
    match t {
        Term::Ctor(c, args) => Arith::of(c.name.as_str()).map(|a| (a, c.idx, args.as_slice())),
        _ => None,
    }
}

/// Whether a term holds an expression node anywhere.
pub fn has_expr(t: &Term) -> bool {
    t.any_subterm(true, |u| expr(u).is_some())
}

/// Whether a query is written with notation: a comparison, a condition, or arguments with
/// expressions.
pub fn query_has_notation(q: &Query) -> bool {
    Cmp::of(q.pred.as_str()).is_some() || cond_index(q).is_some() || q.args.iter().any(has_expr)
}

/// Whether an operand of `parent` needs parentheses to read back as written: an operand that
/// binds less tightly, a right operand that binds equally (the operators associate to the
/// left), and a rational literal right of `/`, which would otherwise read as part of a
/// chain (`x / (3/4)`).
pub fn needs_parens(parent: Arith, child: &Term, right: bool) -> bool {
    match expr(child) {
        Some((op, _, _)) => {
            let (pp, cp) = (parent.precedence(), op.precedence());
            cp < pp || (right && cp == pp && parent != Arith::Neg)
        }
        None => parent == Arith::Div && right && matches!(child, Term::Rat(_)),
    }
}

/// The elements and the tail of a list written as `cons` cells, if the term is one: `[]`
/// has no elements and no tail; `[a, b | t]` has the tail `t`.
pub fn list_view(t: &Term) -> Option<(Vec<&Term>, Option<&Term>)> {
    let mut elems = Vec::new();
    let mut t = t;
    loop {
        match t {
            Term::Ctor(c, args) if c.name.as_str() == "nil" && args.is_empty() => return Some((elems, None)),
            Term::Ctor(c, args) if c.name.as_str() == "cons" && args.len() == 2 => {
                elems.push(&args[0]);
                t = &args[1];
            }
            _ if elems.is_empty() => return None,
            _ => return Some((elems, Some(t))),
        }
    }
}
