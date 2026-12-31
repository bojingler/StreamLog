//! Requests and answers: what a task at a bulk query asks of the engine, and what comes
//! back (specification §3.6, R-GPU-ALL; `docs/implementation/device-contract.md`, *Requests*).
//!
//! A request is read-only and is determined by the task's process while the task stands at
//! the head of its query (§5.1, *Staging and commitment*, rule 1). It carries the query
//! `p(ū)` as a pattern over the rows of `ext(p)` and names the columns the template needs.
//! The construction of the set and the comparison with the destination stay with the task, at its commit. A request may say
//! what the template makes of a row ([`Template`]): an engine that still has the set of the last answer may then give the next one as such.

use crate::tuples::Tuples;
use std::sync::Arc;
use streamlog_core::{Ctor, Symbol, Term};

/// One argument `uⱼ` of the query, under the bindings of the task.
#[derive(Clone, PartialEq, Eq, Debug)]
pub enum Arg {
    /// A ground value: the row must have exactly this value in the column.
    Const(Term),
    /// An unbound variable whose first occurrence is in column `k` (`k ≤ j`): the row must
    /// have equal values in columns `k` and `j`. For `k = j` there is no condition.
    Var(usize),
    /// Anything else, for instance `wrap(s)` with `s` unbound: rows are tuples of
    /// constants, so no row unifies with it.
    Void,
}

/// What the template of a query makes of a row of the answer: constructors over its columns and over values. It has few parts.
#[derive(Clone, PartialEq, Eq, Debug)]
pub enum Template {
    /// The column with this number in the answer.
    Column(usize),
    Is(Term),
    Of(Ctor, Vec<Template>),
}

impl Template {
    /// The only column by itself.
    pub(crate) fn only() -> Arc<Template> {
        Arc::new(Template::Column(0))
    }

    /// The term for a row, of which `constant` gives the columns.
    pub fn under(&self, constant: &dyn Fn(usize) -> Term) -> Term {
        match self {
            Template::Column(w) => constant(*w),
            Template::Is(v) => v.clone(),
            Template::Of(c, parts) => {
                let args: Vec<Term> = parts.iter().map(|part| part.under(constant)).collect();
                Term::Ctor(c.clone(), args.into())
            }
        }
    }

    /// The constant that a column had in the row of which this made the term.
    pub(crate) fn read<'t>(&self, made: &'t Term, column: usize) -> Option<&'t Term> {
        match (self, made) {
            (Template::Column(w), made) if *w == column => Some(made),
            (Template::Of(_, parts), Term::Ctor(_, args)) => {
                parts.iter().zip(args.iter()).find_map(|(part, arg)| part.read(arg, column))
            }
            _ => None,
        }
    }

    /// Whether all of so many columns stand in it: then it makes another term of every row.
    pub(crate) fn has_all(&self, columns: usize) -> bool {
        (0..columns).all(|w| self.has(w))
    }

    fn has(&self, column: usize) -> bool {
        match self {
            Template::Column(w) => *w == column,
            Template::Is(_) => false,
            Template::Of(_, parts) => parts.iter().any(|part| part.has(column)),
        }
    }

    /// How many columns stand in it, if these are the first ones.
    pub(crate) fn columns(&self) -> usize {
        (0..).take_while(|w| self.has(*w)).count()
    }
}

/// A request for the answers of one query.
#[derive(Clone, PartialEq, Eq, Debug)]
pub struct Request {
    pub pred: Symbol,
    pub args: Vec<Arg>,
    /// The columns to return: those of the query variables that occur in the template,
    /// ascending and without repetition.
    pub project: Vec<usize>,
    /// What is made of each row of the answer. The rows are the answer all the same.
    pub template: Option<Arc<Template>>,
}

impl Request {
    /// No row can match: the answer is empty whatever `ext(p)` is.
    pub fn is_void(&self) -> bool {
        self.args.contains(&Arg::Void)
    }

    /// Whether `mgu(ū, ā)` exists for the row `ā`.
    pub fn matches(&self, row: &[Term]) -> bool {
        row.len() == self.args.len()
            && self.args.iter().enumerate().all(|(j, arg)| match arg {
                Arg::Const(c) => row[j] == *c,
                Arg::Var(k) => row[*k] == row[j],
                Arg::Void => false,
            })
    }

    /// The projection of a row.
    pub fn projected(&self, row: &[Term]) -> Vec<Term> {
        self.project.iter().map(|k| row[*k].clone()).collect()
    }

    /// The request as one on the relation instance `p[V̄]` (specification v0.12, §3.6),
    /// where `inputs` are the relation positions of `p`, ascending: the values `V̄` at
    /// them, and the request over the other columns, which are the columns of the
    /// instance's rows, renumbered. The answer to the one is the answer to the other: the
    /// projected columns are output columns, in the same order.
    pub fn at_instance(&self, inputs: &[usize]) -> Result<(Vec<Term>, Request), String> {
        let mut vs = Vec::with_capacity(inputs.len());
        for &i in inputs {
            match self.args.get(i) {
                Some(Arg::Const(v)) => vs.push(v.clone()),
                // The modes make a relation argument ground at the query (§3.6).
                _ => {
                    return Err(format!(
                        "the relation argument in column {i} of `{}` is not a value",
                        self.pred
                    ));
                }
            }
        }
        let outputs: Vec<usize> = (0..self.args.len()).filter(|j| !inputs.contains(j)).collect();
        let column = |k: usize| {
            outputs
                .iter()
                .position(|o| *o == k)
                .ok_or_else(|| format!("column {k} of the request on `{}` is a relation position", self.pred))
        };
        let mut args = Vec::with_capacity(outputs.len());
        for &j in &outputs {
            args.push(match &self.args[j] {
                Arg::Var(k) => Arg::Var(column(*k)?),
                other => other.clone(),
            });
        }
        let project = self.project.iter().map(|k| column(*k)).collect::<Result<_, _>>()?;
        Ok((vs, Request { pred: self.pred.clone(), args, project, template: self.template.clone() }))
    }
}

/// The answer to a request: the distinct projections of the matching rows, ascending in
/// the canonical order on tuples. With an empty projection it is one empty row if some
/// row matched and nothing otherwise.
///
/// The answers of a batch stay as the device gave them, as codes: the task that asked reads the
/// constants at its commit, on its own worker. A batch of many requests has more constants in
/// its answers than one thread should make terms of.
pub type Answer = Tuples;

/// The answer the definition gives, by one pass over the rows of `ext(p)`: the reference
/// for every engine.
pub fn answer(request: &Request, ext: &[Vec<Term>]) -> Answer {
    if request.is_void() {
        return Answer::default();
    }
    Answer::from_rows(
        ext.iter().filter(|row| request.matches(row)).map(|row| request.projected(row)).collect(),
    )
}
