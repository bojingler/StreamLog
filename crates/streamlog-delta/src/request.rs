//! Requests and answers: what a task at a bulk query asks of the engine, and what comes
//! back (specification §3.6, R-GPU-ALL; `docs/device-abi.md`, *Requests*).
//!
//! A request is read-only and is determined by the task's process while the task stands at
//! the head of its query (§5.1, *Staging and commitment*, rule 1). It carries the query
//! `p(ū)` as a pattern over the rows of `ext(p)` and names the columns the template needs.
//! The template itself, the construction of the set and the comparison with the
//! destination stay with the task, at its commit.

use std::cmp::Ordering;
use streamlog_core::{Symbol, Term, canon_cmp};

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

/// A request for the answers of one query.
#[derive(Clone, PartialEq, Eq, Debug)]
pub struct Request {
    pub pred: Symbol,
    pub args: Vec<Arg>,
    /// The columns to return: those of the query variables that occur in the template,
    /// ascending and without repetition.
    pub project: Vec<usize>,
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
        Ok((vs, Request { pred: self.pred.clone(), args, project }))
    }
}

/// The answer to a request: the distinct projections of the matching rows, ascending in
/// the canonical order on tuples. With an empty projection it is one empty row if some
/// row matched and nothing otherwise.
#[derive(Clone, PartialEq, Eq, Debug, Default)]
pub struct Answer {
    pub rows: Vec<Vec<Term>>,
}

/// The canonical order `≺` on tuples of one length: lexicographic.
pub fn tuple_cmp(a: &[Term], b: &[Term]) -> Ordering {
    for (x, y) in a.iter().zip(b) {
        match canon_cmp(x, y) {
            Ordering::Equal => {}
            other => return other,
        }
    }
    a.len().cmp(&b.len())
}

impl Answer {
    /// The answer with the given projected rows, in any order and with repetitions.
    pub fn from_rows(mut rows: Vec<Vec<Term>>) -> Answer {
        rows.sort_by(|a, b| tuple_cmp(a, b));
        rows.dedup();
        Answer { rows }
    }
}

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
