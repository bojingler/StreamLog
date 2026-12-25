//! Observable vocabulary shared by every machine: errors, future states, labels and
//! outcomes (spec §3.1, §3.2, §4.4).

use crate::ids::Symbol;
use crate::term::{Ctor, Term};
use std::fmt;

/// Errors `e ::= fail | poisoned(e) | closed | dropped | aborted` (§3.1; the last three
/// since v0.13).
#[derive(Clone, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub enum ErrorValue {
    Fail,
    Poisoned(Box<ErrorValue>),
    /// A receive at the end of a stream, or a send to a channel no one can receive from.
    Closed,
    /// A capability carried by a message that no one can receive any more.
    Dropped,
    /// What a member of a group that failed is removed with (R-KILL).
    Aborted,
}

impl ErrorValue {
    /// `⌜e⌝`, the error as a value of the prelude type `std::error` (§1.9, v0.13): the
    /// alternatives of the declaration in their order, `std::fail` first.
    pub fn to_term(&self) -> Term {
        let ctor = |name: &str, idx: u32, args: Vec<Term>| {
            Term::Ctor(Ctor { name: Symbol::new(name), idx }, args.into())
        };
        match self {
            ErrorValue::Fail => ctor("std::fail", 0, Vec::new()),
            ErrorValue::Poisoned(e) => ctor("std::poisoned", 1, vec![e.to_term()]),
            ErrorValue::Closed => ctor("std::closed", 2, Vec::new()),
            ErrorValue::Dropped => ctor("std::dropped", 3, Vec::new()),
            ErrorValue::Aborted => ctor("std::aborted", 4, Vec::new()),
        }
    }

    /// The error of a value of the type `std::error`, the inverse of [`ErrorValue::to_term`].
    pub fn of_term(term: &Term) -> Option<ErrorValue> {
        let Term::Ctor(c, args) = term else { return None };
        Some(match (c.name.as_str(), &args[..]) {
            ("std::fail", []) => ErrorValue::Fail,
            ("std::poisoned", [e]) => ErrorValue::Poisoned(Box::new(ErrorValue::of_term(e)?)),
            ("std::closed", []) => ErrorValue::Closed,
            ("std::dropped", []) => ErrorValue::Dropped,
            ("std::aborted", []) => ErrorValue::Aborted,
            _ => return None,
        })
    }

    /// The outcome a group reports (§3.1, settling): `std::done` without a mark,
    /// `std::failed(⌜e⌝)` with the mark `e`.
    pub fn outcome(mark: Option<&ErrorValue>) -> Term {
        match mark {
            None => Term::Ctor(Ctor { name: Symbol::new("std::done"), idx: 0 }, Vec::new().into()),
            Some(e) => {
                Term::Ctor(Ctor { name: Symbol::new("std::failed"), idx: 1 }, vec![e.to_term()].into())
            }
        }
    }
}

impl fmt::Display for ErrorValue {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            ErrorValue::Fail => f.write_str("fail"),
            ErrorValue::Poisoned(e) => write!(f, "poisoned({e})"),
            ErrorValue::Closed => f.write_str("closed"),
            ErrorValue::Dropped => f.write_str("dropped"),
            ErrorValue::Aborted => f.write_str("aborted"),
        }
    }
}

/// An entry of the future store `Φ` (§3.1).
#[derive(Clone, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub enum FutState {
    None,
    Some(Term),
    Err(ErrorValue),
}

impl fmt::Display for FutState {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            FutState::None => f.write_str("None"),
            FutState::Some(v) => write!(f, "Some({v})"),
            FutState::Err(e) => write!(f, "Err({e})"),
        }
    }
}

/// The outcome label of a halted run (§3.2, R-HALT).
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub enum Outcome {
    /// `✓`: no task remains.
    Completed,
    /// `δ`: tasks remain and none can move, with or without the environment.
    Deadlocked,
}

/// The diagnostic of a run that did not halt (§5, X4): whether its state was quiescent, that is,
/// whether it was waiting for the environment, on which channels tasks were receiving then,
/// whether an `err` label had been emitted, and how many tasks remained. One line.
pub fn interruption(waiting_on: Option<&[String]>, errors: bool, tasks: usize) -> String {
    let state = match waiting_on {
        Some(channels) => {
            format!("the run was waiting for input on {} (the state was quiescent)", channels.join(", "))
        }
        None => "the run was still going on (the state was not quiescent)".to_string(),
    };
    let errors =
        if errors { "an error was shown (an `err` label)" } else { "no error was shown (no `err` label)" };
    let tasks = if tasks == 1 { "1 task".to_string() } else { format!("{tasks} tasks") };
    format!("{state}; {errors}; {tasks} remained\n")
}

/// Transition labels `ℓ` (§3.2).
#[derive(Clone, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub enum Label {
    /// `τ`
    Tau,
    /// `c!v`: output on an environment channel.
    Out(Symbol, Term),
    /// `c?v`: input from an environment channel.
    In(Symbol, Term),
    /// `err(e)`: a task that is in no group failed.
    Err(ErrorValue),
    /// `caught(e)`: a member of a group failed; the group reports it (v0.13). Not an error of
    /// the run.
    Caught(ErrorValue),
    /// `✓` or `δ`
    Halt(Outcome),
}

impl Label {
    /// Visible labels are everything but `τ` (§3.2).
    pub fn is_visible(&self) -> bool {
        !matches!(self, Label::Tau)
    }
}

impl fmt::Display for Label {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Label::Tau => f.write_str("τ"),
            Label::Out(c, v) => write!(f, "{c}!{v}"),
            Label::In(c, v) => write!(f, "{c}?{v}"),
            Label::Err(e) => write!(f, "err({e})"),
            Label::Caught(e) => write!(f, "caught({e})"),
            Label::Halt(Outcome::Completed) => f.write_str("✓"),
            Label::Halt(Outcome::Deadlocked) => f.write_str("δ"),
        }
    }
}
