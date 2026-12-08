//! Observable vocabulary shared by every machine: errors, future states, labels and
//! outcomes (spec §3.1, §3.2, §4.4).

use crate::ids::Symbol;
use crate::term::Term;
use std::fmt;

/// Errors `e ::= fail | poisoned(e)` (§3.1).
#[derive(Clone, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub enum ErrorValue {
    Fail,
    Poisoned(Box<ErrorValue>),
}

impl fmt::Display for ErrorValue {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            ErrorValue::Fail => f.write_str("fail"),
            ErrorValue::Poisoned(e) => write!(f, "poisoned({e})"),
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

/// Transition labels `ℓ` (§3.2).
#[derive(Clone, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub enum Label {
    /// `τ`
    Tau,
    /// `c!v`: output on an environment channel.
    Out(Symbol, Term),
    /// `c?v`: input from an environment channel.
    In(Symbol, Term),
    /// `err(e)`
    Err(ErrorValue),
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
            Label::Halt(Outcome::Completed) => f.write_str("✓"),
            Label::Halt(Outcome::Deadlocked) => f.write_str("δ"),
        }
    }
}
