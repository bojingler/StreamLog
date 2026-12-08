//! The uncontrolled harness of specification §5.2: the harness is the environment and
//! nothing more. Scheduling is the machine's own; the harness sees the visible events and
//! the quiescent states, supplies inputs at quiescence, and inspects prefix futures.

use crate::script::Item;
use streamlog_core::{FutState, Label, Outcome, Symbol, Term};

/// What the harness sees of a run, one point at a time.
#[derive(Clone, PartialEq, Eq, Debug)]
pub enum Observation {
    /// A visible event `c!v` or `err(e)`.
    Event(Label),
    /// The state is quiescent (§4.4): some task can receive from the environment, and
    /// nothing else can move.
    Quiescent,
    /// The run has halted with `✓` or `δ`.
    Outcome(Outcome),
}

impl std::fmt::Display for Observation {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            Observation::Event(l) => write!(f, "{l}"),
            Observation::Quiescent => f.write_str("quiescent"),
            Observation::Outcome(o) => write!(f, "{}", Label::Halt(*o)),
        }
    }
}

/// The test mode of a machine under the uncontrolled harness.
pub trait Uncontrolled {
    /// Runs under the machine's own scheduler up to the next point the harness can see.
    /// `Err` reports that the watchdog expired, with what is known, or an internal fault.
    fn observe(&mut self) -> Result<Observation, String>;
    /// `in(c, v)`: the input `c?v`. Scripts issue it only at quiescence.
    fn input(&mut self, channel: &Symbol, value: &Term) -> Result<(), String>;
    /// `inspect(φ)` for a future bound by the `ν` prefix of the initial process.
    fn inspect(&self, future: &Symbol) -> Option<FutState>;
}

/// Runs a script (§5.2). The run passes iff it produces exactly the script: the same
/// visible events in the same order, quiescence exactly where the script has it, and every
/// inspection as stated. A script that ends with `stop` ends the run there.
pub fn run_uncontrolled(machine: &mut dyn Uncontrolled, script: &[Item]) -> Result<(), String> {
    for (i, item) in script.iter().enumerate() {
        let expected = match item {
            Item::Stop => return Ok(()),
            Item::In(c, v) => {
                machine.input(c, v).map_err(|why| format!("`{item}`: {why}"))?;
                continue;
            }
            Item::Inspect(phi, state) => {
                match machine.inspect(phi) {
                    Some(found) if &found == state => {}
                    Some(found) => return Err(format!("`{item}` fails: the store has {found:?}")),
                    None => {
                        return Err(format!(
                            "`{item}`: no such future in the ν prefix of the initial process"
                        ));
                    }
                }
                continue;
            }
            Item::Quiescent => Observation::Quiescent,
            Item::Event(Label::Halt(outcome)) => Observation::Outcome(*outcome),
            Item::Event(label) => Observation::Event(label.clone()),
        };
        let seen = machine.observe().map_err(|why| format!("at script point {} (`{item}`): {why}", i + 1))?;
        if seen != expected {
            return Err(format!("the run produces `{seen}` where the script has `{item}` (point {})", i + 1));
        }
    }
    Ok(())
}
