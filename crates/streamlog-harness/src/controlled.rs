//! The controlled harness of specification §5.1: commands, notifications, scripts, the
//! default script, and the interface a machine's test mode must provide.

use crate::script::{balanced, inspection};
use std::fmt;
use streamlog_core::{FutState, Label, Outcome, Program, Symbol};

/// What a completed command reports (§5.1, *Notifications*).
#[derive(Clone, PartialEq, Eq, Debug)]
pub enum Notification {
    /// `reach(X, n)`: the task stands at its n-th query.
    Reach(String, usize),
    Suspended(String),
    Ended(String),
    Failed(String),
    /// `committed(X, n)`: the n-th query of the task succeeded.
    Committed(String, usize),
    /// `woken(Y)`: the command resolved a future on which `Y` was suspended.
    Woken(String),
}

impl fmt::Display for Notification {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Notification::Reach(x, n) => write!(f, "reach({x},{n})"),
            Notification::Suspended(x) => write!(f, "suspended({x})"),
            Notification::Ended(x) => write!(f, "ended({x})"),
            Notification::Failed(x) => write!(f, "failed({x})"),
            Notification::Committed(x, n) => write!(f, "committed({x},{n})"),
            Notification::Woken(x) => write!(f, "woken({x})"),
        }
    }
}

/// One point of a controlled script.
#[derive(Clone, PartialEq, Eq, Debug)]
pub enum Step {
    Release(String),
    Commit(String, usize),
    /// An assertion that the preceding command reported this notification.
    Expect(Notification),
    /// `inspect(φ) = …`, the state oracle.
    Inspect(Symbol, FutState),
}

impl fmt::Display for Step {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Step::Release(x) => write!(f, "release({x})"),
            Step::Commit(x, n) => write!(f, "commit({x},{n})"),
            Step::Expect(n) => write!(f, "{n}"),
            Step::Inspect(phi, FutState::None) => write!(f, "inspect({phi}) = None"),
            Step::Inspect(phi, FutState::Some(v)) => write!(f, "inspect({phi}) = Some({v})"),
            Step::Inspect(phi, FutState::Err(e)) => write!(f, "inspect({phi}) = Err({e})"),
        }
    }
}

/// Where a labelled task stands between two commands.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Position {
    /// At its n-th query, which has not been started.
    AtQuery(usize),
    /// In status `run` and not at a query: at the start, between queries, or woken.
    Run,
    /// Suspended on an unresolved future.
    Suspended,
    /// Ended or failed.
    Gone,
}

/// The test mode of a machine under the controlled harness. Initialization (§5.1) has been
/// performed when a value of this type exists: every component is a task and none has
/// taken a step.
///
/// A command that the protocol does not allow in the current position (a `release` of a
/// task that is suspended or stands at a query, a `commit` of a task that does not stand
/// at that query) is a **script error**: it must do nothing and return `Err`.
pub trait Controlled {
    /// The labels of the components, in textual order.
    fn labels(&self) -> Vec<String>;
    fn position(&self, label: &str) -> Result<Position, String>;
    /// `release(X)`: run `X` to its next stop point.
    fn release(&mut self, label: &str) -> Result<Vec<Notification>, String>;
    /// `commit(X, n)`: the whole n-th query of `X` and nothing after it.
    fn commit(&mut self, label: &str, n: usize) -> Result<Vec<Notification>, String>;
    /// `inspect(φ)` for a future of the prefix; `None` if there is no such future.
    fn inspect(&self, future: &Symbol) -> Option<FutState>;
    /// The visible events produced so far, in order.
    fn events(&self) -> Vec<Label>;
    /// The outcome transition R-HALT. The state must be terminal; otherwise the script
    /// does not fit the program and `Err` is returned.
    fn outcome(&mut self) -> Result<Outcome, String>;
}

/// The record of one run under the harness.
#[derive(Clone, PartialEq, Eq, Debug, Default)]
pub struct Run {
    /// The visible events, ending with the outcome.
    pub events: Vec<Label>,
    /// The commands issued and the notifications they reported, as text.
    pub log: Vec<String>,
}

impl Run {
    /// The visible events as text, e.g. `report!{b,c,d} ✓`.
    pub fn trace(&self) -> String {
        self.events.iter().map(ToString::to_string).collect::<Vec<_>>().join(" ")
    }
}

fn inspect(machine: &dyn Controlled, phi: &Symbol, expected: &FutState) -> Result<(), String> {
    match machine.inspect(phi) {
        Some(found) if &found == expected => Ok(()),
        Some(found) => {
            Err(format!("`{}` fails: the store has {found:?}", Step::Inspect(phi.clone(), expected.clone())))
        }
        None => Err(format!("inspect({phi}): no such future in the prefix")),
    }
}

fn finish(machine: &mut dyn Controlled, log: Vec<String>) -> Result<Run, String> {
    let outcome = machine.outcome()?;
    let mut events = machine.events();
    events.push(Label::Halt(outcome));
    Ok(Run { events, log })
}

fn logged(log: &mut Vec<String>, command: &Step, notes: &[Notification]) {
    let notes: Vec<String> = notes.iter().map(ToString::to_string).collect();
    log.push(format!("{command} → {}", notes.join(" ")));
}

/// Runs an explicit script, then takes the outcome.
pub fn run_script(machine: &mut dyn Controlled, script: &[Step]) -> Result<Run, String> {
    let mut log = Vec::new();
    let mut last: Option<Vec<Notification>> = None;
    for step in script {
        match step {
            Step::Release(x) => {
                let notes = machine.release(x).map_err(|why| format!("script error at `{step}`: {why}"))?;
                logged(&mut log, step, &notes);
                last = Some(notes);
            }
            Step::Commit(x, n) => {
                let notes =
                    machine.commit(x, *n).map_err(|why| format!("script error at `{step}`: {why}"))?;
                logged(&mut log, step, &notes);
                last = Some(notes);
            }
            Step::Expect(note) => match &last {
                Some(notes) if notes.contains(note) => {}
                Some(notes) => {
                    let got: Vec<String> = notes.iter().map(ToString::to_string).collect();
                    return Err(format!(
                        "the preceding command did not report `{note}`; it reported: {}",
                        got.join(" ")
                    ));
                }
                None => return Err(format!("`{note}` has no preceding command")),
            },
            Step::Inspect(phi, expected) => {
                inspect(machine, phi, expected)?;
                log.push(step.to_string());
            }
        }
    }
    finish(machine, log)
}

/// Runs the default script (§5.1): over the labels in textual order, until no task can
/// move, a task that stands at a query is committed and a task in status `run` is
/// released. `before_outcome` is checked after the last command and before the outcome.
///
/// The labels are visited in rounds; each task receives at most one command per round.
pub fn run_default(machine: &mut dyn Controlled, before_outcome: &[Step]) -> Result<Run, String> {
    let mut log = Vec::new();
    let labels = machine.labels();
    loop {
        let mut moved = false;
        for x in &labels {
            let (command, notes) = match machine.position(x)? {
                Position::AtQuery(n) => (Step::Commit(x.clone(), n), machine.commit(x, n)?),
                Position::Run => (Step::Release(x.clone()), machine.release(x)?),
                Position::Suspended | Position::Gone => continue,
            };
            logged(&mut log, &command, &notes);
            moved = true;
        }
        if !moved {
            break;
        }
    }
    for step in before_outcome {
        match step {
            Step::Inspect(phi, expected) => {
                inspect(machine, phi, expected)?;
                log.push(step.to_string());
            }
            other => return Err(format!("only inspections can follow the default script, not `{other}`")),
        }
    }
    finish(machine, log)
}

fn label_and_number(args: &str) -> Result<(String, usize), String> {
    let (x, n) = args.split_once(',').ok_or_else(|| format!("expected `(X, n)`, found `({args})`"))?;
    let n = n.trim().parse().map_err(|_| format!("`{}` is not a query number", n.trim()))?;
    Ok((x.trim().to_string(), n))
}

/// Parses a controlled script such as
/// `release(L) reach(L,1) commit(L,1) inspect(φ) = None release(L)`.
pub fn parse_controlled(prog: &Program, src: &str) -> Result<Vec<Step>, String> {
    let mut steps = Vec::new();
    let mut rest = src.trim_start();
    while !rest.is_empty() {
        if rest.starts_with("inspect(") {
            let (phi, state, after) = inspection(prog, rest)?;
            steps.push(Step::Inspect(phi, state));
            rest = after.trim_start();
            continue;
        }
        let open =
            rest.find('(').ok_or_else(|| format!("expected a command or a notification at `{rest}`"))?;
        let keyword = rest[..open].trim();
        let (args, after) = balanced(rest, open)?;
        let one = || args.trim().to_string();
        steps.push(match keyword {
            "release" => Step::Release(one()),
            "commit" => {
                let (x, n) = label_and_number(args)?;
                Step::Commit(x, n)
            }
            "reach" => {
                let (x, n) = label_and_number(args)?;
                Step::Expect(Notification::Reach(x, n))
            }
            "committed" => {
                let (x, n) = label_and_number(args)?;
                Step::Expect(Notification::Committed(x, n))
            }
            "suspended" => Step::Expect(Notification::Suspended(one())),
            "ended" => Step::Expect(Notification::Ended(one())),
            "failed" => Step::Expect(Notification::Failed(one())),
            "woken" => Step::Expect(Notification::Woken(one())),
            other => return Err(format!("`{other}` is not a command or a notification")),
        });
        rest = after.trim_start();
    }
    Ok(steps)
}
