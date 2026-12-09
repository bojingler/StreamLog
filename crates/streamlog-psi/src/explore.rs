//! Exhaustive exploration: a script of the uncontrolled harness (specification §5.2), or a
//! required trace (§5.3), is checked on **every** interleaving of the program.
//!
//! Task identities and allocated names are creation paths, not counters, so two
//! interleavings of independent steps reach the same state and the exploration closes
//! diamonds by memoization on (state, script position).

use crate::machine::{Enabled, Machine, State};
use crate::validate::validate;
use std::collections::HashSet;
use streamlog_core::{FutState, Label, Name, Outcome, Symbol, TaskId};
use streamlog_harness::Item;

/// What an exploration covered.
#[derive(Clone, Copy, PartialEq, Eq, Debug, Default)]
pub struct Coverage {
    /// Distinct (state, script position) pairs visited.
    pub states: usize,
    /// Transitions taken.
    pub transitions: usize,
    /// Distinct ends of runs: terminal states, and states at which the harness stopped.
    pub ends: usize,
}

/// `inspect(φ)` for a future bound by the `ν` prefix of the initial process.
pub fn inspect(s: &State, phi: &Symbol) -> Option<FutState> {
    let root = TaskId::root();
    s.futures.iter().find_map(|(name, state)| match name {
        Name::Alloc(base, task, _) if base == phi && task == &root => Some(state.clone()),
        _ => None,
    })
}

/// How a run that is compared with the reference ended.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Ending {
    /// R-HALT with this outcome.
    Halted(Outcome),
    /// A quiescent state at which the environment stayed silent: a waiting execution.
    Waiting,
    /// The run was observed up to its last label and no further.
    Open,
}

/// Whether **some** execution of the program has exactly the visible labels `trace`,
/// inputs included, and then ends as `ending` says. This is the question a run of another
/// machine puts to the reference: is what was observed a behaviour of the model?
///
/// An input of the trace may be taken wherever a task is receiving on its channel, which
/// is what R-IN allows. `Ok(None)` means that more than `limit` (state, position) pairs
/// would have to be visited, or kept waiting to be visited, or that the memory in use passed
/// seven eighths of the limit of the process (`streamlog_memory`): no conclusion. (A
/// program that spawns without end has more ready tasks at every step, and so larger
/// states, which fill the memory long before their number reaches the limit.)
pub fn admits(
    machine: &Machine<'_>,
    start: State,
    trace: &[Label],
    ending: Ending,
    limit: usize,
) -> Result<Option<bool>, String> {
    let mut seen: HashSet<(State, usize)> = HashSet::new();
    let mut todo = vec![(start, 0usize)];
    while let Some((state, pos)) = todo.pop() {
        if seen.contains(&(state.clone(), pos)) {
            continue;
        }
        if seen.len() + todo.len() >= limit || streamlog_memory::exceeded() {
            return Ok(None);
        }
        let all = machine.enabled_all(&state);
        if let Some((id, Enabled::Stuck(why))) = all.iter().find(|(_, e)| matches!(e, Enabled::Stuck(_))) {
            return Err(format!("task {id} is stuck (progress fails): {why}"));
        }
        let ready: Vec<&TaskId> =
            all.iter().filter(|(_, e)| matches!(e, Enabled::Step(_))).map(|(id, _)| id).collect();
        let receiving = all.iter().any(|(_, e)| matches!(e, Enabled::Input(_)));
        if pos == trace.len() {
            let ends_here = match ending {
                Ending::Open => true,
                Ending::Halted(outcome) => ready.is_empty() && machine.halt(&state) == Some(outcome),
                Ending::Waiting => ready.is_empty() && receiving,
            };
            if ends_here {
                return Ok(Some(true));
            }
        }
        for id in ready {
            let mut next = state.clone();
            let fired = machine.step(&mut next, id, None)?;
            if !fired.label.is_visible() {
                todo.push((next, pos));
            } else if trace.get(pos) == Some(&fired.label) {
                todo.push((next, pos + 1));
            }
        }
        if let Some(Label::In(c, v)) = trace.get(pos) {
            for (id, e) in &all {
                if matches!(e, Enabled::Input(rc) if rc == c) {
                    let mut next = state.clone();
                    machine.step(&mut next, id, Some(v))?;
                    todo.push((next, pos + 1));
                }
            }
        }
        seen.insert((state, pos));
    }
    Ok(Some(false))
}

fn inspections(s: &State, script: &[Item], mut pos: usize) -> Result<usize, String> {
    while let Some(Item::Inspect(phi, expected)) = script.get(pos) {
        match inspect(s, phi) {
            Some(found) if &found == expected => pos += 1,
            Some(found) => return Err(format!("`{}` fails: the store has {found:?}", script[pos])),
            None => {
                return Err(format!(
                    "`{}`: no such future in the ν prefix of the initial process",
                    script[pos]
                ));
            }
        }
    }
    Ok(pos)
}

fn expectation(script: &[Item], pos: usize) -> String {
    script.get(pos).map_or_else(|| "the end of the script".to_string(), |item| format!("`{item}`"))
}

/// Checks that every run of the program from `start` produces exactly `script`. Every
/// state visited is validated (§4.1) when `validating` is set. `limit` bounds the number
/// of (state, position) pairs; exceeding it is an error, not a pass.
pub fn check_script(
    machine: &Machine<'_>,
    start: State,
    script: &[Item],
    limit: usize,
    validating: bool,
) -> Result<Coverage, String> {
    let mut coverage = Coverage::default();
    let mut seen: HashSet<(State, usize)> = HashSet::new();
    let mut todo = vec![(start, 0usize)];
    while let Some((state, pos)) = todo.pop() {
        if seen.contains(&(state.clone(), pos)) {
            continue;
        }
        if seen.len() >= limit {
            return Err(format!("the exploration exceeds {limit} states"));
        }
        if validating {
            validate(machine, &state).map_err(|why| format!("ill-typed state: {why}"))?;
        }
        coverage.states += 1;

        if matches!(script.get(pos), Some(Item::Stop)) {
            coverage.ends += 1;
            seen.insert((state, pos));
            continue;
        }
        let all = machine.enabled_all(&state);
        if let Some((id, Enabled::Stuck(why))) = all.iter().find(|(_, e)| matches!(e, Enabled::Stuck(_))) {
            return Err(format!("task {id} is stuck (progress fails): {why}"));
        }
        let ready: Vec<&TaskId> =
            all.iter().filter(|(_, e)| matches!(e, Enabled::Step(_))).map(|(id, _)| id).collect();
        let receiving: Vec<(&TaskId, &Symbol)> = all
            .iter()
            .filter_map(|(id, e)| match e {
                Enabled::Input(c) => Some((id, c)),
                _ => None,
            })
            .collect();

        if !ready.is_empty() {
            for id in ready {
                let mut next = state.clone();
                let fired = machine.step(&mut next, id, None)?;
                coverage.transitions += 1;
                let next_pos = if fired.label.is_visible() {
                    match script.get(pos) {
                        Some(Item::Event(expected)) if expected == &fired.label => pos + 1,
                        _ => {
                            return Err(format!(
                                "a run produces `{}` where the script has {}",
                                fired.label,
                                expectation(script, pos)
                            ));
                        }
                    }
                } else {
                    pos
                };
                todo.push((next, next_pos));
            }
        } else if !receiving.is_empty() {
            // Quiescent: the harness is notified, inspects, and may supply one input.
            if script.get(pos) != Some(&Item::Quiescent) {
                return Err(format!("a run is quiescent where the script has {}", expectation(script, pos)));
            }
            let at = inspections(&state, script, pos + 1)?;
            match script.get(at) {
                Some(Item::In(c, v)) => {
                    let takers: Vec<&TaskId> =
                        receiving.iter().filter(|(_, rc)| *rc == c).map(|(id, _)| *id).collect();
                    if takers.is_empty() {
                        return Err(format!(
                            "`{}`: no task is receiving on `{c}` at this quiescent state",
                            script[at]
                        ));
                    }
                    for id in takers {
                        let mut next = state.clone();
                        machine.step(&mut next, id, Some(v))?;
                        coverage.transitions += 1;
                        todo.push((next, at + 1));
                    }
                }
                Some(Item::Stop) | None => coverage.ends += 1,
                Some(other) => {
                    return Err(format!(
                        "the script has `{other}` at a quiescent state, where only an input can follow"
                    ));
                }
            }
        } else {
            // Terminal: exactly R-HALT applies.
            let outcome = machine.halt(&state).expect("a state without transitions is terminal");
            let label = Label::Halt(outcome);
            if script.get(pos) != Some(&Item::Event(label.clone())) {
                return Err(format!(
                    "a run ends with `{label}` where the script has {}",
                    expectation(script, pos)
                ));
            }
            let at = inspections(&state, script, pos + 1)?;
            if at != script.len() {
                return Err(format!("a run has ended, but the script continues with `{}`", script[at]));
            }
            coverage.ends += 1;
        }
        seen.insert((state, pos));
    }
    Ok(coverage)
}
