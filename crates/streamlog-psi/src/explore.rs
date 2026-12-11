//! Exhaustive exploration: a script of the uncontrolled harness (specification §5.2), or a
//! required trace (§5.3), is checked on **every** interleaving of the program.
//!
//! Task identities and allocated names are creation paths, not counters, so two
//! interleavings of independent steps reach the same state and the exploration closes
//! diamonds by memoization on (state, script position).

use crate::machine::{Enabled, Machine, Rule, State};
use crate::validate::validate;
use std::collections::{BTreeSet, HashSet};
use streamlog_core::{FutState, Label, Name, Outcome, Symbol, TaskId, Term};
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

/// One transition of a schedule: the task that moved, by which rule, and the label it
/// produced; or an input line that no task could take where the run was waiting.
#[derive(Clone, PartialEq, Eq, Debug)]
pub enum Move {
    Step { actor: TaskId, rule: Rule, label: Label },
    Skipped(Symbol, Term),
}

impl std::fmt::Display for Move {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            Move::Step { actor, rule, label } if label.is_visible() => {
                write!(f, "task {actor} {rule} {label}")
            }
            Move::Step { actor, rule, .. } => write!(f, "task {actor} {rule}"),
            Move::Skipped(c, v) => write!(f, "input {c}?{v} skipped: no task receives on {c}"),
        }
    }
}

/// How a run of a program ends.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub enum RunEnd {
    /// R-HALT: `✓` or `δ`.
    Halted(Outcome),
    /// Waiting at the end of the input: terminated from outside, without an outcome.
    Waiting,
}

/// Every run of a program: what [`every_run`] found.
#[derive(Debug, Default)]
pub struct Runs {
    pub coverage: Coverage,
    /// The visible traces of the runs that end, each with its last label `✓` or `δ` if the
    /// run halts; at most the number asked for.
    pub traces: BTreeSet<Vec<Label>>,
    /// True if there are more traces than those kept.
    pub more: bool,
    /// For each trace that ends in `δ`, a shortest schedule that produces it.
    pub deadlocks: Vec<(Vec<Label>, Vec<Move>)>,
    /// A schedule into a cycle of states, if there is one: runs that never end. Their
    /// traces are not among `traces`.
    pub endless: Option<Vec<Move>>,
}

struct Node {
    edges: Vec<(usize, Move)>,
    end: Option<RunEnd>,
    /// The edge by which the breadth-first search first reached the node.
    parent: Option<(usize, Move)>,
}

/// Every interleaving of the program from `start`, with `inputs` offered in order whenever
/// the run is waiting, as the line protocol offers them: the traces of all runs, a
/// schedule for each deadlock, and whether some run never ends. States are validated
/// (§4.1) when `validating` is set. More than `limit` states is an error, not a result.
pub fn every_run(
    machine: &Machine<'_>,
    start: State,
    inputs: &[(Symbol, Term)],
    limit: usize,
    keep: usize,
    validating: bool,
) -> Result<Runs, String> {
    use std::collections::HashMap;
    use std::collections::VecDeque;
    let mut runs = Runs::default();
    let mut index: HashMap<(State, usize), usize> = HashMap::new();
    let mut nodes: Vec<Node> = Vec::new();
    let mut queue: VecDeque<(State, usize, usize)> = VecDeque::new();
    index.insert((start.clone(), 0), 0);
    nodes.push(Node { edges: Vec::new(), end: None, parent: None });
    queue.push_back((start, 0, 0));
    // Breadth first, so that the first path to a state is a shortest schedule.
    while let Some((state, pos, at)) = queue.pop_front() {
        if streamlog_memory::exceeded() {
            return Err("the exploration filled the memory the process may use".into());
        }
        if validating {
            validate(machine, &state).map_err(|why| format!("ill-typed state: {why}"))?;
        }
        let all = machine.enabled_all(&state);
        if let Some((id, Enabled::Stuck(why))) = all.iter().find(|(_, e)| matches!(e, Enabled::Stuck(_))) {
            return Err(format!("task {id} is stuck (progress fails): {why}"));
        }
        let mut next_states: Vec<(State, usize, Move)> = Vec::new();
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
                next_states.push((
                    next,
                    pos,
                    Move::Step { actor: fired.actor, rule: fired.rule, label: fired.label },
                ));
            }
        } else if !receiving.is_empty() {
            // Waiting: the next input line, if there is one, as the line protocol reads it.
            match inputs.get(pos) {
                None => nodes[at].end = Some(RunEnd::Waiting),
                Some((c, v)) => {
                    let takers: Vec<&TaskId> =
                        receiving.iter().filter(|(_, rc)| *rc == c).map(|(id, _)| *id).collect();
                    if takers.is_empty() {
                        next_states.push((state.clone(), pos + 1, Move::Skipped(c.clone(), v.clone())));
                    }
                    for id in takers {
                        let mut next = state.clone();
                        let fired = machine.step(&mut next, id, Some(v))?;
                        next_states.push((
                            next,
                            pos + 1,
                            Move::Step { actor: fired.actor, rule: fired.rule, label: fired.label },
                        ));
                    }
                }
            }
        } else {
            // Terminal: exactly R-HALT applies.
            let outcome = machine.halt(&state).ok_or("a state without transitions is not terminal")?;
            nodes[at].end = Some(RunEnd::Halted(outcome));
        }
        for (next, next_pos, step) in next_states {
            runs.coverage.transitions += 1;
            let key = (next, next_pos);
            let target = match index.get(&key) {
                Some(&target) => target,
                None => {
                    if nodes.len() >= limit {
                        return Err(format!("the exploration exceeds {limit} states"));
                    }
                    let target = nodes.len();
                    nodes.push(Node { edges: Vec::new(), end: None, parent: Some((at, step.clone())) });
                    queue.push_back((key.0.clone(), key.1, target));
                    index.insert(key, target);
                    target
                }
            };
            nodes[at].edges.push((target, step));
        }
    }
    drop(index);
    runs.coverage.states = nodes.len();
    runs.coverage.ends = nodes.iter().filter(|n| n.end.is_some()).count();

    // The schedule by which the search first reached a node.
    let schedule = |mut at: usize| {
        let mut moves = Vec::new();
        while let Some((from, step)) = &nodes[at].parent {
            moves.push(step.clone());
            at = *from;
        }
        moves.reverse();
        moves
    };
    for (at, node) in nodes.iter().enumerate() {
        if node.end == Some(RunEnd::Halted(Outcome::Deadlocked)) {
            let moves = schedule(at);
            let mut trace: Vec<Label> = moves
                .iter()
                .filter_map(|m| match m {
                    Move::Step { label, .. } if label.is_visible() => Some(label.clone()),
                    _ => None,
                })
                .collect();
            trace.push(Label::Halt(Outcome::Deadlocked));
            if !runs.deadlocks.iter().any(|(t, _)| t == &trace) {
                runs.deadlocks.push((trace, moves));
            }
        }
    }

    // The traces from each node to the end of its runs, depth first, children before their
    // parents; an edge back to a node still open closes a cycle.
    let mut suffixes: Vec<Option<BTreeSet<Vec<Label>>>> = vec![None; nodes.len()];
    let mut open = vec![false; nodes.len()];
    let mut stack: Vec<(usize, usize)> = vec![(0, 0)];
    open[0] = true;
    while let Some(&(at, edge)) = stack.last() {
        if let Some(&(target, _)) = nodes[at].edges.get(edge) {
            if let Some(top) = stack.last_mut() {
                top.1 += 1;
            }
            if open[target] {
                if runs.endless.is_none() {
                    runs.endless = Some(schedule(target));
                }
            } else if suffixes[target].is_none() {
                open[target] = true;
                stack.push((target, 0));
            }
            continue;
        }
        stack.pop();
        open[at] = false;
        let mut set = BTreeSet::new();
        match nodes[at].end {
            Some(RunEnd::Halted(outcome)) => {
                set.insert(vec![Label::Halt(outcome)]);
            }
            Some(RunEnd::Waiting) => {
                set.insert(Vec::new());
            }
            None => {}
        }
        for (target, step) in &nodes[at].edges {
            let Some(after) = &suffixes[*target] else { continue };
            for suffix in after {
                if set.len() >= keep {
                    runs.more = true;
                    break;
                }
                let mut trace = Vec::with_capacity(suffix.len() + 1);
                match step {
                    Move::Step { label, .. } if label.is_visible() => trace.push(label.clone()),
                    _ => {}
                }
                trace.extend(suffix.iter().cloned());
                set.insert(trace);
            }
        }
        suffixes[at] = Some(set);
    }
    runs.traces = suffixes[0].take().unwrap_or_default();
    Ok(runs)
}
