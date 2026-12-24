//! Exhaustive exploration: a script of the uncontrolled harness (specification §5.2), or a
//! required trace (§5.3), is checked on **every** interleaving of the program.
//!
//! Task identities and allocated names are creation paths, not counters, so two
//! interleavings of independent steps reach the same state and the exploration closes
//! diamonds by memoization on (state, script position).

use crate::canon::{Canonical, canonical};
use crate::fair::{Edge, TaskFacts, cycle_through, fair_component};
use crate::machine::{Enabled, Machine, Rule, State, Status};
use crate::traces::{Shown, traces};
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
        let ready = ready_steps(machine, &state, &all);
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
        for (id, rule) in ready {
            let mut next = state.clone();
            let fired = machine.step_with(&mut next, id, rule)?;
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

/// The program transitions of a state, a task with two where it has two (R-SEND beside
/// R-SEND-GONE at a channel abandoned but not plainly so, v0.13.2): every interleaving
/// takes both.
fn ready_steps<'a>(
    machine: &Machine,
    state: &State,
    all: &'a [(TaskId, Enabled)],
) -> Vec<(&'a TaskId, Rule)> {
    let mut ready = Vec::new();
    for (id, e) in all {
        match e {
            Enabled::Step(Rule::SendGone) => {
                ready.extend(machine.alternatives(state, id).into_iter().map(|r| (id, r)))
            }
            Enabled::Step(rule) => ready.push((id, *rule)),
            _ => {}
        }
    }
    ready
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
        let ready = ready_steps(machine, &state, &all);
        let receiving: Vec<(&TaskId, &Symbol)> = all
            .iter()
            .filter_map(|(id, e)| match e {
                Enabled::Input(c) => Some((id, c)),
                _ => None,
            })
            .collect();

        if !ready.is_empty() {
            for (id, rule) in ready {
                let mut next = state.clone();
                let fired = machine.step_with(&mut next, id, rule)?;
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

/// A run that never ends (§3.7): a shortest schedule into a strongly connected part of the
/// states that holds a fair run, and a cycle through that part which, repeated, is one. The
/// moves of the cycle name each task as it is in the state where the cycle passes; going
/// round once leads back to that state up to a renaming of identities and names.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Endless {
    pub into: Vec<Move>,
    pub cycle: Vec<Move>,
}

/// Every run of a program: what [`every_run`] found.
#[derive(Debug, Default)]
pub struct Runs {
    pub coverage: Coverage,
    /// The visible traces of the runs that end, each with its last label `✓` or `δ` if the
    /// run halts; at most the number asked for.
    pub traces: BTreeSet<Vec<Label>>,
    /// True if there are more traces than those kept. That is so whatever number was asked for if a
    /// run can show an event again and again and still end. Otherwise `traces` holds them all,
    /// unless the exploration is `incomplete`.
    pub more: bool,
    /// True if some run shows an `err`, whether its trace is among those kept or not.
    pub errors: bool,
    /// For each trace that ends in `δ`, a shortest schedule that produces it.
    pub deadlocks: Vec<(Vec<Label>, Vec<Move>)>,
    /// A fair run that never ends, if there is one. Its trace is not among `traces`.
    pub endless: Option<Endless>,
    /// What is wrong with the world at the end of some run ([`World::fault`]), if anything, with a
    /// shortest schedule of such a run.
    pub fault: Option<(String, Vec<Move>)>,
    /// Why the exploration stopped before it had seen every state, if it did. What it
    /// found is then real, but "no deadlock" and "no run that never ends" are not
    /// concluded, and runs that end may be missing from `traces`.
    pub incomplete: Option<String>,
}

/// How [`every_run`] explores.
#[derive(Clone, Copy, Debug)]
pub struct Exploration {
    /// The most states it visits, taken up to renaming.
    pub max_states: usize,
    /// The most transitions it takes.
    pub max_transitions: usize,
    /// The most traces it keeps.
    pub keep: usize,
    /// Validate every state when it is first reached (§4.1).
    pub validating: bool,
    /// Take states up to renaming (`crate::canon`), with the tasks numbered by age. Without
    /// it, states are compared as they are and tasks are numbered by identity, which closes
    /// fewer cycles but needs no renaming; the tests hold the two to the same answers where
    /// both are finite.
    pub up_to_renaming: bool,
    /// A backstop of time: an exploration still running then stops, incomplete. Where it
    /// stops depends on the clock, unlike the other bounds.
    pub deadline: Option<std::time::Instant>,
}

impl Default for Exploration {
    fn default() -> Exploration {
        Exploration {
            max_states: 1_000_000,
            max_transitions: usize::MAX,
            keep: 100,
            validating: true,
            up_to_renaming: true,
            deadline: None,
        }
    }
}

struct Node {
    /// Indices into the edges of the graph.
    edges: Vec<usize>,
    end: Option<RunEnd>,
    /// The edge by which the breadth-first search first reached the node.
    parent: Option<(usize, Move)>,
}

/// What an exploration has around the program: it hears what a run shows, and says what comes next
/// when the run waits. What it knows after a part of a run is its [`World::State`], which belongs to
/// the state of the exploration: two runs that meet in a state of the program go on alike only if
/// their worlds do.
pub trait World {
    type State: Clone + Eq + std::hash::Hash;
    fn start(&self) -> Self::State;
    /// The run has shown this event, or taken this input.
    fn shown(&self, state: &mut Self::State, label: &Label);
    /// The next input when the run waits, receiving on these channels: for one of them, or for
    /// another, which nobody takes and which is skipped. `None` when none comes any more.
    fn next(&self, state: &mut Self::State, receiving: &[Symbol]) -> Option<(Symbol, Term)>;
    /// Whether an event belongs to the trace of a run, and not to its talk with the world.
    fn in_trace(&self, _label: &Label) -> bool {
        true
    }
    /// What is wrong with the world at the end of a run, if anything.
    fn fault(&self, _state: &Self::State) -> Option<String> {
        None
    }
}

/// The inputs of a script, in their order, each when the run waits, as the line protocol gives them.
pub struct Script<'a>(pub &'a [(Symbol, Term)]);

impl World for Script<'_> {
    /// How many were given.
    type State = usize;

    fn start(&self) -> usize {
        0
    }

    fn shown(&self, _: &mut usize, _: &Label) {}

    fn next(&self, given: &mut usize, _: &[Symbol]) -> Option<(Symbol, Term)> {
        let next = self.0.get(*given).cloned();
        *given += usize::from(next.is_some());
        next
    }
}

/// The key of a state in the exploration: the state up to renaming, or as it is, with what is
/// around it (for a script, the position in it).
#[derive(PartialEq, Eq, Hash)]
enum Key<W> {
    UpToRenaming(Canonical, W),
    AsItIs(State, W),
}

/// What fairness needs to know of the tasks of a state, by number.
fn task_facts(state: &State, tasks: &[TaskId], all: &[(TaskId, Enabled)]) -> Vec<TaskFacts> {
    tasks
        .iter()
        .map(|id| {
            let enabled = all.iter().find(|(t, _)| t == id).map(|(_, e)| e);
            let status = &state.tasks[id].status;
            TaskFacts {
                running: matches!(status, Status::Run | Status::Srch(..)),
                stepping: matches!(enabled, Some(Enabled::Step(rule)) if *rule != Rule::Wake),
                suspended: matches!(status, Status::WaitF(_) | Status::WaitC(_) | Status::Blk(_)),
                wake: matches!(enabled, Some(Enabled::Step(Rule::Wake))),
            }
        })
        .collect()
}

/// Every interleaving of the program from `start`, with `inputs` offered in order whenever
/// the run is waiting, as the line protocol offers them: the traces of all runs, a schedule
/// for each deadlock, and a fair run that never ends if there is one (§3.7). States are
/// taken up to renaming and validated (§4.1) when the options say so. An exploration that
/// reaches its bounds, or fills the memory, stops and says so in `incomplete`.
pub fn every_run(
    machine: &Machine<'_>,
    start: State,
    inputs: &[(Symbol, Term)],
    options: &Exploration,
) -> Result<Runs, String> {
    every_run_with(machine, start, inputs, options, &mut || false)
}

/// As [`every_run`], asking `stop` every 256 states whether to stop: an exploration it
/// stops is incomplete, as one cut off by its bounds is (the server's cancellation).
pub fn every_run_with(
    machine: &Machine<'_>,
    start: State,
    inputs: &[(Symbol, Term)],
    options: &Exploration,
    stop: &mut dyn FnMut() -> bool,
) -> Result<Runs, String> {
    every_run_in(machine, start, &Script(inputs), options, stop)
}

/// As [`every_run_with`], in a world that may answer what the program shows.
pub fn every_run_in<W: World>(
    machine: &Machine<'_>,
    start: State,
    world: &W,
    options: &Exploration,
    stop: &mut dyn FnMut() -> bool,
) -> Result<Runs, String> {
    use std::collections::HashMap;
    use std::collections::VecDeque;
    let mut runs = Runs::default();
    let key = |state: &State, tasks: &[TaskId], around: &W::State| {
        if options.up_to_renaming {
            Key::UpToRenaming(canonical(state, tasks), around.clone())
        } else {
            Key::AsItIs(state.clone(), around.clone())
        }
    };
    // The tasks of a state in the order of their numbers: by age, or by identity.
    let first: Vec<TaskId> = start.tasks.keys().cloned().collect();
    let mut index: HashMap<Key<W::State>, usize> = HashMap::new();
    let mut nodes: Vec<Node> = Vec::new();
    let mut facts: Vec<Option<Vec<TaskFacts>>> = Vec::new();
    let mut graph: Vec<Edge> = Vec::new();
    let mut moves: Vec<Move> = Vec::new();
    let mut queue: VecDeque<(State, Vec<TaskId>, W::State, usize)> = VecDeque::new();
    let mut fault: Option<(String, usize)> = None;
    let around = world.start();
    index.insert(key(&start, &first, &around), 0);
    nodes.push(Node { edges: Vec::new(), end: None, parent: None });
    facts.push(None);
    queue.push_back((start, first, around, 0));
    // Breadth first, so that the first path to a state is a shortest schedule.
    'explore: while let Some((state, tasks, around, at)) = queue.pop_front() {
        if streamlog_memory::exceeded() {
            runs.incomplete = Some("the exploration filled the memory the process may use".into());
            break;
        }
        if options.deadline.is_some_and(|d| std::time::Instant::now() >= d) {
            runs.incomplete =
                Some("the exploration took its time (not reproducible: it depends on the clock)".into());
            break;
        }
        if at % 256 == 255 && stop() {
            runs.incomplete = Some("the exploration was stopped".into());
            break;
        }
        if options.validating {
            validate(machine, &state).map_err(|why| format!("ill-typed state: {why}"))?;
        }
        let all = machine.enabled_all(&state);
        if let Some((id, Enabled::Stuck(why))) = all.iter().find(|(_, e)| matches!(e, Enabled::Stuck(_))) {
            return Err(format!("task {id} is stuck (progress fails): {why}"));
        }
        facts[at] = Some(task_facts(&state, &tasks, &all));
        let mut next_states: Vec<(State, W::State, Move)> = Vec::new();
        let ready = ready_steps(machine, &state, &all);
        let receiving: Vec<(&TaskId, &Symbol)> = all
            .iter()
            .filter_map(|(id, e)| match e {
                Enabled::Input(c) => Some((id, c)),
                _ => None,
            })
            .collect();
        if !ready.is_empty() {
            for (id, rule) in ready {
                let mut next = state.clone();
                let fired = machine.step_with(&mut next, id, rule)?;
                let mut around = around.clone();
                world.shown(&mut around, &fired.label);
                next_states.push((
                    next,
                    around,
                    Move::Step { actor: fired.actor, rule: fired.rule, label: fired.label },
                ));
            }
        } else if !receiving.is_empty() {
            // Waiting: the next input, if there is one.
            let mut after = around.clone();
            let channels: Vec<Symbol> = receiving.iter().map(|(_, c)| (*c).clone()).collect();
            match world.next(&mut after, &channels) {
                None => nodes[at].end = Some(RunEnd::Waiting),
                Some((c, v)) => {
                    let takers: Vec<&TaskId> =
                        receiving.iter().filter(|(_, rc)| **rc == c).map(|(id, _)| *id).collect();
                    if takers.is_empty() {
                        next_states.push((state.clone(), after.clone(), Move::Skipped(c.clone(), v.clone())));
                    }
                    for id in takers {
                        let mut next = state.clone();
                        let fired = machine.step(&mut next, id, Some(&v))?;
                        let mut after = after.clone();
                        world.shown(&mut after, &fired.label);
                        next_states.push((
                            next,
                            after,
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
        if nodes[at].end.is_some() && fault.is_none() {
            fault = world.fault(&around).map(|why| (why, at));
        }
        for (next, next_around, step) in next_states {
            if runs.coverage.transitions >= options.max_transitions {
                runs.incomplete =
                    Some(format!("the exploration took its {} transitions", options.max_transitions));
                break 'explore;
            }
            runs.coverage.transitions += 1;
            // The numbers of the target: the survivors in their order, then the new tasks.
            let next_tasks: Vec<TaskId> = if options.up_to_renaming {
                let mut kept: Vec<TaskId> =
                    tasks.iter().filter(|id| next.tasks.contains_key(*id)).cloned().collect();
                kept.extend(next.tasks.keys().filter(|id| !tasks.contains(id)).cloned());
                kept
            } else {
                next.tasks.keys().cloned().collect()
            };
            let number = |id: &TaskId| tasks.iter().position(|t| t == id);
            let (actor, wake) = match &step {
                Move::Step { actor, rule, .. } => (number(actor), *rule == Rule::Wake),
                Move::Skipped(..) => (None, false),
            };
            // An R-SEND where `enabled` names R-SEND-GONE: the channel was abandoned (v0.13.2).
            let unnoticed = matches!(&step, Move::Step { actor: a, rule: Rule::Send, .. }
                if all.iter().any(|(t, e)| t == a && matches!(e, Enabled::Step(Rule::SendGone))));
            let ended = tasks.iter().position(|id| !next.tasks.contains_key(id));
            let k = key(&next, &next_tasks, &next_around);
            let target = match index.get(&k) {
                Some(&target) => target,
                None => {
                    if nodes.len() >= options.max_states {
                        runs.incomplete =
                            Some(format!("the exploration reached its {} states", options.max_states));
                        break 'explore;
                    }
                    let target = nodes.len();
                    nodes.push(Node { edges: Vec::new(), end: None, parent: Some((at, step.clone())) });
                    facts.push(None);
                    queue.push_back((next, next_tasks, next_around, target));
                    index.insert(k, target);
                    target
                }
            };
            nodes[at].edges.push(graph.len());
            graph.push(Edge { from: at, to: target, actor, wake, ended, unnoticed });
            moves.push(step);
        }
    }
    drop(index);
    runs.coverage.states = nodes.len();
    runs.coverage.ends = nodes.iter().filter(|n| n.end.is_some()).count();

    // The schedule by which the search first reached a node.
    let schedule = |mut at: usize| {
        let mut path = Vec::new();
        while let Some((from, step)) = &nodes[at].parent {
            path.push(step.clone());
            at = *from;
        }
        path.reverse();
        path
    };
    for (at, node) in nodes.iter().enumerate() {
        if node.end == Some(RunEnd::Halted(Outcome::Deadlocked)) {
            let path = schedule(at);
            let mut trace: Vec<Label> = path
                .iter()
                .filter_map(|m| match m {
                    Move::Step { label, .. } if label.is_visible() && world.in_trace(label) => {
                        Some(label.clone())
                    }
                    _ => None,
                })
                .collect();
            trace.push(Label::Halt(Outcome::Deadlocked));
            if !runs.deadlocks.iter().any(|(t, _)| t == &trace) {
                runs.deadlocks.push((trace, path));
            }
        }
    }

    runs.fault = fault.map(|(why, at)| (why, schedule(at)));

    // A fair run that never ends: a component that holds one, entered by its state that
    // the search reached first, and a cycle through it checked by the single-cycle rule.
    if let Some(part) = fair_component(&facts, &graph) {
        let entry = *part.first().expect("a component has a state");
        let cycle = cycle_through(&facts, &graph, &part, entry)?;
        runs.endless =
            Some(Endless { into: schedule(entry), cycle: cycle.iter().map(|&e| moves[e].clone()).collect() });
    }

    let ends: Vec<Option<Vec<Label>>> = nodes
        .iter()
        .map(|n| {
            n.end.as_ref().map(|end| match end {
                RunEnd::Halted(outcome) => vec![Label::Halt(*outcome)],
                RunEnd::Waiting => Vec::new(),
            })
        })
        .collect();
    let steps: Vec<Shown<'_>> = graph
        .iter()
        .zip(&moves)
        .map(|(e, step)| {
            let label = match step {
                Move::Step { label, .. } if label.is_visible() && world.in_trace(label) => Some(label),
                _ => None,
            };
            Shown { from: e.from, to: e.to, label }
        })
        .collect();
    runs.errors = moves.iter().any(|m| matches!(m, Move::Step { label: Label::Err(_), .. }));
    (runs.traces, runs.more) = traces(&ends, &steps, options.keep);
    Ok(runs)
}
