//! Running a program on the reference machine under a scheduler.

use crate::machine::{Enabled, Fired, Machine, State};
use streamlog_core::{Label, Outcome, Symbol, TaskId, Term};

/// How the next actor is chosen among the tasks that have a transition of their own.
#[derive(Clone, Debug)]
pub enum Schedule {
    /// Rounds over the task set in identity order: every task with an enabled step takes
    /// exactly one step per round. Every execution it produces is fair (§3.7).
    RoundRobin,
    /// Uniformly random choice from a seeded generator. Fair with probability one.
    Random(u64),
}

/// How a run ended.
#[derive(Clone, PartialEq, Eq, Debug)]
pub enum End {
    /// R-HALT was taken: `✓` or `δ`.
    Halted(Outcome),
    /// The state is quiescent and the environment supplied no input: a waiting execution.
    Waiting,
    /// The step budget was used up; the run is a prefix of a longer execution.
    Budget,
    /// The process of a task, or a goal of its search, nests more than
    /// [`MAX_TASK_NESTING`] levels: a resource stop. The run is a prefix of an execution.
    Deep,
    /// The memory in use passed seven eighths of the limit of the process
    /// (`streamlog_memory`): a resource stop. The run is a prefix of an execution.
    Memory,
}

/// How deeply the process of a task, or a goal of its search, may nest during a run. The
/// reference machine recurses over both, and they grow with every call that is not the
/// last of its body. The command line runs the machine on a stack that holds this many
/// levels (`streamlog_core::deep`); reaching the bound takes hours of steps, each of which
/// costs time in proportion to the depth.
pub const MAX_TASK_NESTING: usize = 50_000;

/// How deeply the process of the task, or a goal of its search, nests.
fn nesting(task: &crate::machine::Task) -> usize {
    let goals = match &task.status {
        crate::machine::Status::Srch(stack, _) => stack.iter().map(|b| b.goal.depth()).max().unwrap_or(0),
        _ => 0,
    };
    task.proc.depth().max(goals)
}

/// The environment of a run: asked for an input only when the state is quiescent.
pub trait Environment {
    /// The channels on which some task is receiving. Return a channel and a value to
    /// deliver `c?v`, or `None` to stay silent.
    fn input(&mut self, receiving: &[Symbol]) -> Option<(Symbol, Term)>;
}

/// An environment that never delivers an input.
pub struct Silent;

impl Environment for Silent {
    fn input(&mut self, _receiving: &[Symbol]) -> Option<(Symbol, Term)> {
        None
    }
}

fn xorshift(state: &mut u64) -> u64 {
    let mut x = *state;
    x ^= x << 13;
    x ^= x >> 7;
    x ^= x << 17;
    *state = x;
    x
}

/// Runs `state` to a maximal execution or until `budget` steps were taken. `observe` sees
/// every transition with the state it led to; returning an error stops the run.
pub fn run(
    machine: &Machine<'_>,
    state: &mut State,
    schedule: &Schedule,
    env: &mut dyn Environment,
    budget: usize,
    observe: &mut dyn FnMut(&State, &Fired) -> Result<(), String>,
) -> Result<(Vec<Label>, End), String> {
    let mut trace = Vec::new();
    let mut steps = 0usize;
    let mut rng = match schedule {
        Schedule::Random(seed) => seed.wrapping_mul(0x9E3779B97F4A7C15) | 1,
        Schedule::RoundRobin => 1,
    };
    let mut round: Vec<TaskId> = Vec::new();
    loop {
        if let Some(outcome) = machine.halt(state) {
            trace.push(Label::Halt(outcome));
            return Ok((trace, End::Halted(outcome)));
        }
        let all = machine.enabled_all(state);
        if let Some((id, Enabled::Stuck(why))) = all.iter().find(|(_, e)| matches!(e, Enabled::Stuck(_))) {
            return Err(format!("task {id} is stuck: {why}"));
        }
        let ready: Vec<TaskId> =
            all.iter().filter(|(_, e)| matches!(e, Enabled::Step(_))).map(|(id, _)| id.clone()).collect();
        if steps >= budget {
            return Ok((trace, End::Budget));
        }
        let (actor, input) = if ready.is_empty() {
            // Quiescent: only the environment can move the program on.
            let receiving: Vec<(TaskId, Symbol)> = all
                .iter()
                .filter_map(|(id, e)| match e {
                    Enabled::Input(c) => Some((id.clone(), c.clone())),
                    _ => None,
                })
                .collect();
            let channels: Vec<Symbol> = receiving.iter().map(|(_, c)| c.clone()).collect();
            match env.input(&channels) {
                None => return Ok((trace, End::Waiting)),
                Some((c, v)) => match receiving.iter().find(|(_, rc)| rc == &c) {
                    Some((id, _)) => (id.clone(), Some(v)),
                    None => return Err(format!("no task is receiving on `{c}`")),
                },
            }
        } else {
            let actor = match schedule {
                Schedule::Random(_) => ready[(xorshift(&mut rng) % ready.len() as u64) as usize].clone(),
                Schedule::RoundRobin => {
                    round.retain(|id| ready.contains(id));
                    if round.is_empty() {
                        round = ready.clone();
                        round.reverse();
                    }
                    round.pop().expect("nonempty round")
                }
            };
            (actor, None)
        };
        let fired = machine.step(state, &actor, input.as_ref())?;
        steps += 1;
        if state.tasks.get(&actor).is_some_and(|task| nesting(task) > MAX_TASK_NESTING) {
            return Ok((trace, End::Deep));
        }
        if streamlog_memory::exceeded() {
            return Ok((trace, End::Memory));
        }
        if fired.label.is_visible() {
            trace.push(fired.label.clone());
        }
        observe(state, &fired)?;
    }
}

/// The visible trace as text, e.g. `out!pair(42,done) ✓`.
pub fn show_trace(trace: &[Label]) -> String {
    trace.iter().map(ToString::to_string).collect::<Vec<_>>().join(" ")
}
