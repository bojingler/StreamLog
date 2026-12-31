//! The two machines, run on a program of the corpus.

use crate::format::{Record, Traces, events, labels, show};
use std::collections::BTreeSet;
use std::path::Path;
use std::sync::Arc;
use std::time::{Duration, Instant};
use streamlog_check::{Checker, Delta, Gamma, elaborate};
use streamlog_core::{Label, Outcome, Program, Symbol, TaskId, Term};
use streamlog_pim::code::Code;
use streamlog_pim::{Config, Event};
use streamlog_psi::{
    Enabled, End, Ending, Environment, Exploration, Fired, Machine, Schedule, State, admits, every_run, run,
};
use streamlog_syntax::{parse_written_value, split_input};

/// The bounds of the reference machine on one program.
#[derive(Clone, Copy, Debug)]
pub struct Bounds {
    /// The states of an exploration of every run, and of a search for one trace.
    pub states: usize,
    /// The traces of an exploration.
    pub traces: usize,
    /// The transitions of one run.
    pub steps: usize,
}

/// The bounds of the recorder. A program with more states has a record of the second kind.
pub const RECORDING: Bounds = Bounds { states: 30_000, traces: 200, steps: 5_000_000 };

/// The bounds of the test: four times those of the recorder. A later version may take more
/// transitions for the same program, and nothing is promised about how many; one that needs four
/// times as many is worth a look before the bound is raised.
pub const TESTING: Bounds = Bounds { states: 120_000, traces: 800, steps: 20_000_000 };

/// How many runs are led along a trace before all runs are searched for it.
const LED: u64 = 100;

/// How long a run of the parallel runtime may take to show its next event.
pub const WATCHDOG: Duration = Duration::from_secs(60);

/// The transitions that a run on one worker may take: many times what any program here needs. It
/// comes first, so a program that no longer ends is found at once, before it fills the memory.
const BUDGET: u64 = 20_000_000;

/// A program read, checked and compiled as `streamlog run` does it.
pub struct Subject {
    pub prog: Program,
    pub code: Arc<Code>,
    pub inputs: Vec<(Symbol, Term)>,
}

/// Reads and checks a program: the messages that refuse it otherwise.
pub fn accepted(path: &Path) -> Result<Program, String> {
    let (mut prog, _) = streamlog_syntax::load_file(path)
        .map_err(|ds| ds.iter().map(|d| d.located("")).collect::<Vec<_>>().join("; "))?;
    elaborate(&mut prog).map_err(|es| es.iter().map(ToString::to_string).collect::<Vec<_>>().join("; "))?;
    Ok(prog)
}

/// A line of input `c?v`, read at the type of its channel.
pub fn input(prog: &Program, line: &str) -> Result<(Symbol, Term), String> {
    let (c, v) = split_input(line).ok_or_else(|| format!("the input `{line}` is not `c?v`"))?;
    let c = Symbol::new(c);
    let payload =
        prog.ext_payload(&c).ok_or_else(|| format!("the input `{line}`: no such environment channel"))?;
    let value = parse_written_value(prog, v).map_err(|d| format!("the input `{line}`: {d}"))?;
    Checker::new(prog)
        .check(&Gamma::new(), &Delta::new(), &value, payload)
        .map_err(|why| format!("the input `{line}` is not of the type of its channel: {why}"))?;
    Ok((c, value.strip()))
}

impl Subject {
    pub fn new(path: &Path, inputs: &[String]) -> Result<Subject, String> {
        let prog = accepted(path).map_err(|why| format!("the program is refused: {why}"))?;
        let inputs = inputs.iter().map(|line| input(&prog, line)).collect::<Result<_, _>>()?;
        let code = streamlog_pim::load(&prog).map_err(|why| format!("the runtime refuses it: {why}"))?;
        Ok(Subject { prog, code, inputs })
    }

    /// Every run on the reference machine: their traces, or why they are not all known.
    pub fn every(
        &self,
        bounds: &Bounds,
        validating: bool,
    ) -> Result<Result<BTreeSet<String>, String>, String> {
        // A run of more steps than states are allowed: they are too many, or it comes back to one.
        // One run finds that out at once, and an exploration keeps every state it meets.
        let bound = Bounds { steps: bounds.states, ..*bounds };
        if self.reference(&Schedule::RoundRobin, &bound, usize::MAX, false)?.1 == Ending::Open {
            return Ok(Err(format!("one of its runs has more than {} steps", bounds.states)));
        }
        let machine = Machine::new(&self.prog)?;
        let options = Exploration {
            max_states: bounds.states,
            keep: bounds.traces,
            validating,
            ..Exploration::default()
        };
        let runs = every_run(&machine, machine.initial(), &self.inputs, &options)?;
        Ok(if runs.incomplete.is_some() {
            Err(format!("it has more than {} states", bounds.states))
        } else if runs.endless.is_some() {
            Err("it has runs that never end".into())
        } else if runs.more {
            Err(format!("it has more than {} traces", bounds.traces))
        } else {
            Ok(runs.traces.iter().map(|t| show(t)).collect())
        })
    }

    /// One run on the reference machine, up to `most` events: what it showed and how it ended.
    pub fn reference(
        &self,
        schedule: &Schedule,
        bounds: &Bounds,
        most: usize,
        validating: bool,
    ) -> Result<(Vec<Label>, Ending), String> {
        const ENOUGH: &str = "enough events";
        // The search of a negated call or an aggregate may have no end, so it is cut into steps of
        // the run, which `bounds` counts. The labels and the outcome are the same.
        let machine = Machine::new(&self.prog)?.with_sub_steps(8);
        let mut state = machine.initial();
        let mut seen: Vec<Label> = Vec::new();
        let mut observe = |s: &State, fired: &Fired| -> Result<(), String> {
            if validating {
                streamlog_psi::validate(&machine, s)?;
            }
            if fired.label.is_visible() {
                seen.push(fired.label.clone());
            }
            if seen.len() >= most { Err(ENOUGH.into()) } else { Ok(()) }
        };
        let mut env = Lines(self.inputs.iter());
        let ended = run(&machine, &mut state, schedule, &mut env, bounds.steps, &mut observe);
        let ending = match ended {
            Ok((_, End::Halted(outcome))) => {
                seen.push(Label::Halt(outcome));
                Ending::Halted(outcome)
            }
            Ok((_, End::Waiting)) => Ending::Waiting,
            Ok((_, End::Budget | End::Deep | End::Memory)) => Ending::Open,
            Err(why) if why == ENOUGH => Ending::Open,
            Err(why) => return Err(why),
        };
        Ok((seen, ending))
    }

    /// Whether some run of the reference machine shows `trace` and then ends as `ending` says.
    ///
    /// One run is enough for a yes, and runs that are led along the trace find it soon, also in a
    /// program of millions of states. Only the search of all of them can say no.
    pub fn admits(&self, trace: &[Label], ending: Ending, bounds: &Bounds) -> Result<Option<bool>, String> {
        // The search takes the outcome from `ending`.
        let shown = match trace.last() {
            Some(Label::Halt(_)) => &trace[..trace.len() - 1],
            _ => trace,
        };
        let mut steps = bounds.steps;
        for seed in 0..LED {
            if self.led(shown, ending, seed, &mut steps)? {
                return Ok(Some(true));
            }
        }
        let machine = Machine::new(&self.prog)?;
        admits(&machine, machine.initial(), shown, ending, bounds.states)
    }

    /// Whether one run that is led along `trace` shows all of it and then ends as `ending` says.
    /// The next task is chosen at random among those whose step shows nothing, or the next event.
    /// `steps` is what the led runs of one trace may take together.
    fn led(&self, trace: &[Label], ending: Ending, seed: u64, steps: &mut usize) -> Result<bool, String> {
        let machine = Machine::new(&self.prog)?.with_sub_steps(8);
        let mut rng = streamlog_gen::Rng::new(seed);
        let mut state = machine.initial();
        let mut at = 0;
        while *steps > 0 {
            *steps -= 1;
            if at == trace.len() && ending == Ending::Open {
                return Ok(true);
            }
            let all = machine.enabled_all(&state);
            let mut ready: Vec<&TaskId> =
                all.iter().filter(|(_, e)| matches!(e, Enabled::Step(_))).map(|(id, _)| id).collect();
            if ready.is_empty() {
                let next = match trace.get(at) {
                    Some(Label::In(c, v)) => Some((c, v)),
                    Some(_) => return Ok(false),
                    None => None,
                };
                let receiving = |c: &Symbol| {
                    all.iter().find(|(_, e)| matches!(e, Enabled::Input(rc) if rc == c)).map(|(id, _)| id)
                };
                match next {
                    Some((c, v)) => match receiving(c) {
                        Some(id) => machine.step(&mut state, id, Some(v))?,
                        None => return Ok(false),
                    },
                    None => {
                        return Ok(match ending {
                            Ending::Halted(outcome) => machine.halt(&state) == Some(outcome),
                            Ending::Waiting => all.iter().any(|(_, e)| matches!(e, Enabled::Input(_))),
                            Ending::Open => true,
                        });
                    }
                };
                at += 1;
                continue;
            }
            loop {
                if ready.is_empty() {
                    return Ok(false);
                }
                let id = ready.swap_remove(rng.below(ready.len()));
                // The state is kept only while there is another step to take from it.
                let before = (!ready.is_empty()).then(|| state.clone());
                let fired = machine.step(&mut state, id, None)?;
                if !fired.label.is_visible() {
                    break;
                }
                if trace.get(at) == Some(&fired.label) {
                    at += 1;
                    break;
                }
                match before {
                    Some(before) => state = before,
                    None => return Ok(false),
                }
            }
        }
        Ok(false)
    }

    /// One run on the parallel runtime, up to `most` events: what it showed and how it ended.
    pub fn runtime(&self, config: Config, most: usize) -> Result<(Vec<Label>, Ending), String> {
        let machine = streamlog_pim::Machine::start(self.code.clone(), Config { trace: true, ..config });
        let mut inputs = self.inputs.iter();
        let mut left = most;
        let started = Instant::now();
        loop {
            match machine.next_event(WATCHDOG) {
                Some(Event::Label(_)) if left > 1 => left -= 1,
                Some(Event::Label(_)) => {
                    let _ = machine.interrupt();
                    let mut seen = machine.trace();
                    seen.truncate(most);
                    return Ok((seen, Ending::Open));
                }
                Some(Event::Quiescent) => {
                    // The next line that a waiting task can take, as the line protocol has it.
                    let receiving = machine.receiving();
                    match inputs.find(|(c, _)| receiving.contains(c)) {
                        Some((c, v)) => machine.offer(c, v)?,
                        None => return Ok((machine.trace(), Ending::Waiting)),
                    }
                }
                Some(Event::Halt(outcome)) => {
                    let mut seen = machine.trace();
                    if !matches!(seen.last(), Some(Label::Halt(_))) {
                        seen.push(Label::Halt(outcome));
                    }
                    return Ok((seen, Ending::Halted(outcome)));
                }
                Some(Event::Stopped(why)) => return Err(format!("the run was stopped: {why:?}")),
                Some(Event::Paused) => {
                    let _ = machine.interrupt();
                    return Err(format!("it has not ended after {BUDGET} transitions"));
                }
                None => {
                    return Err(format!(
                        "no event for {WATCHDOG:?}, {:?} after the start; so far `{}`",
                        started.elapsed(),
                        show(&machine.trace())
                    ));
                }
            }
        }
    }
}

/// The input lines of a record, each offered when the run waits; one that no waiting task can take
/// is passed over, as the line protocol does it.
struct Lines<'a>(std::slice::Iter<'a, (Symbol, Term)>);

impl Environment for Lines<'_> {
    fn input(&mut self, receiving: &[Symbol]) -> Option<(Symbol, Term)> {
        self.0.find(|(c, _)| receiving.contains(c)).cloned()
    }
}

/// How a run ended that showed this whole trace.
pub fn ending(trace: &[Label]) -> Ending {
    match trace.last() {
        Some(Label::Halt(outcome)) => Ending::Halted(*outcome),
        _ => Ending::Waiting,
    }
}

/// The exit status of a run that showed this whole trace (docs/reference/cli.md, *Exit statuses*).
pub fn status(trace: &[Label]) -> i32 {
    let errors = i32::from(trace.iter().any(|l| matches!(l, Label::Err(_))));
    match ending(trace) {
        Ending::Halted(Outcome::Completed) => errors,
        Ending::Halted(Outcome::Deadlocked) => 2 + errors,
        _ => 4,
    }
}

/// How many events of a run are looked at: all of them, unless the record knows runs only by
/// their beginning.
pub fn most_events(record: &Record) -> usize {
    match &record.traces {
        Traces::Every(_) | Traces::None { .. } => usize::MAX,
        Traces::Some { begins, .. } if begins.is_empty() => usize::MAX,
        Traces::Some { begins, .. } => begins.iter().map(|t| events(t).len()).max().unwrap_or(0).max(1),
    }
}

/// Holds the reference machine to a record.
///
/// If every run was recorded, the traces must be the same set: a new one is a new meaning, and one
/// that is gone was promised (docs/reference/compatibility.md, *What Beta promises*). Otherwise every recorded
/// trace must still be one of the program's.
pub fn judge_reference(record: &Record, subject: &Subject, bounds: &Bounds) -> Result<(), String> {
    match &record.traces {
        Traces::None { .. } => Ok(()),
        Traces::Every(recorded) => {
            let now = subject.every(bounds, false)?.map_err(|why| {
                format!("not every run ends any more within the bounds, as it did when recorded: {why}")
            })?;
            let list = |what: &str, traces: Vec<&String>| -> String {
                traces.into_iter().map(|t| format!("\n    {what}: {t}")).collect()
            };
            if &now == recorded {
                return Ok(());
            }
            Err(format!(
                "the traces of the reference machine are not those of the record{}{}",
                list("no longer shown", recorded.difference(&now).collect()),
                list("not in the record", now.difference(recorded).collect())
            ))
        }
        Traces::Some { whole, begins, .. } => {
            let recorded = whole.iter().map(|t| (t, false)).chain(begins.iter().map(|t| (t, true)));
            for (t, begins) in recorded {
                let trace = labels(&subject.prog, t)?;
                let how = if begins { Ending::Open } else { ending(&trace) };
                match subject.admits(&trace, how, bounds)? {
                    Some(true) => {}
                    Some(false) => {
                        return Err(format!(
                            "the reference machine does not admit a recorded trace any more: {t}"
                        ));
                    }
                    None => {
                        return Err(format!(
                            "no conclusion within {} states whether the reference machine still admits: {t}",
                            bounds.states
                        ));
                    }
                }
            }
            Ok(())
        }
    }
}

/// Holds what a run of the parallel runtime showed to a record: a trace of the record, or, if the
/// record does not have them all, one that the reference machine admits.
pub fn judge_run(
    record: &Record,
    subject: &Subject,
    (trace, ending): (Vec<Label>, Ending),
    bounds: &Bounds,
) -> Result<(), String> {
    let text = show(&trace);
    let in_record = match &record.traces {
        Traces::Every(recorded) => ending != Ending::Open && recorded.contains(&text),
        Traces::Some { whole, begins, .. } => match ending {
            Ending::Open => begins.contains(&text),
            _ => whole.contains(&text),
        },
        Traces::None { .. } => false,
    };
    if in_record {
        return Ok(());
    }
    if let Traces::Every(_) = &record.traces {
        return Err(format!("it shows a trace that is not in the record: {text}"));
    }
    match subject.admits(&trace, ending, bounds)? {
        Some(true) => Ok(()),
        Some(false) => Err(format!("it shows a trace that the reference machine does not admit: {text}")),
        None => Err(format!(
            "it shows a trace that is not in the record, and no conclusion within {} states whether the reference machine admits it: {text}",
            bounds.states
        )),
    }
}

/// The configurations of the parallel runtime a program runs under: one worker, whose schedule is
/// the same every time; four that change tasks after every transition; and turns of random length.
/// Only the first has a budget: with one, no search is split among the workers.
pub fn configurations() -> Vec<(&'static str, Config)> {
    let base = Config::default();
    vec![
        ("one worker", Config { workers: 1, budget: Some(BUDGET), ..base.clone() }),
        ("four workers, turns of one transition", Config { workers: 4, quantum: 1, ..base.clone() }),
        (
            "three workers, turns of random length",
            Config { workers: 3, quantum: 40, jitter: Some(7), ..base },
        ),
    ]
}
