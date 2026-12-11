//! The tool `run` and its continuation by `next`: a run on the parallel runtime or on the
//! reference machine, bounded by a budget of transitions and a backstop of time, which
//! ends each call in one of five states (docs/syntax.md, *The workspace server*).

use crate::runs::{Captured, Lines, Output};
use std::collections::VecDeque;
use std::sync::Arc;
use std::time::{Duration, Instant};
use streamlog_core::{Label, Outcome, Program};
use streamlog_pim::{Config, Event, Machine, Stop};
use streamlog_psi::{End, Schedule, deadlock_report, validate};

/// How a call left a run.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum RunState {
    /// R-HALT: `✓` or `δ`, with the exit status of `streamlog run` (0 to 3) and, for `δ`,
    /// the deadlock report.
    Halted { outcome: Outcome, status: u8, report: Option<String> },
    /// The inputs given were used up while the run waited: as at the end of standard input.
    StoppedFromOutside,
    /// The limit on live tasks or on memory, or a task nested too deeply (status 5).
    ResourceStop(String),
    /// The budget is spent, or the backstop of time took (then not reproducible), or the
    /// call was cancelled: `next` goes on. No exit status.
    Paused { reproducible: bool },
}

impl RunState {
    pub fn name(&self) -> &'static str {
        match self {
            RunState::Halted { .. } => "halted",
            RunState::StoppedFromOutside => "stopped from outside",
            RunState::ResourceStop(_) => "resource stop",
            RunState::Paused { .. } => "paused",
        }
    }

    pub fn status(&self) -> Option<u8> {
        match self {
            RunState::Halted { status, .. } => Some(*status),
            RunState::StoppedFromOutside => Some(4),
            RunState::ResourceStop(_) => Some(5),
            RunState::Paused { .. } => None,
        }
    }
}

/// Which machine runs.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Kind {
    Pim { workers: usize },
    Psi,
}

enum Engine {
    /// The machine is started by the first call, with that call's budget.
    Pim {
        code: Arc<streamlog_pim::code::Code>,
        workers: usize,
        machine: Option<Machine>,
    },
    Psi {
        state: Box<streamlog_psi::State>,
        errors: bool,
    },
    /// The run has ended; nothing more comes.
    Over,
}

/// A run that a handle keeps between calls.
pub struct OpenRun {
    pub program: String,
    prog: Arc<Program>,
    engine: Engine,
    inputs: VecDeque<String>,
    /// Events produced and not yet returned: a call returns at most [`EVENTS`] of them, and
    /// the events of a cancelled call wait here for the next.
    pending: VecDeque<String>,
    /// The state the last call left the run in, until its events are all returned.
    last: Option<RunState>,
    pub steps: u64,
    /// The backstop of time or a cancellation has stopped the run once: every later point
    /// at which it pauses depends on that, so it is not reproducible either.
    clocked: bool,
}

/// The most events a call returns.
pub const EVENTS: usize = 200;

/// The most events a run keeps for later calls: a run that has this many waiting pauses
/// until they are taken.
pub const KEEP: usize = 10_000;

/// The transitions granted to a run at a time.
const SLICE: u64 = 4096;

/// What a call returns of a run.
pub struct Report {
    pub events: Vec<String>,
    /// Events produced and kept for the next call.
    pub more: usize,
    pub state: RunState,
    /// The transitions the run has taken in all.
    pub steps: u64,
    /// Inputs ignored: their channel had no receiver, or they were malformed.
    pub diagnostics: Vec<String>,
}

impl OpenRun {
    pub fn start(program: String, prog: Program, inputs: Vec<String>, kind: Kind) -> Result<OpenRun, String> {
        let prog = Arc::new(prog);
        let engine = match kind {
            Kind::Pim { workers } => {
                Engine::Pim { code: streamlog_pim::load(&prog)?, workers: workers.max(1), machine: None }
            }
            Kind::Psi => {
                let machine = streamlog_psi::Machine::new(&prog)?;
                Engine::Psi { state: Box::new(machine.initial()), errors: false }
            }
        };
        Ok(OpenRun {
            program,
            prog,
            engine,
            inputs: inputs.into(),
            pending: VecDeque::new(),
            last: None,
            steps: 0,
            clocked: false,
        })
    }

    /// Whether the run still has something to give: events kept, or a pause to go on from.
    pub fn open(&self) -> bool {
        !self.pending.is_empty() || matches!(self.last, Some(RunState::Paused { .. }) | None)
    }

    /// Lets the run go on for at most `budget` transitions, until `deadline`, or until
    /// `cancelled` says so.
    pub fn go(&mut self, budget: u64, deadline: Instant, cancelled: &mut dyn FnMut() -> bool) -> Report {
        let captured = Captured::default();
        // Events kept from before are returned first; a run that has ended, or that keeps
        // enough events already, is not moved.
        if matches!(self.last, Some(RunState::Paused { .. }) | None) && self.pending.len() < KEEP {
            let mut state = match &mut self.engine {
                Engine::Pim { .. } => self.go_pim(budget, deadline, cancelled, &captured),
                Engine::Psi { .. } => self.go_psi(budget, deadline, cancelled, &captured),
                Engine::Over => RunState::StoppedFromOutside,
            };
            if let RunState::Paused { reproducible } = &mut state {
                self.clocked |= !*reproducible;
                *reproducible = !self.clocked;
            }
            if !matches!(state, RunState::Paused { .. }) {
                if let Engine::Pim { machine: Some(machine), .. } = &mut self.engine {
                    machine.interrupt();
                }
                self.engine = Engine::Over;
            }
            self.last = Some(state);
        }
        let take = self.pending.len().min(EVENTS);
        let events: Vec<String> = self.pending.drain(..take).collect();
        Report {
            events,
            more: self.pending.len(),
            state: self.last.clone().unwrap_or(RunState::StoppedFromOutside),
            steps: self.steps,
            diagnostics: captured.diagnostics.into_inner().lines().map(str::to_string).collect(),
        }
    }

    fn go_pim(
        &mut self,
        budget: u64,
        deadline: Instant,
        cancelled: &mut dyn FnMut() -> bool,
        out: &Captured,
    ) -> RunState {
        let Engine::Pim { code, workers, machine } = &mut self.engine else { unreachable!() };
        // The budget is granted a slice at a time: between slices the call looks at the
        // events kept, the backstop of time and a cancellation. On one worker the end of a
        // slice is the same point every time.
        let mut left = budget;
        let slice = |left: &mut u64| {
            let s = (*left).min(SLICE);
            *left -= s;
            s
        };
        let first = slice(&mut left);
        let machine = match machine {
            Some(machine) => {
                machine.set_budget(first);
                machine
            }
            None => {
                let config = Config { workers: *workers, budget: Some(first), ..Config::default() };
                machine.insert(Machine::start(code.clone(), config))
            }
        };
        let mut given = first;
        let mut held = false;
        let mut next_check = Instant::now() + Duration::from_millis(50);
        let prog = self.prog.clone();
        let pending = &mut self.pending;
        let inputs = &mut self.inputs;
        let mut lines =
            Lines { prog: &prog, lines: Box::new(std::iter::from_fn(|| inputs.pop_front())), out };
        let state = loop {
            // Within a slice, the backstop and a cancellation are looked at every 50 ms.
            if !held && Instant::now() >= next_check {
                next_check = Instant::now() + Duration::from_millis(50);
                if Instant::now() >= deadline || cancelled() {
                    held = true;
                    machine.hold();
                }
            }
            match machine.next_event(Duration::from_millis(50)) {
                Some(Event::Label(label)) => pending.push_back(label.to_string()),
                Some(Event::Quiescent) => match lines.next_input(&machine.receiving()) {
                    Some((c, v)) => {
                        if let Err(why) = machine.offer(&c, &v) {
                            out.diagnostic(&format!("input ignored: {why}\n"));
                        } else {
                            pending.push_back(Label::In(c, v).to_string());
                        }
                    }
                    None => break RunState::StoppedFromOutside,
                },
                Some(Event::Paused) => {
                    if held {
                        // Where the run stands now depends on the clock.
                        break RunState::Paused { reproducible: false };
                    }
                    if left == 0 || pending.len() >= KEEP {
                        break RunState::Paused { reproducible: true };
                    }
                    if Instant::now() >= deadline || cancelled() {
                        break RunState::Paused { reproducible: false };
                    }
                    let s = slice(&mut left);
                    given += s;
                    machine.set_budget(s);
                }
                Some(Event::Halt(outcome)) => {
                    let errors = machine.census().errors;
                    pending.push_back(Label::Halt(outcome).to_string());
                    let status = match (outcome, errors) {
                        (Outcome::Completed, false) => 0,
                        (Outcome::Completed, true) => 1,
                        (Outcome::Deadlocked, false) => 2,
                        (Outcome::Deadlocked, true) => 3,
                    };
                    let report = (outcome == Outcome::Deadlocked).then(|| machine.deadlock_report());
                    break RunState::Halted { outcome, status, report };
                }
                Some(Event::Stopped(Stop::Resource(why))) => break RunState::ResourceStop(why),
                Some(Event::Stopped(Stop::Fault(why))) => {
                    break RunState::ResourceStop(format!("internal error: {why}"));
                }
                None => {}
            }
        };
        self.steps += given.saturating_sub(machine.budget_left().unwrap_or(0));
        state
    }

    fn go_psi(
        &mut self,
        budget: u64,
        deadline: Instant,
        cancelled: &mut dyn FnMut() -> bool,
        out: &Captured,
    ) -> RunState {
        let Engine::Psi { state, errors } = &mut self.engine else { unreachable!() };
        let machine = match streamlog_psi::Machine::new(&self.prog) {
            Ok(machine) => machine,
            Err(why) => return RunState::ResourceStop(format!("internal error: {why}")),
        };
        let prog = self.prog.clone();
        let mut env =
            Lines { prog: &prog, lines: Box::new(std::iter::from_fn(|| self.inputs.pop_front())), out };
        let mut taken = 0u64;
        let mut interrupted = false;
        let mut kept_enough = false;
        let pending = &mut self.pending;
        let mut observe = |s: &streamlog_psi::State, fired: &streamlog_psi::Fired| -> Result<(), String> {
            taken += 1;
            match &fired.label {
                Label::Err(_) => {
                    *errors = true;
                    pending.push_back(fired.label.to_string());
                }
                Label::Out(..) | Label::In(..) => pending.push_back(fired.label.to_string()),
                _ => {}
            }
            if pending.len() >= KEEP {
                kept_enough = true;
                return Err("enough events kept".into());
            }
            validate(&machine, s)
                .map_err(|why| format!("configuration typing fails after {:?}: {why}", fired.rule))?;
            if taken % 256 == 0 && (Instant::now() >= deadline || cancelled()) {
                interrupted = true;
                return Err("paused".into());
            }
            Ok(())
        };
        let budget = usize::try_from(budget).unwrap_or(usize::MAX);
        let result =
            streamlog_psi::run(&machine, state, &Schedule::RoundRobin, &mut env, budget, &mut observe);
        self.steps += taken;
        match result {
            Err(_) if interrupted => RunState::Paused { reproducible: false },
            Err(_) if kept_enough => RunState::Paused { reproducible: true },
            Err(why) => RunState::ResourceStop(format!("internal error: {why}")),
            Ok((_, End::Halted(outcome))) => {
                self.pending.push_back(Label::Halt(outcome).to_string());
                let status = match (outcome, *errors) {
                    (Outcome::Completed, false) => 0,
                    (Outcome::Completed, true) => 1,
                    (Outcome::Deadlocked, false) => 2,
                    (Outcome::Deadlocked, true) => 3,
                };
                let report = (outcome == Outcome::Deadlocked).then(|| deadlock_report(state));
                RunState::Halted { outcome, status, report }
            }
            Ok((_, End::Waiting)) => RunState::StoppedFromOutside,
            Ok((_, End::Budget)) => RunState::Paused { reproducible: true },
            Ok((_, End::Deep)) => RunState::ResourceStop("a task nests too deeply".into()),
            Ok((_, End::Memory)) => RunState::ResourceStop("the memory limit".into()),
        }
    }

    /// Puts the events of a report back, before those still kept: a call that the client
    /// cancelled gets no answer, so its events come with the next call.
    pub fn unread(&mut self, events: Vec<String>) {
        for e in events.into_iter().rev() {
            self.pending.push_front(e);
        }
    }

    /// Ends the run from outside; what it was, in words.
    pub fn stop(&mut self) -> String {
        if let Engine::Pim { machine: Some(machine), .. } = &mut self.engine {
            machine.interrupt();
        }
        self.engine = Engine::Over;
        self.last = Some(RunState::StoppedFromOutside);
        format!("the run of {}", self.program)
    }
}
