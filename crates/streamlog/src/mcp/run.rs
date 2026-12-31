//! The tools `run` and `start` and their continuations (`next`, `events`, `offer`, `stop`):
//! a run on the parallel runtime or on the reference machine, bounded by a budget of
//! transitions and a backstop of time. A call leaves a run halted, stopped from outside,
//! in a resource stop or paused; a live run (`start`) can also be left waiting for an input
//! (docs/integrations/workspace-server.md, *The workspace server*).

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
    /// A live run is quiescent: tasks receive on these environment channels and nothing else
    /// can move; `offer` gives one an input. No exit status: the run has not ended.
    Waiting { channels: Vec<String> },
}

impl RunState {
    pub fn name(&self) -> &'static str {
        match self {
            RunState::Halted { .. } => "halted",
            RunState::StoppedFromOutside => "stopped from outside",
            RunState::ResourceStop(_) => "resource stop",
            RunState::Paused { .. } => "paused",
            RunState::Waiting { .. } => "waiting",
        }
    }

    pub fn status(&self) -> Option<u8> {
        match self {
            RunState::Halted { status, .. } => Some(*status),
            RunState::StoppedFromOutside => Some(4),
            RunState::ResourceStop(_) => Some(5),
            RunState::Paused { .. } | RunState::Waiting { .. } => None,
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
    /// The counters of a run of the parallel runtime, once it was stopped from outside
    /// (`streamlog run --counters`).
    pub counted: Option<String>,
    /// The backstop of time or a cancellation has stopped the run once: every later point
    /// at which it pauses depends on that, so it is not reproducible either.
    clocked: bool,
    /// A live run waits when it is quiescent and has no input left; another run is then
    /// stopped from outside, as at the end of standard input.
    live: bool,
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
    pub fn start(
        program: String,
        prog: Program,
        inputs: Vec<String>,
        kind: Kind,
        live: bool,
    ) -> Result<OpenRun, String> {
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
            counted: None,
            clocked: false,
            live,
        })
    }

    /// Whether the run still has something to give: events kept, a pause to go on from, or
    /// a wait for an input.
    pub fn open(&self) -> bool {
        !self.pending.is_empty() || self.moves()
    }

    /// Whether a call may move the run: it has not ended.
    fn moves(&self) -> bool {
        matches!(self.last, Some(RunState::Paused { .. } | RunState::Waiting { .. }) | None)
    }

    /// The program the run was started with: the snapshot.
    pub fn program(&self) -> &Program {
        &self.prog
    }

    /// The channels a waiting run receives on; none if it is not waiting.
    pub fn waiting_on(&self) -> Option<&[String]> {
        match &self.last {
            Some(RunState::Waiting { channels }) => Some(channels),
            _ => None,
        }
    }

    /// Queues an input line, offered when the run next waits (at once, if it waits now).
    pub fn offer(&mut self, line: String) {
        self.inputs.push_back(line);
    }

    /// Lets the run go on for at most `budget` transitions, until `deadline`, or until
    /// `cancelled` says so.
    pub fn go(&mut self, budget: u64, deadline: Instant, cancelled: &mut dyn FnMut() -> bool) -> Report {
        let captured = Captured::default();
        // Events kept from before are returned first; a run that has ended, or that keeps
        // enough events already, is not moved.
        if self.moves() && self.pending.len() < KEEP {
            let mut state = match &mut self.engine {
                Engine::Pim { .. } => self.go_pim(budget, deadline, cancelled, &captured),
                Engine::Psi { .. } => self.go_psi(budget, deadline, cancelled, &captured),
                Engine::Over => RunState::StoppedFromOutside,
            };
            if let RunState::Paused { reproducible } = &mut state {
                self.clocked |= !*reproducible;
                *reproducible = !self.clocked;
            }
            if !matches!(state, RunState::Paused { .. } | RunState::Waiting { .. }) {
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
                // Counting costs a test per turn, call and message: live runs always count.
                let config =
                    Config { workers: *workers, budget: Some(first), counters: true, ..Config::default() };
                machine.insert(Machine::start(code.clone(), config))
            }
        };
        let mut given = first;
        let mut held = false;
        let mut next_check = Instant::now() + Duration::from_millis(50);
        let prog = self.prog.clone();
        let pending = &mut self.pending;
        let inputs = &mut self.inputs;
        let mut lines = Lines {
            prog: &prog,
            lines: Box::new(std::iter::from_fn(|| inputs.pop_front())),
            out,
            json: false,
            queue: None,
            pending: std::collections::VecDeque::new(),
            eager: false,
            host: None,
            receivable: Default::default(),
        };
        let live = self.live;
        // A run left waiting is quiescent, and its notice has been taken: the next input, if
        // there is one, is offered now.
        if let Some(RunState::Waiting { .. }) = &self.last {
            match lines.next_input(&machine.receiving()) {
                Some((c, v)) => match machine.offer(&c, &v) {
                    Ok(()) => pending.push_back(Label::In(c, v).to_string()),
                    Err(why) => out.diagnostic(&format!("input ignored: {why}\n")),
                },
                None => {
                    let channels = machine.receiving().iter().map(ToString::to_string).collect();
                    return RunState::Waiting { channels };
                }
            }
        }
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
                    None if live => {
                        break RunState::Waiting {
                            channels: machine.receiving().iter().map(ToString::to_string).collect(),
                        };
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
        let mut env = Lines {
            prog: &prog,
            lines: Box::new(std::iter::from_fn(|| self.inputs.pop_front())),
            out,
            json: false,
            queue: None,
            pending: std::collections::VecDeque::new(),
            eager: false,
            host: None,
            receivable: Default::default(),
        };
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
                Label::Out(..) | Label::In(..) | Label::Caught(_) => {
                    pending.push_back(fired.label.to_string())
                }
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
            Ok((_, End::Waiting)) if self.live => {
                let channels = machine
                    .enabled_all(state)
                    .into_iter()
                    .filter_map(|(_, e)| match e {
                        streamlog_psi::Enabled::Input(c) => Some(c.to_string()),
                        _ => None,
                    })
                    .collect::<std::collections::BTreeSet<_>>()
                    .into_iter()
                    .collect();
                RunState::Waiting { channels }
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

    /// The inspector (W4): every task that exists, with its status and where it stands, the
    /// mailbox it waits on and the owner of the future it waits for, at the point where
    /// the run paused, without ending it. Empty before the first call and after the end.
    pub fn inspect(&self) -> String {
        match &self.engine {
            Engine::Pim { machine: Some(machine), .. } => machine.task_list(),
            // The per-task lines of the deadlock report describe any state; its first line,
            // which says the state is deadlocked, does not belong here.
            Engine::Psi { state, .. } => {
                streamlog_psi::deadlock_report(state).lines().skip(1).map(|l| format!("{l}\n")).collect()
            }
            _ => String::new(),
        }
    }

    /// Ends the run from outside; what it was, in words, with what the machine says of
    /// the state it ended in (the tasks left, and whether it was waiting).
    pub fn stop(&mut self) -> String {
        let report = match &mut self.engine {
            Engine::Pim { machine: Some(machine), .. } => {
                let report = machine.interrupt();
                self.counted = machine.counters().map(|c| crate::runs::counters_report(&c));
                report
            }
            Engine::Psi { state, errors } => match streamlog_psi::Machine::new(&self.prog) {
                Ok(machine) => streamlog_psi::interruption_report(&machine, state, *errors),
                Err(_) => String::new(),
            },
            _ => String::new(),
        };
        self.engine = Engine::Over;
        self.last = Some(RunState::StoppedFromOutside);
        let report = report.trim_end();
        if report.is_empty() {
            format!("the run of {}", self.program)
        } else {
            format!("the run of {}: {report}", self.program)
        }
    }
}
