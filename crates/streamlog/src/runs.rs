//! A run of a program on either machine, with the line protocol of `docs/syntax.md`:
//! inputs one per line, visible events one per line. `run` and `ref run` connect a run to
//! the standard streams; `streamlog test` gives it the `% input:` lines of a file and keeps
//! what it writes.

use crate::{EX_INTERNAL, EX_UNAVAILABLE};
use std::cell::RefCell;
use std::io::{self, BufRead, Write};
use streamlog_check::{Checker, Delta, Gamma};
use streamlog_core::{Label, Outcome, Program, Symbol, Term};
use streamlog_pim::{Config, Event, Stop};
use streamlog_psi::{
    End, Environment, Fired, Machine, Schedule, State, deadlock_report, interruption_report, run, validate,
};
use streamlog_syntax::parse_written_value;

/// The lines of input a run reads, one input event each.
pub type Input<'a> = Box<dyn Iterator<Item = String> + 'a>;

/// Standard input, line by line, until it ends or cannot be read.
pub fn stdin() -> Input<'static> {
    Box::new(io::stdin().lock().lines().map_while(Result::ok))
}

/// The status with which [`parallel`] ends a run that spent its budget of transitions
/// (`Config::budget`): no status of a run, and not concluded.
pub const PAUSED: u8 = 200;

/// Where a run writes: its lines of standard output, and its diagnostics.
pub trait Output {
    /// One line of standard output: an event, or the outcome.
    fn line(&self, line: &str);
    /// Text for standard error; it brings its own line breaks.
    fn diagnostic(&self, text: &str);
    /// An output event `c!v` of the program: its line, unless the channel is written to a
    /// file (`crate::write`).
    fn send(&self, label: &Label) {
        self.line(&label.to_string());
    }
}

/// The standard streams.
pub struct Stdio;

impl Output for Stdio {
    fn line(&self, line: &str) {
        println!("{line}");
        let _ = io::stdout().flush();
    }

    fn diagnostic(&self, text: &str) {
        eprint!("{text}");
    }
}

/// What a run wrote, kept: its lines of output, and its diagnostics.
#[derive(Default)]
pub struct Captured {
    pub lines: RefCell<Vec<String>>,
    pub diagnostics: RefCell<String>,
}

impl Output for Captured {
    fn line(&self, line: &str) {
        self.lines.borrow_mut().push(line.to_string());
    }

    fn diagnostic(&self, text: &str) {
        self.diagnostics.borrow_mut().push_str(text);
    }
}

/// The environment of a run: one input per line.
/// The environment of a run: input lines, read whenever the run waits (the reference
/// machine reads them through [`Environment`], the runtime's loop through `next_input`).
pub struct Lines<'a> {
    pub prog: &'a Program,
    pub lines: Input<'a>,
    pub out: &'a dyn Output,
}

impl Environment for Lines<'_> {
    fn input(&mut self, receiving: &[Symbol]) -> Option<(Symbol, Term)> {
        self.next_input(receiving)
    }
}

impl Lines<'_> {
    /// The next well-formed input for a channel on which a task is receiving; `None` at
    /// the end of the input.
    pub fn next_input(&mut self, receiving: &[Symbol]) -> Option<(Symbol, Term)> {
        loop {
            // End of input: the environment has gone, and the run is ended from outside.
            let line = self.lines.next()?;
            match input_line(self.prog, &line) {
                Ok(None) => continue,
                Ok(Some((c, _))) if !receiving.contains(&c) => self.out.diagnostic(&format!(
                    "streamlog: input `{}` ignored: no task is receiving on `{c}`\n",
                    line.trim()
                )),
                Ok(Some(input)) => return Some(input),
                Err(why) => {
                    self.out.diagnostic(&format!("streamlog: input `{}` ignored: {why}\n", line.trim()))
                }
            }
        }
    }
}

/// An input line read as an input event `c?v`: `None` for a blank line or a comment, and
/// the reason if the line is not an input of the program.
pub fn input_line(prog: &Program, line: &str) -> Result<Option<(Symbol, Term)>, String> {
    let line = line.trim();
    if line.is_empty() || line.starts_with('%') {
        return Ok(None);
    }
    let Some((c, v)) = line.split_once('?').or_else(|| line.split_once(char::is_whitespace)) else {
        return Err("expected `c?v` or `c v`".into());
    };
    let c = Symbol::new(c.trim());
    let Some(payload) = prog.ext_payload(&c) else {
        return Err(format!("`{c}` is not an environment channel"));
    };
    // R-IN: the environment may supply only values of the payload type (§3.2), read at that
    // type (§1.2): `4/2` is an input for a `rat` channel and not for an `int` one.
    let value = parse_written_value(prog, v.trim()).map_err(|d| d.to_string())?;
    if let Err(why) = Checker::new(prog).check(&Gamma::new(), &Delta::new(), &value, payload) {
        return Err(format!(
            "`{c}` carries {payload}, and `{}` is not a value of that type (§1.2, §3.2): {why}",
            v.trim()
        ));
    }
    Ok(Some((c, value.strip())))
}

pub struct RunOptions {
    pub schedule: Schedule,
    pub max_steps: usize,
    pub trace: bool,
    pub validating: bool,
    /// Report the steps the run took on standard error at its end (`ref run --steps`).
    pub steps: bool,
}

/// The status of a load that failed: 69 for a program that uses what specification v0.13
/// adds to channels, which the parallel runtime refuses until it runs it, 70 for any other
/// failure.
fn refused(prog: &Program) -> u8 {
    if prog.v013_channel_feature().is_some() { EX_UNAVAILABLE } else { EX_INTERNAL }
}

/// A run on PSI, the reference machine, of a checked and elaborated program. Returns the
/// exit status.
pub fn reference(prog: &Program, options: &RunOptions, input: Input<'_>, out: &dyn Output) -> u8 {
    let machine = match Machine::new(prog) {
        Ok(machine) => machine,
        Err(why) => {
            out.diagnostic(&format!("streamlog: {why}\n"));
            return refused(prog);
        }
    };
    let mut state = machine.initial();
    let mut errors = false;
    let mut taken = 0usize;
    let trace = options.trace;
    let validating = options.validating;
    let mut observe = |s: &State, fired: &Fired| -> Result<(), String> {
        taken += 1;
        match &fired.label {
            Label::Out(..) => out.send(&fired.label),
            Label::Err(_) => {
                errors = true;
                if trace {
                    out.line(&fired.label.to_string());
                } else {
                    out.diagnostic(&format!("{}\n", fired.label));
                }
            }
            // A failure that a group caught (v0.13): shown like an error, and not one of the run.
            Label::Caught(_) => {
                if trace {
                    out.line(&fired.label.to_string());
                } else {
                    out.diagnostic(&format!("{}\n", fired.label));
                }
            }
            Label::In(..) if trace => out.line(&fired.label.to_string()),
            _ => {}
        }
        if validating {
            validate(&machine, s).map_err(|why| {
                format!("configuration typing fails after {:?} of task {}: {why}", fired.rule, fired.actor)
            })?;
        }
        Ok(())
    };
    let mut env = Lines { prog, lines: input, out };
    let result = run(&machine, &mut state, &options.schedule, &mut env, options.max_steps, &mut observe);
    if options.steps {
        // The step that ends a run too deep or out of memory is taken but not observed.
        let taken = taken + usize::from(matches!(result, Ok((_, End::Deep | End::Memory))));
        out.diagnostic(&format!("streamlog: {taken} steps\n"));
    }
    match result {
        Err(why) => {
            out.diagnostic(&format!("streamlog: internal error: {why}\n"));
            EX_INTERNAL
        }
        Ok((_, End::Halted(outcome))) => {
            if trace {
                out.line(&Label::Halt(outcome).to_string());
            }
            match (outcome, errors) {
                (Outcome::Completed, false) => 0,
                (Outcome::Completed, true) => {
                    out.diagnostic("streamlog: completed with errors\n");
                    1
                }
                (Outcome::Deadlocked, _) => {
                    out.diagnostic(&format!("streamlog: {}", deadlock_report(&state)));
                    if errors { 3 } else { 2 }
                }
            }
        }
        Ok((_, End::Waiting)) => {
            out.diagnostic(&format!(
                "streamlog: terminated at the end of input; {}",
                interruption_report(&machine, &state, errors)
            ));
            4
        }
        Ok((_, End::Budget)) => {
            out.diagnostic(&format!(
                "streamlog: resource stop: the limit of {} steps was reached; {}",
                options.max_steps,
                interruption_report(&machine, &state, errors)
            ));
            5
        }
        Ok((_, End::Deep)) => {
            out.diagnostic(&format!(
                "streamlog: resource stop: the process of a task, or a goal of its search, nests more than {} levels; {}",
                streamlog_psi::MAX_TASK_NESTING,
                interruption_report(&machine, &state, errors)
            ));
            5
        }
        Ok((_, End::Memory)) => {
            out.diagnostic(&format!(
                "streamlog: resource stop: the memory in use passed seven eighths of the limit of {} MiB (--max-memory); {}",
                streamlog_memory::limit().unwrap_or(0) >> 20,
                interruption_report(&machine, &state, errors)
            ));
            5
        }
    }
}

#[derive(Clone)]
pub struct PimOptions {
    pub config: Config,
    pub trace: bool,
    /// The device of the batches, if one was named.
    pub device: Option<String>,
    /// With `--bulk-report`: the name of the root file, for the places of the report of
    /// the evaluation of `ext(p)` at load (`crate::plan`), which goes to standard error.
    pub bulk_report: Option<String>,
}

/// A run on PIM, the parallel runtime, of a checked and elaborated program. Returns the
/// exit status.
pub fn parallel(prog: &Program, options: &PimOptions, input: Input<'_>, out: &dyn Output) -> u8 {
    // A device that was asked for and cannot be used ends the run before it starts. A
    // device that fails later is made up for on the CPU, with a diagnostic: when it
    // computes the extensions here, and for a batch it fails on during the run.
    let loaded = match (&options.device, &options.bulk_report) {
        // The report of the evaluation at load: on the device asked for, else on every core,
        // as the load does without one.
        (device, Some(root)) => {
            let device = device.as_deref().unwrap_or("cores");
            if let Err(why) = streamlog_devices::probe(device) {
                out.diagnostic(&format!("streamlog: the device `{device}` cannot be used: {why}\n"));
                return EX_UNAVAILABLE;
            }
            let shown = std::sync::Mutex::new(None);
            let loaded = streamlog_core::deep(|| {
                streamlog_pim::load_with(prog, &|_| {
                    let (rules, origins) = streamlog_pim::tabled::rules_with_origins(prog)?;
                    let evaluation = streamlog_devices::extensions(device, &rules)?;
                    *shown.lock().unwrap_or_else(std::sync::PoisonError::into_inner) =
                        Some(crate::plan::report(prog, root, &rules, &origins, &evaluation, device));
                    Ok(evaluation.ext)
                })
            });
            if let Some(text) = shown.into_inner().unwrap_or_else(std::sync::PoisonError::into_inner) {
                out.diagnostic(&format!(
                    "bulk report: ext(p) of the GPU-eligible predicates, computed at load\n{text}"
                ));
            }
            loaded
        }
        (None, None) => streamlog_pim::load(prog),
        (Some(device), None) => {
            if let Err(why) = streamlog_devices::probe(device) {
                out.diagnostic(&format!("streamlog: the device `{device}` cannot be used: {why}\n"));
                return EX_UNAVAILABLE;
            }
            let on_device = streamlog_pim::load_with(prog, &|rules| {
                streamlog_devices::extensions(device, rules).map(|evaluation| evaluation.ext)
            });
            on_device.or_else(|why| {
                out.diagnostic(&format!(
                    "streamlog: the device `{device}` did not compute the extensions ({why}); they were \
                     computed on the CPU\n"
                ));
                streamlog_pim::load(prog)
            })
        }
    };
    let code = match loaded {
        Ok(code) => code,
        Err(why) => {
            out.diagnostic(&format!("streamlog: {why}\n"));
            return refused(prog);
        }
    };
    let mut config = options.config.clone();
    if let Some(device) = &options.device {
        match streamlog_devices::engine(device, &code.extensions(), code.instances()) {
            Ok(engine) => config.engine = Some(engine),
            Err(why) => {
                out.diagnostic(&format!("streamlog: the device `{device}` cannot be used: {why}\n"));
                return EX_UNAVAILABLE;
            }
        }
    }
    let mut env = Lines { prog, lines: input, out };
    let mut machine = streamlog_pim::Machine::start(code, config);
    let trace = options.trace;
    let mut told = 0;
    loop {
        // What a device failed on, once each, as it happens.
        let diagnostics = machine.device_diagnostics();
        for diagnostic in &diagnostics[told.min(diagnostics.len())..] {
            out.diagnostic(&format!("streamlog: {diagnostic}\n"));
        }
        told = diagnostics.len();
        // The run is not timed: the host waits for the next event as long as it takes.
        match machine.wait_event() {
            Event::Label(label) => match &label {
                Label::Out(..) => out.send(&label),
                Label::Err(_) | Label::Caught(_) if !trace => out.diagnostic(&format!("{label}\n")),
                _ => out.line(&label.to_string()),
            },
            // Quiescent: only the environment can move the program on.
            Event::Quiescent => match env.next_input(&machine.receiving()) {
                Some((c, v)) => match machine.offer(&c, &v) {
                    Ok(()) if trace => out.line(&Label::In(c, v).to_string()),
                    Ok(()) => {}
                    Err(why) => out.diagnostic(&format!("streamlog: input ignored: {why}\n")),
                },
                // End of input: the environment has gone, and the run is ended from outside.
                None => {
                    out.diagnostic(&format!(
                        "streamlog: terminated at the end of input; {}",
                        machine.interrupt()
                    ));
                    return 4;
                }
            },
            Event::Halt(outcome) => {
                let errors = machine.census().errors;
                if trace {
                    out.line(&Label::Halt(outcome).to_string());
                }
                return match (outcome, errors) {
                    (Outcome::Completed, false) => 0,
                    (Outcome::Completed, true) => {
                        out.diagnostic("streamlog: completed with errors\n");
                        1
                    }
                    (Outcome::Deadlocked, _) => {
                        out.diagnostic(&format!("streamlog: {}", machine.deadlock_report()));
                        if errors { 3 } else { 2 }
                    }
                };
            }
            Event::Stopped(Stop::Resource(why)) => {
                out.diagnostic(&format!("streamlog: resource stop: {why}; {}", machine.interrupt()));
                return 5;
            }
            Event::Stopped(Stop::Fault(why)) => {
                out.diagnostic(&format!("streamlog: internal error: {why}\n"));
                return EX_INTERNAL;
            }
            // Only a run with a budget pauses (the workspace server's tests): it is not
            // concluded. `streamlog run` gives none.
            Event::Paused => {
                out.diagnostic(&format!(
                    "streamlog: the run spent its budget of transitions; {}",
                    machine.interrupt()
                ));
                return PAUSED;
            }
        }
    }
}
