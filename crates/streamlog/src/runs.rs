//! A run of a program on either machine, with the line protocol of `docs/syntax.md`:
//! inputs one per line, visible events one per line. `run` and `ref run` connect a run to
//! the standard streams; `streamlog test` gives it the `% input:` lines of a file and keeps
//! what it writes.

use crate::{EX_INTERNAL, EX_UNAVAILABLE};
use std::cell::RefCell;
use std::collections::VecDeque;
use std::io::{self, BufRead, Write};
use std::sync::mpsc::Receiver;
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
        self.event(label);
    }
    /// A visible event of a trace, or the outcome: its line, `c!v`, `c?v`, `err(e)`,
    /// `caught(e)`, `✓` or `δ`; or its JSON with `--io json` ([`JsonOut`]).
    fn event(&self, label: &Label) {
        self.line(&label.to_string());
    }
}

/// `--io json`: every event as one line of JSON (`docs/syntax.md`, *JSON at the boundary*):
/// an output `{"channel": "c", "value": v}`, an input in a trace the same with
/// `"input": true`, `{"err": e}`, `{"caught": e}`, `{"outcome": "✓"}`. Values are written
/// as `--write` writes JSON, rationals that are no decimal tagged `{"rat": "n/d"}`.
pub struct JsonOut<'a> {
    pub prog: &'a Program,
    pub inner: &'a dyn Output,
}

impl JsonOut<'_> {
    fn value(&self, v: &Term, ty: &streamlog_core::Ty) -> String {
        let text = streamlog_core::deep(|| {
            streamlog_syntax::write::value_json(self.prog, v, ty, streamlog_syntax::write::Layout::default())
        });
        match text {
            Ok(t) => t.trim_end().to_string(),
            // A value the mapping does not hold: its text, as a JSON string.
            Err(_) => {
                let mut s = String::new();
                streamlog_syntax::data::json_quote(&v.to_string(), &mut s);
                s
            }
        }
    }
}

impl Output for JsonOut<'_> {
    fn line(&self, line: &str) {
        self.inner.line(line);
    }

    fn diagnostic(&self, text: &str) {
        self.inner.diagnostic(text);
    }

    fn event(&self, label: &Label) {
        let quote = |s: &str| {
            let mut out = String::new();
            streamlog_syntax::data::json_quote(s, &mut out);
            out
        };
        let payload = |c: &Symbol| self.prog.ext_payload(c).cloned().unwrap_or(streamlog_core::Ty::Int);
        let line = match label {
            Label::Out(c, v) => {
                format!("{{\"channel\": {}, \"value\": {}}}", quote(c.as_str()), self.value(v, &payload(c)))
            }
            Label::In(c, v) => format!(
                "{{\"channel\": {}, \"value\": {}, \"input\": true}}",
                quote(c.as_str()),
                self.value(v, &payload(c))
            ),
            Label::Err(e) => {
                format!("{{\"err\": {}}}", self.value(&e.to_term(), &streamlog_core::Ty::error()))
            }
            Label::Caught(e) => {
                format!("{{\"caught\": {}}}", self.value(&e.to_term(), &streamlog_core::Ty::error()))
            }
            other => format!("{{\"outcome\": {}}}", quote(&other.to_string())),
        };
        self.inner.line(&line);
    }
}

/// One input line of `--io json` as a line `c?v` of the text protocol.
pub fn json_input_line(prog: &Program, line: &str) -> Result<String, String> {
    use streamlog_syntax::data::{Json, parse_json};
    let (json, _) = parse_json(line.trim(), 0).map_err(|d| d.to_string())?;
    let Json::Obj(members) = &json else {
        return Err("expected an object `{\"channel\": \"c\", \"value\": v}`".into());
    };
    let member = |key: &str| members.iter().find(|(k, _, _)| k == key).map(|(_, v, _)| v);
    let Some(Json::Str(c)) = member("channel") else {
        return Err("expected the member `\"channel\"`, the name of an environment channel".into());
    };
    let Some(value) = member("value") else {
        return Err("expected the member `\"value\"`".into());
    };
    let channel = Symbol::new(c);
    let Some(payload) = prog.ext_payload(&channel) else {
        return Err(format!("`{c}` is not an environment channel"));
    };
    let text = streamlog_core::deep(|| streamlog_syntax::write::json_value_text(prog, value, payload))?;
    Ok(format!("{c}?{text}"))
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

/// Where the inputs of a run come from: lines, of text or of JSON (`--io json`), read when
/// the run waits; or, with `--inputs eager`, read on a thread of their own and offered
/// whenever a task receives on their channel.
pub struct Feed<'a> {
    pub lines: Input<'a>,
    pub json: bool,
    pub eager: Option<Receiver<String>>,
}

impl<'a> Feed<'a> {
    /// Lines of text, read when the run waits.
    pub fn lines(lines: Input<'a>) -> Feed<'a> {
        Feed { lines, json: false, eager: None }
    }
}

/// Standard input read on a thread of its own, line by line, for `--inputs eager`. The
/// channel disconnects when standard input ends.
pub fn stdin_queue() -> Receiver<String> {
    let (tx, rx) = std::sync::mpsc::channel();
    std::thread::spawn(move || {
        for line in io::stdin().lock().lines().map_while(Result::ok) {
            if tx.send(line).is_err() {
                break;
            }
        }
    });
    rx
}

/// Lines read on a thread of their own, and the inputs read from them that no task has
/// taken yet, oldest first (`--inputs eager`).
pub type Eager = (Receiver<String>, VecDeque<(Symbol, Term)>);

/// The environment of a run: input lines (the reference machine reads them through
/// [`Environment`], the runtime's loop through `next_input` and `ready`).
pub struct Lines<'a> {
    pub prog: &'a Program,
    pub lines: Input<'a>,
    pub out: &'a dyn Output,
    /// `--io json`: each line is `{"channel": "c", "value": v}`.
    pub json: bool,
    /// `--inputs eager`: the lines as they arrive, and the inputs read from them that no
    /// task has taken yet, oldest first.
    pub eager: Option<Eager>,
}

impl<'a> Lines<'a> {
    pub fn new(prog: &'a Program, feed: Feed<'a>, out: &'a dyn Output) -> Lines<'a> {
        Lines {
            prog,
            lines: feed.lines,
            out,
            json: feed.json,
            eager: feed.eager.map(|rx| (rx, VecDeque::new())),
        }
    }

    /// Whether inputs are offered while the run goes on (`--inputs eager`).
    pub fn is_eager(&self) -> bool {
        self.eager.is_some()
    }
}

impl Environment for Lines<'_> {
    fn input(&mut self, receiving: &[Symbol]) -> Option<(Symbol, Term)> {
        self.next_input(receiving)
    }

    fn ready(&mut self, receiving: &[Symbol]) -> Option<(Symbol, Term)> {
        self.ready_input(receiving)
    }
}

/// The next line of input, if it is there or `next_line` waits for it.
enum Next {
    Line(String),
    NotYet,
    End,
}

impl Lines<'_> {
    fn next_line(&mut self, wait: bool) -> Next {
        match &mut self.eager {
            None => match self.lines.next() {
                Some(line) => Next::Line(line),
                None => Next::End,
            },
            Some((rx, _)) if wait => match rx.recv() {
                Ok(line) => Next::Line(line),
                Err(_) => Next::End,
            },
            Some((rx, _)) => match rx.try_recv() {
                Ok(line) => Next::Line(line),
                Err(std::sync::mpsc::TryRecvError::Empty) => Next::NotYet,
                Err(std::sync::mpsc::TryRecvError::Disconnected) => Next::End,
            },
        }
    }

    /// A line as an input: `None` for a blank line or a comment, and for a line that is no
    /// input of the program, which is reported.
    fn parse(&self, line: &str) -> Option<(Symbol, Term)> {
        let text = if self.json {
            if line.trim().is_empty() {
                return None;
            }
            match json_input_line(self.prog, line) {
                Ok(text) => text,
                Err(why) => {
                    self.out.diagnostic(&format!("streamlog: input `{}` ignored: {why}\n", line.trim()));
                    return None;
                }
            }
        } else {
            line.to_string()
        };
        match input_line(self.prog, &text) {
            Ok(input) => input,
            Err(why) => {
                self.out.diagnostic(&format!("streamlog: input `{}` ignored: {why}\n", line.trim()));
                None
            }
        }
    }

    fn ignored(&self, c: &Symbol, v: &Term) {
        self.out.diagnostic(&format!("streamlog: input `{c}?{v}` ignored: no task is receiving on `{c}`\n"));
    }

    /// The next well-formed input for a channel on which a task is receiving, when the run
    /// waits; `None` at the end of the input.
    pub fn next_input(&mut self, receiving: &[Symbol]) -> Option<(Symbol, Term)> {
        // Inputs read eagerly and not taken: at quiescence one for a channel on which no
        // task receives can never be taken, and is reported.
        while let Some((_, pending)) = &mut self.eager
            && let Some((c, v)) = pending.pop_front()
        {
            if receiving.contains(&c) {
                return Some((c, v));
            }
            self.ignored(&c, &v);
        }
        loop {
            // End of input: the environment has gone, and the run is ended from outside.
            let line = match self.next_line(true) {
                Next::Line(line) => line,
                Next::NotYet | Next::End => return None,
            };
            match self.parse(&line) {
                None => continue,
                Some((c, v)) if !receiving.contains(&c) => self.ignored(&c, &v),
                Some(input) => return Some(input),
            }
        }
    }

    /// `--inputs eager`: the oldest input read so far, if a task receives on its channel;
    /// it does not wait for a line. Inputs keep their order: a later one waits behind it.
    pub fn ready_input(&mut self, receiving: &[Symbol]) -> Option<(Symbol, Term)> {
        self.eager.as_ref()?;
        while let Next::Line(line) = self.next_line(false) {
            if let Some(input) = self.parse(&line)
                && let Some((_, pending)) = &mut self.eager
            {
                pending.push_back(input);
            }
        }
        let (_, pending) = self.eager.as_mut()?;
        match pending.front() {
            Some((c, _)) if receiving.contains(c) => pending.pop_front(),
            _ => None,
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

/// A run on PSI, the reference machine, of a checked and elaborated program. Returns the
/// exit status.
pub fn reference(prog: &Program, options: &RunOptions, input: Feed<'_>, out: &dyn Output) -> u8 {
    let machine = match Machine::new(prog) {
        Ok(machine) => machine,
        Err(why) => {
            out.diagnostic(&format!("streamlog: {why}\n"));
            return EX_INTERNAL;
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
                    out.event(&fired.label);
                } else {
                    out.diagnostic(&format!("{}\n", fired.label));
                }
            }
            // A failure that a group caught (v0.13): shown like an error, and not one of the run.
            Label::Caught(_) => {
                if trace {
                    out.event(&fired.label);
                } else {
                    out.diagnostic(&format!("{}\n", fired.label));
                }
            }
            Label::In(..) if trace => out.event(&fired.label),
            _ => {}
        }
        if validating {
            validate(&machine, s).map_err(|why| {
                format!("configuration typing fails after {:?} of task {}: {why}", fired.rule, fired.actor)
            })?;
        }
        Ok(())
    };
    let mut env = Lines::new(prog, input, out);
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
                out.event(&Label::Halt(outcome));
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
pub fn parallel(prog: &Program, options: &PimOptions, input: Feed<'_>, out: &dyn Output) -> u8 {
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
            return EX_INTERNAL;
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
    let mut env = Lines::new(prog, input, out);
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
        // `--inputs eager`: every input that a task can take now is offered now (§3.2, item
        // 2), in the order of the lines.
        let event = if env.is_eager() {
            while let Some((c, v)) = env.ready_input(&machine.receiving()) {
                match machine.offer(&c, &v) {
                    Ok(()) if trace => out.event(&Label::In(c, v)),
                    Ok(()) => {}
                    Err(why) => out.diagnostic(&format!("streamlog: input ignored: {why}\n")),
                }
            }
            // A line may come at any time: wait briefly, then look again.
            match machine.next_event(std::time::Duration::from_millis(2)) {
                Some(event) => event,
                None => continue,
            }
        } else {
            // The run is not timed: the host waits for the next event as long as it takes.
            machine.wait_event()
        };
        match event {
            Event::Label(label) => match &label {
                Label::Out(..) => out.send(&label),
                Label::Err(_) | Label::Caught(_) if !trace => out.diagnostic(&format!("{label}\n")),
                _ => out.event(&label),
            },
            // Quiescent: only the environment can move the program on.
            Event::Quiescent => match env.next_input(&machine.receiving()) {
                Some((c, v)) => match machine.offer(&c, &v) {
                    Ok(()) if trace => out.event(&Label::In(c, v)),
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
                    out.event(&Label::Halt(outcome));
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
