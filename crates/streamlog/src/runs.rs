//! A run of a program on either machine, with the line protocol of `docs/language/syntax.md`:
//! inputs one per line, visible events one per line. `run` and `ref run` connect a run to
//! the standard streams; `streamlog test` gives it the `% input:` lines of a file and keeps
//! what it writes.

use crate::arrivals::{Arrivals, Line, Next};
use crate::host::{Served, Server, told};
use crate::ways::{FOLLOWED, IN_PART, THROUGH};
use crate::{EX_INTERNAL, EX_UNAVAILABLE};
use std::cell::{Cell, RefCell};
use std::collections::{BTreeSet, VecDeque};
use std::io::{self, Write};
use std::sync::atomic::{AtomicBool, Ordering};
use std::sync::{Arc, Mutex, PoisonError};
use std::time::{Duration, Instant};
use streamlog_check::{Checker, Delta, Gamma};
use streamlog_core::{Label, Program, Symbol, Term};
use streamlog_host::inside::{self, Compiled};
use streamlog_host::{Error, Event, Options, Outcome, Program as Hosted, Run, Stop};
use streamlog_pim::Config;
use streamlog_psi::{
    End, Environment, Fired, Machine, Schedule, State, deadlock_report, interruption_report, run, validate,
};
use streamlog_syntax::{parse_written_value, split_input};

/// The lines of input a run reads, one input event each.
pub type Input<'a> = Box<dyn Iterator<Item = String> + 'a>;

/// The status with which [`parallel`] ends a run that spent its budget of transitions
/// (`Config::budget`): no status of a run, and not concluded.
pub const PAUSED: u8 = 200;

/// Where a run writes: its lines of standard output, and its diagnostics.
pub trait Output {
    /// One line of standard output: an event, or the outcome.
    fn line(&self, line: &str);
    /// Text for standard error; it brings its own line breaks.
    fn diagnostic(&self, text: &str);
    /// The run waits now, for its tasks or its environment: whoever reads the lines gets those
    /// that were held back.
    fn flush(&self) {}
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

/// `--io json`: every event as one line of JSON (`docs/reference/host-protocol.md`, *JSON at the boundary*):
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

    fn flush(&self) {
        self.inner.flush();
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

/// The standard streams, for a run that says when it waits ([`Output::flush`]): lines that come one
/// right after the other are written together, which a program that answers many short inputs
/// spends most of its time on otherwise. A line is held back for [`HELD`] at most, and not at all
/// once the run waits; and a diagnostic comes after the lines before it.
#[derive(Default)]
pub struct Together {
    lines: RefCell<String>,
    since: Cell<Option<Instant>>,
}

/// How long and how much [`Together`] holds back.
const HELD: Duration = Duration::from_millis(1);
const HELD_BYTES: usize = 1 << 16;

impl Output for Together {
    fn line(&self, line: &str) {
        let mut lines = self.lines.borrow_mut();
        lines.push_str(line);
        lines.push('\n');
        let much = lines.len() >= HELD_BYTES;
        drop(lines);
        let now = Instant::now();
        let since = self.since.get().unwrap_or(now);
        self.since.set(Some(since));
        if much || now - since >= HELD {
            self.flush();
        }
    }

    fn diagnostic(&self, text: &str) {
        self.flush();
        Stdio.diagnostic(text);
    }

    fn flush(&self) {
        self.since.set(None);
        let lines = self.lines.take();
        if !lines.is_empty() {
            print!("{lines}");
            let _ = io::stdout().flush();
        }
    }
}

impl Drop for Together {
    fn drop(&mut self) {
        self.flush();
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
/// the run waits; or, on a thread of their own (`queue`), offered whenever a task receives
/// on their channel (`--inputs eager`); and the host of the module `host` (`crate::host`).
pub struct Feed<'a> {
    pub lines: Input<'a>,
    pub json: bool,
    /// Standard input read on a thread of its own, and the network of the host, so that eager
    /// inputs, the host and a request to end the run do not wait for a line.
    pub queue: Option<Arc<Arrivals>>,
    pub eager: bool,
    pub host: Option<Served>,
}

impl<'a> Feed<'a> {
    /// Lines of text, read when the run waits.
    pub fn lines(lines: Input<'a>) -> Feed<'a> {
        Feed { lines, json: false, queue: None, eager: false, host: None }
    }
}

/// How long the host of a run waits for an event or a line of input before it looks whether
/// the run is to end ([`end_on_request`]).
const LOOK: Duration = Duration::from_millis(100);

/// How long a run that is to end may take to stop, before the process ends without it.
const GRACE: Duration = Duration::from_secs(5);

/// Set once a run that was to end has stopped and shown its last events: what is left are
/// its reports, which may take their time.
static STOPPED: AtomicBool = AtomicBool::new(false);

/// From now on SIGTERM and Ctrl-C end the run rather than the process (specification §5,
/// X4): the run stops at its next safe points, prints what it had shown, says where it
/// stood, and gives its counters and its record; the status is 4. A run may be unable to
/// stop: its output goes to a reader that does not read, or a worker is inside a long
/// evaluation. Whoever asked must not wait for that, so after [`GRACE`] the process ends
/// with the same status and says that the reports are missing.
pub fn end_on_request() {
    streamlog_signal::listen();
    std::thread::spawn(|| {
        let by = loop {
            match streamlog_signal::asked() {
                Some(by) => break by,
                None => std::thread::sleep(LOOK),
            }
        };
        std::thread::sleep(GRACE);
        if STOPPED.load(Ordering::SeqCst) {
            return;
        }
        // Standard error may have the same reader: the message has a moment, the end does
        // not wait for it.
        std::thread::spawn(move || {
            let _ = writeln!(
                io::stderr(),
                "streamlog: terminated by {by}; the run did not stop within {} s: its last outputs, counters and record are missing",
                GRACE.as_secs()
            );
        });
        std::thread::sleep(LOOK);
        std::process::exit(TERMINATED.into());
    });
}

/// The exit status of a run that was ended from outside (X4).
const TERMINATED: u8 = 4;

/// Whether an event belongs to the talk of a program with the module `host`.
pub fn is_talk(label: &Label) -> bool {
    match label {
        Label::Out(c, _) => *c == crate::host::out_channel(),
        Label::In(c, _) => *c == crate::host::in_channel(),
        _ => false,
    }
}

/// The output of a run of the reference machine with a host: a value sent on `host_out` is a request
/// for the host, and is not printed (with `--trace` it is, as an event, unless the host is that of a
/// test).
pub struct HostOut<'h> {
    pub prog: &'h Program,
    pub host: Option<&'h RefCell<Box<dyn Server>>>,
    /// The host is that of a test, whose talk is no part of the trace.
    pub test: bool,
    pub inner: &'h dyn Output,
    pub trace: bool,
}

impl Output for HostOut<'_> {
    fn line(&self, line: &str) {
        self.inner.line(line);
    }

    fn diagnostic(&self, text: &str) {
        self.inner.diagnostic(text);
    }

    fn flush(&self) {
        self.inner.flush();
    }

    fn event(&self, label: &Label) {
        if !(is_talk(label) && self.test) {
            self.inner.event(label);
        }
    }

    fn send(&self, label: &Label) {
        match (self.host, label) {
            (Some(host), Label::Out(c, v)) if *c == crate::host::out_channel() => {
                if let Some(note) = host.borrow_mut().request(self.prog, v) {
                    self.inner.diagnostic(&told(&note));
                }
                if self.trace {
                    self.event(label);
                }
            }
            _ => self.inner.send(label),
        }
    }
}

/// The environment of a run: input lines and the host's replies (the reference machine
/// reads them through [`Environment`], the runtime's loop through `next_input` and
/// `ready_input`).
pub struct Lines<'a> {
    pub prog: &'a Program,
    pub lines: Input<'a>,
    pub out: &'a dyn Output,
    /// `--io json`: each line is `{"channel": "c", "value": v}`.
    pub json: bool,
    /// Standard input read on a thread of its own, and the network, if they are.
    pub queue: Option<Arc<Arrivals>>,
    /// Inputs read and not yet taken, oldest first.
    pub pending: VecDeque<(Symbol, Term)>,
    /// `--inputs eager`: inputs offered while the run goes on.
    pub eager: bool,
    pub host: Option<&'a RefCell<Box<dyn Server>>>,
    /// The channels on which a task may ever receive: asked only with a host or eager inputs,
    /// where an input can wait for its receiver.
    pub receivable: BTreeSet<Symbol>,
}

impl<'a> Lines<'a> {
    pub fn new(
        prog: &'a Program,
        feed: Feed<'a>,
        out: &'a dyn Output,
        host: Option<&'a RefCell<Box<dyn Server>>>,
    ) -> Lines<'a> {
        Lines {
            prog,
            lines: feed.lines,
            out,
            json: feed.json,
            queue: feed.queue,
            pending: VecDeque::new(),
            eager: feed.eager,
            host,
            receivable: prog.receivable(),
        }
    }

    /// Whether inputs are offered while the run goes on (`--inputs eager`).
    pub fn is_eager(&self) -> bool {
        self.eager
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

impl Lines<'_> {
    /// The next line: waiting for it, at most `limit` if one is given, or not at all if
    /// `limit` is zero.
    fn next_line(&mut self, limit: Option<std::time::Duration>) -> Next {
        match &self.queue {
            None => {
                self.out.flush();
                match self.lines.next() {
                    Some(line) => Next::Line(Ok(line)),
                    None => Next::End,
                }
            }
            Some(arrivals) => match arrivals.next_line(Duration::ZERO) {
                Next::NotYet => {
                    self.out.flush();
                    arrivals.next_line(limit.unwrap_or(LOOK).min(LOOK))
                }
                next => next,
            },
        }
    }

    /// Waits for the host to have something: a timer is due after `due`, and the network may
    /// bring something at any time.
    fn wait_for_host(&self, due: Option<Duration>) {
        self.out.flush();
        if self.host.is_some_and(|h| h.borrow_mut().wait(self.prog)) {
            return;
        }
        let limit = due.map_or(LOOK, |d| d.min(LOOK));
        match &self.queue {
            Some(arrivals) => arrivals.wait_for_news(limit),
            None => std::thread::sleep(limit),
        }
    }

    /// A line as an input: `None` for a blank line or a comment, and for a line that is no
    /// input of the program, which is reported.
    fn parse(&self, line: &Line) -> Option<(Symbol, Term)> {
        let line = match line {
            Ok(line) => line,
            Err(why) => {
                self.out.diagnostic(&format!("streamlog: input ignored: {why}\n"));
                return None;
            }
        };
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

    /// A reply of the host that is ready, if a task receives on `host_in`.
    fn host_reply(&self, receiving: &[Symbol]) -> Option<(Symbol, Term)> {
        let host = self.host?;
        let channel = crate::host::in_channel();
        if !receiving.contains(&channel) {
            return None;
        }
        host.borrow_mut().take_ready(self.prog).map(|v| (channel, v))
    }

    /// Whether the host can still move the waiting run on: it has a reply or a timer to
    /// deliver, or waits for the network, and a task receives on `host_in`.
    fn host_will_reply(&self, receiving: &[Symbol]) -> bool {
        receiving.contains(&crate::host::in_channel()) && self.host.is_some_and(|h| h.borrow().busy())
    }

    /// The next input for a channel on which a task is receiving, when the run waits: a
    /// reply of the host, an input read before, or the next line, waiting for it no longer
    /// than until the next timer of the host is due. `None` at the end of the input, when
    /// the host has nothing more to deliver, and when the run is to end.
    ///
    /// Inputs keep their order. One for a channel on which no task receives now waits, and
    /// what comes after it waits behind it, as long as the host can move the program on: a
    /// timer that fires may bring it to the receive. Otherwise it can never be taken, and is
    /// reported and skipped; so is, at once, one for a channel on which no task ever receives,
    /// which would hold up the others for good.
    pub fn next_input(&mut self, receiving: &[Symbol]) -> Option<(Symbol, Term)> {
        loop {
            // The run is to end: it takes no further input.
            if streamlog_signal::asked().is_some() {
                return None;
            }
            if let Some(reply) = self.host_reply(receiving) {
                return Some(reply);
            }
            let due = self.host.and_then(|h| h.borrow().next_due());
            if let Some((c, _)) = self.pending.front() {
                if receiving.contains(c) {
                    return self.pending.pop_front();
                }
                if self.receivable.contains(c) && self.host_will_reply(receiving) {
                    self.wait_for_host(due);
                } else if let Some((c, v)) = self.pending.pop_front() {
                    self.ignored(&c, &v);
                }
                continue;
            }
            match self.next_line(due) {
                // To the top, where it is taken, waits or is reported.
                Next::Line(line) => self.pending.extend(self.parse(&line)),
                // A timer may be due, the network have brought something, or a request to end the
                // run have come: to the top.
                Next::NotYet => {}
                Next::End => {
                    // No more lines; the host may still have a timer to fire, or wait for the
                    // network.
                    if !self.host_will_reply(receiving) {
                        // End of input: the environment has gone, and the run is ended from
                        // outside.
                        return None;
                    }
                    self.wait_for_host(due);
                }
            }
        }
    }

    /// An input of [`Self::ready_input`] that no task took: the next one again.
    pub fn not_taken(&mut self, channel: Symbol, value: Term) {
        self.pending.push_front((channel, value));
    }

    /// `--inputs eager`: a reply of the host that is ready, or the oldest input read so far,
    /// if a task receives on its channel; it does not wait. Inputs keep their order: a later
    /// one waits behind it.
    pub fn ready_input(&mut self, receiving: &[Symbol]) -> Option<(Symbol, Term)> {
        if !self.eager {
            return None;
        }
        if let Some(reply) = self.host_reply(receiving) {
            return Some(reply);
        }
        while let Next::Line(line) = self.next_line(Some(std::time::Duration::ZERO)) {
            if let Some(input) = self.parse(&line) {
                self.pending.push_back(input);
            }
        }
        // One that no task ever takes would hold up the others for good.
        while let Some((c, v)) = self.pending.front() {
            if receiving.contains(c) {
                return self.pending.pop_front();
            }
            if self.receivable.contains(c) {
                break;
            }
            self.ignored(c, v);
            self.pending.pop_front();
        }
        None
    }
}

/// A report of `--inspect`: when, how many tasks there are, and the list of them.
fn inspection(started: std::time::Instant, list: &str) -> String {
    format!(
        "streamlog: inspect after {} ms: {} task(s)\n{list}",
        started.elapsed().as_millis(),
        list.lines().filter(|l| l.trim_start().starts_with("task ")).count()
    )
}

/// Whether the parallel runtime is quiescent now: no task can move, some task waits for an
/// input, and the run has neither halted nor been stopped. It stays so until an input is
/// offered, and every label it has shown is among its events by then.
fn still_quiescent(census: &streamlog_pim::Census) -> bool {
    census.active == 0 && census.parked > 0 && census.halted.is_none() && census.stopped.is_none()
}

/// An input line read as an input event `c?v`: `None` for a blank line or a comment, and
/// the reason if the line is not an input of the program.
pub fn input_line(prog: &Program, line: &str) -> Result<Option<(Symbol, Term)>, String> {
    let line = line.trim();
    if line.is_empty() || line.starts_with('%') {
        return Ok(None);
    }
    let Some((c, v)) = split_input(line) else {
        return Err("expected `c?v` or `c v`".into());
    };
    let c = Symbol::new(c);
    let Some(payload) = prog.ext_payload(&c) else {
        return Err(format!("`{c}` is not an environment channel"));
    };
    // R-IN: the environment may supply only values of the payload type (§3.2), read at that
    // type (§1.2): `4/2` is an input for a `rat` channel and not for an `int` one.
    let value = parse_written_value(prog, v).map_err(|d| d.within(line, v).to_string())?;
    if let Err(why) = Checker::new(prog).check(&Gamma::new(), &Delta::new(), &value, payload) {
        return Err(format!(
            "`{c}` carries {payload}, and `{v}` is not a value of that type (§1.2, §3.2): {why}"
        ));
    }
    Ok(Some((c, value.strip())))
}

/// The host of a run whose program includes the module `host`, if the run has one.
fn host_of(prog: &Program, input: &Feed<'_>) -> Option<Box<dyn Server>> {
    input.host.clone()?.server(prog, input.queue.clone().unwrap_or_default())
}

/// Whether the host of a run is that of a test.
fn is_test(input: &Feed<'_>) -> bool {
    input.host.as_ref().is_some_and(Served::is_test)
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
    // The module `host`: its requests go to the host, its replies come as inputs.
    let host = host_of(prog, &input).map(RefCell::new);
    let test = is_test(&input);
    let with_host = HostOut { prog, host: host.as_ref(), test, inner: out, trace: options.trace };
    let out: &dyn Output = &with_host;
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
    let mut env = Lines::new(prog, input, out, host.as_ref());
    let result = run(&machine, &mut state, &options.schedule, &mut env, options.max_steps, &mut observe);
    if options.steps {
        // The step that ends a run too deep or out of memory is taken but not observed.
        let taken = taken + usize::from(matches!(result, Ok((_, End::Deep | End::Memory))));
        out.diagnostic(&format!("streamlog: {taken} steps\n"));
    }
    match result {
        Err(why) => {
            out.diagnostic(&format!("streamlog: internal error: {why}\n{}", crate::please_report()));
            EX_INTERNAL
        }
        Ok((_, End::Halted(outcome))) => {
            if trace {
                out.event(&Label::Halt(outcome));
            }
            match (outcome, errors) {
                (streamlog_core::Outcome::Completed, false) => 0,
                (streamlog_core::Outcome::Completed, true) => {
                    out.diagnostic("streamlog: completed with errors\n");
                    1
                }
                (streamlog_core::Outcome::Deadlocked, _) => {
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
    /// `--record <file>`: where the record of the run goes (`crate::replay`).
    pub record: Option<String>,
    /// `--inspect <ms>`: every so many milliseconds the run pauses at its next safe points,
    /// its tasks go to standard error, and it goes on (W4, the inspector).
    pub inspect: Option<u64>,
}

/// The program compiled for a run, with the device's engine. On failure the diagnostic has been
/// printed, and this is the exit status.
fn compiled(program: &Hosted, options: &PimOptions, out: &dyn Output) -> Result<Compiled, u8> {
    let refused = |why: Error| {
        out.diagnostic(&format!("streamlog: {why}\n"));
        if matches!(why, Error::NoDevice(_)) { EX_UNAVAILABLE } else { EX_INTERNAL }
    };
    let Some(root) = &options.bulk_report else {
        return inside::compiled(program, options.device.as_deref()).map_err(refused);
    };
    // The report of the evaluation at load: on the device asked for, else on every core, as the load
    // does without one.
    let prog = inside::program(program);
    let device = options.device.as_deref().unwrap_or("cores");
    let unusable = |why| refused(Error::NoDevice(format!("the device `{device}` cannot be used: {why}")));
    streamlog_devices::usable(device).map_err(unusable)?;
    let shown = Mutex::new(None);
    let loaded = streamlog_core::deep(|| {
        streamlog_pim::load_with(prog, &|_| {
            let (rules, origins) = streamlog_pim::tabled::rules_with_origins(prog)?;
            let evaluation = streamlog_devices::extensions(device, &rules)?;
            let report = crate::plan::report(prog, root, &rules, &origins, &evaluation, device);
            *shown.lock().unwrap_or_else(PoisonError::into_inner) = Some(report);
            Ok(evaluation)
        })
    });
    if let Some(text) = shown.into_inner().unwrap_or_else(PoisonError::into_inner) {
        out.diagnostic(&format!(
            "bulk report: ext(p) of the GPU-eligible predicates, computed at load\n{text}"
        ));
    }
    let code = match loaded {
        Ok(code) => code,
        // As a run without the report: what the device cannot do, such as numbers beyond 32 bits, is done on the CPU.
        Err(why) => {
            out.diagnostic(&format!(
                "bulk report: the device `{device}` did not compute the extensions ({why}); they were computed on the CPU, which has no rounds to show\n"
            ));
            let compiled = inside::compiled(program, options.device.as_deref()).map_err(refused)?;
            return Ok(Compiled { note: None, ..compiled });
        }
    };
    // Without a device it is `cores`, by the engine that the runtime takes by itself.
    let engine = match options.device {
        None => code.default_engine(),
        Some(_) => {
            streamlog_devices::engine(device, &code.extensions(), code.instances()).map_err(unusable)?
        }
    };
    Ok(Compiled { code, engine, note: None })
}

/// How long a run with `--inputs eager` may be silent before the next line is looked for.
const EAGER: Duration = Duration::from_millis(2);

/// The input lines of a run of the parallel runtime, offered as [`Lines`] says.
struct Offers<'r, 'a> {
    run: &'r Run,
    lines: Lines<'a>,
    /// Nothing moves, and the run has said so: the next input is wanted.
    waiting: bool,
}

/// What came of looking for an input.
enum Offered {
    /// A task took one, or there may be one later: on with the run.
    On,
    /// None can come any more, and nothing but an input moves the run on.
    End,
}

impl Offers<'_, '_> {
    /// Offers the first of the pending inputs, whose channel is receiving. It is kept if its task was
    /// removed with its group since.
    fn offer(&mut self) {
        let Some((c, v)) = self.lines.pending.pop_front() else { return };
        match self.run.offer(c.as_str(), inside::value(v.clone())) {
            Ok(()) => {}
            Err(Error::NotReceiving(_)) => self.lines.not_taken(c, v),
            Err(why) => self.lines.out.diagnostic(&format!("streamlog: input ignored: {why}\n")),
        }
        self.waiting = false;
    }

    /// `--inputs eager`: every input that a task can take now is offered now (§3.2, item 2), in the
    /// order of the lines.
    fn ready(&mut self) {
        while let Some((c, v)) = self.lines.ready_input(&symbols(self.run)) {
            self.lines.not_taken(c, v);
            let before = self.lines.pending.len();
            self.offer();
            if self.lines.pending.len() == before {
                break;
            }
        }
    }

    /// The run waits: offers the next input, waiting for its line, but no longer than until the
    /// services of the module `host` have something ([`Arrivals::poke`]) or [`LOOK`] is over.
    ///
    /// Inputs keep their order. One for a channel on which no task receives now waits, and what comes
    /// after it waits behind it, as long as the host can move the program on. Otherwise it can never
    /// be taken, and is reported and skipped; so is, at once, one for a channel on which no task ever
    /// receives.
    fn next(&mut self) -> Offered {
        loop {
            let Some((c, _)) = self.lines.pending.front() else {
                match self.lines.next_line(None) {
                    Next::Line(line) => {
                        self.lines.pending.extend(self.lines.parse(&line));
                        continue;
                    }
                    Next::NotYet => return Offered::On,
                    Next::End if self.run.is_served() => {
                        // Only the host can move it on, and the run waits for that.
                        self.waiting = false;
                        return Offered::On;
                    }
                    Next::End => return Offered::End,
                }
            };
            if symbols(self.run).contains(c) {
                self.offer();
                return Offered::On;
            }
            if self.lines.receivable.contains(c) && self.run.is_served() {
                self.waiting = false;
                return Offered::On;
            }
            if let Some((c, v)) = self.lines.pending.pop_front() {
                self.lines.ignored(&c, &v);
            }
        }
    }
}

/// The channels on which a task of the run is receiving.
fn symbols(run: &Run) -> Vec<Symbol> {
    run.receiving().iter().map(|c| Symbol::new(c.as_str())).collect()
}

/// A run on PIM, the parallel runtime, of a checked and elaborated program. Returns the
/// exit status. It is a host like any other (`streamlog_host`); what goes beyond the interface for
/// hosts (`inside`) are the reports on standard error.
pub fn parallel(program: &Hosted, options: &PimOptions, input: Feed<'_>, out: &dyn Output) -> u8 {
    let prog = inside::program(program);
    // A device that was asked for and cannot be used ends the run before it starts. A
    // device that fails later is made up for on the CPU, with a diagnostic: when it
    // computes the extensions here, and for a batch it fails on during the run.
    let compiled = match compiled(program, options, out) {
        Ok(compiled) => compiled,
        Err(status) => return status,
    };
    // The engines that compute relation instances: the device's, and the CPU's, which
    // stands in for a device on a batch it fails.
    let engines = [compiled.engine.clone(), compiled.code.stand_in()];
    let device = options.device.as_deref().unwrap_or("cores");
    let trace = options.trace;
    let mut how = Options::new();
    // The output of a long run is printed as it comes; a program that writes faster than
    // that waits at its outputs rather than filling memory with them.
    let max_pending = inside::config(&mut how).max_pending;
    *inside::config(&mut how) = Config { max_pending, ..options.config.clone() };
    // A run is held only if it has a budget: the inspector gives it one without a limit.
    if options.inspect.is_some() && options.config.budget.is_none() {
        how = how.budget(u64::MAX);
    }
    if let Some(device) = &options.device {
        how = how.device(device);
    }
    let how = how.trace(trace).eager(input.eager);
    let test = is_test(&input);
    let arrivals = input.queue.clone().unwrap_or_default();
    // While this waits for a line of standard input, the host of the program may have something.
    let how = match (&input.host, &input.queue) {
        (Some(_), Some(queue)) => {
            let queue = queue.clone();
            how.on_event(move || queue.poke())
        }
        _ => how,
    };
    let server = host_of(prog, &input);
    let served = server.is_some();
    let run = inside::start(program, how, compiled, server, &arrivals);
    let machine = inside::machine(&run);
    let mut env = Offers { run: &run, lines: Lines::new(prog, input, out, None), waiting: false };
    let started = Instant::now();
    let every = options.inspect.map(Duration::from_millis);
    let mut next_look = every.map(|d| started + d);
    let mut holding = false;
    // Once the run was asked to end: by what.
    let mut ended: Option<&'static str> = None;
    let mut errors = false;
    // The loop ends the run in several ways; the counters are told after each.
    let status = loop {
        if ended.is_none() {
            if let Some(by) = streamlog_signal::asked() {
                // What the run had shown before it stopped is part of it; if it had halted, it has
                // its outcome.
                run.stop();
                (ended, env.waiting) = (Some(by), false);
            }
        }
        if env.waiting {
            // `--inspect`: a run that waits for an input stands still, so its tasks are told once,
            // when it has waited until the next look.
            if next_look.is_some_and(|at| Instant::now() >= at) {
                next_look = None;
                out.diagnostic(&inspection(started, &machine.task_list()));
            }
            if let Offered::End = env.next() {
                // The environment has gone, and the run is ended from outside.
                out.diagnostic(&format!(
                    "streamlog: terminated at the end of input; {}",
                    machine.interrupt()
                ));
                break TERMINATED;
            }
        } else if env.lines.is_eager() && ended.is_none() {
            env.ready();
        }
        // Nothing comes at the moment: what was held back is shown, before the wait. This looks for some
        // microseconds and does not sleep, since the shortest sleep under Windows is a tick of its clock,
        // up to 16 ms: lines would be shown that much later, and an eager input taken.
        if !env.waiting {
            machine.event_soon();
        }
        let mut event = run.next(Duration::ZERO);
        if event.is_none() && !env.waiting {
            out.flush();
            let look = next_look.filter(|_| !holding).map(|at| at.saturating_duration_since(Instant::now()));
            let wait = if env.lines.is_eager() { EAGER } else { LOOK };
            event = run.next(look.map_or(wait, |left| left.min(wait)));
        }
        if next_look.is_some_and(|at| Instant::now() >= at) && !holding && !env.waiting {
            // `--inspect`: the run is held at its next safe points. No such point comes while every
            // task waits: then it stands still.
            if still_quiescent(&machine.census()) {
                if event.is_none() {
                    next_look = None;
                    out.diagnostic(&inspection(started, &machine.task_list()));
                }
            } else {
                machine.hold();
                holding = true;
            }
        }
        let Some(event) = event else { continue };
        match &event {
            Event::Output(..) | Event::Input(..) | Event::Error(_) | Event::Caught(_) => {
                env.waiting = false;
                errors |= matches!(event, Event::Error(_));
                next_look = next_look.or(every.map(|d| Instant::now() + d));
                let label = inside::label(&event).expect("a step of the trace");
                // The talk with the module `host` comes with `--trace` only, and is no output.
                let talk = served && is_talk(&label);
                match &label {
                    _ if talk && test => {}
                    Label::Out(..) if !talk => out.send(&label),
                    Label::Err(_) | Label::Caught(_) if !trace => out.diagnostic(&format!("{label}\n")),
                    _ => out.event(&label),
                }
            }
            // Only the environment can move the program on.
            Event::Waiting => env.waiting = true,
            Event::Note(note) => out.diagnostic(&told(note)),
            Event::Halted(outcome) => {
                if trace {
                    out.event(&inside::label(&event).expect("a step of the trace"));
                }
                break match (outcome, errors) {
                    (Outcome::Completed, false) => 0,
                    (Outcome::Completed, true) => {
                        out.diagnostic("streamlog: completed with errors\n");
                        1
                    }
                    (Outcome::Deadlocked, _) => {
                        out.diagnostic(&format!("streamlog: {}", run.report()));
                        if errors { 3 } else { 2 }
                    }
                };
            }
            Event::Stopped(Stop::Asked) => {
                STOPPED.store(true, Ordering::SeqCst);
                let by = ended.unwrap_or("a request");
                out.diagnostic(&format!("streamlog: terminated by {by}; {}", machine.interrupt()));
                break TERMINATED;
            }
            Event::Stopped(Stop::Limit(why)) => {
                out.diagnostic(&format!("streamlog: resource stop: {why}; {}", machine.interrupt()));
                break 5;
            }
            Event::Stopped(why) => {
                let why = if let Stop::Fault(why) = why { why.clone() } else { format!("{why:?}") };
                out.diagnostic(&format!("streamlog: internal error: {why}\n{}", crate::please_report()));
                break EX_INTERNAL;
            }
            // `--inspect`: the run is held at its safe points; its tasks, and on it goes.
            Event::Paused if holding => {
                holding = false;
                out.diagnostic(&inspection(started, &machine.task_list()));
                run.resume(0);
                next_look = every.map(|d| Instant::now() + d);
            }
            // Only a run with a budget pauses (the workspace server's tests): it is not
            // concluded. `streamlog run` gives none.
            Event::Paused => {
                out.diagnostic(&format!(
                    "streamlog: the run spent its budget of transitions; {}",
                    machine.interrupt()
                ));
                break PAUSED;
            }
            // `Event` is open; this program is built with the crate that has them all.
            other => out.diagnostic(&format!("streamlog: {other:?}\n")),
        }
    };
    // What the run said last is shown now. What follows may take long, the end of its connections
    // most of all, and the other side of one may wait for these lines before it reads.
    out.flush();
    if let Some(counters) = machine.counters() {
        out.diagnostic(&counters_report(&counters));
        let computed = engines.iter().map(|e| e.instances_computed()).fold(Default::default(), |a, b| a + b);
        if computed != streamlog_delta::Computed::default() {
            out.diagnostic(&instances_report(&computed, device));
        }
        if let Some(plan) = options.device.as_deref().and_then(neural_engine_plan) {
            out.diagnostic(&format!("streamlog: {plan}\n"));
        }
    }
    if let Some(file) = &options.record {
        // A run ended while its tasks could move leaves no state in which the replay could
        // end: the entry `cut` says that the record is what there was of it.
        let cut = matches!(status, TERMINATED | 5) && !still_quiescent(&machine.census());
        let text = format!(
            "{}\n{}{}status {status}\n",
            crate::replay::HEADER,
            machine.record(),
            if cut { "cut\n" } else { "" }
        );
        if let Err(e) = std::fs::write(file, text) {
            out.diagnostic(&format!("streamlog: the record cannot be written to {file}: {e}\n"));
            return crate::write::EX_CANTCREAT as u8;
        }
    }
    if options.config.batches {
        let batches = machine.batches();
        out.diagnostic(&format!("streamlog: {} batch(es) of @gpu all requests\n", batches.len()));
        for line in batches {
            out.diagnostic(&format!("  {line}\n"));
        }
    }
    status
}

/// On `ane` or `xpu`, where Core ML planned the products of each size the Neural Engine was
/// given so far; `None` on another device or before any product.
pub fn neural_engine_plan(device: &str) -> Option<String> {
    let plan = streamlog_devices::ane_plan();
    if !matches!(device, "ane" | "xpu") || plan.is_empty() {
        return None;
    }
    let sizes = |on: bool| -> String {
        let sizes: Vec<String> = plan.iter().filter(|(_, e)| *e == on).map(|(m, _)| m.to_string()).collect();
        if sizes.is_empty() { "none".to_string() } else { sizes.join(", ") }
    };
    Some(format!(
        "Core ML's plan for the products: on the Neural Engine at sizes {}; elsewhere (not counted as the \
         Neural Engine's) at {}",
        sizes(true),
        sizes(false)
    ))
}

/// How the relation instances of a run were computed (`run --counters`), and on which device.
pub fn instances_report(c: &streamlog_delta::Computed, device: &str) -> String {
    format!(
        "streamlog: relation instances: {} computed on the device `{device}` ({} by the dense plan, {} {IN_PART}, {} {THROUGH}), {} {FOLLOWED}, {} on the CPU\n",
        c.on_device, c.dense, c.in_part, c.through, c.followed, c.on_cpu
    )
}

/// The counters of a run (`run --counters`), as standard error shows them: each table
/// sorted by count, the largest first.
pub fn counters_report(c: &streamlog_pim::counters::Counters) -> String {
    let mut out = format!(
        "streamlog: counters: {} transitions in {} turns; {} tasks ended; turns that ended waiting: {} in a wait queue, {} parked on an environment channel, {} at a bulk query\n",
        c.transitions, c.turns, c.ended, c.suspensions, c.parks, c.staged
    );
    for (what, table) in
        [("calls", &c.calls), ("spawns", &c.spawns), ("messages", &c.messages), ("outputs", &c.outputs)]
    {
        if table.is_empty() {
            continue;
        }
        let mut rows: Vec<(&Symbol, &u64)> = table.iter().collect();
        rows.sort_by(|a, b| b.1.cmp(a.1).then_with(|| a.0.cmp(b.0)));
        let rows: Vec<String> = rows.iter().map(|(k, n)| format!("{k} {n}")).collect();
        out.push_str(&format!("  {what}: {}\n", rows.join(", ")));
    }
    out
}

#[cfg(test)]
mod tests {
    use super::*;

    /// What a run did with its output: `true` for a line, `false` for a flush.
    #[derive(Default)]
    struct Order(RefCell<Vec<bool>>);

    impl Output for Order {
        fn line(&self, _: &str) {
            self.0.borrow_mut().push(true);
        }

        fn diagnostic(&self, text: &str) {
            panic!("{text}");
        }

        fn flush(&self) {
            self.0.borrow_mut().push(false);
        }
    }

    /// The host of a run may hold lines back until it is told that the run waits ([`Together`]). When
    /// the run is over it is told as well, before the connections are closed: whoever is at their
    /// other end may wait for these lines.
    #[test]
    fn nothing_is_held_back_when_a_run_ends() {
        let src = ":- ext out : ch(int).\n:- proc down(+int).\n\
                   down(N) :- out ! N, if N = 0 then true else down(N - 1).\nmain :- down(3).";
        let program = Hosted::from_text(src, streamlog_host::Syntax::Kl1).expect("the program is read");
        for run in 0..300 {
            let config = Config { workers: 1 + run % 3, ..Config::default() };
            let options = PimOptions {
                config,
                trace: false,
                device: None,
                bulk_report: None,
                record: None,
                inspect: None,
            };
            let out = Order::default();
            assert_eq!(parallel(&program, &options, Feed::lines(Box::new(std::iter::empty())), &out), 0);
            let order = out.0.take();
            assert_eq!(order.iter().filter(|line| **line).count(), 4);
            assert_eq!(order.last(), Some(&false), "run {run}: {order:?}");
        }
    }
}
