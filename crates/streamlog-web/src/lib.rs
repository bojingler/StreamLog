//! StreamLog in the browser: the front end, the checker and the reference machine, built
//! for WebAssembly so that a program can be checked and run without installing anything
//! (`web/`, README, *In the browser*).
//!
//! Three calls, each the counterpart of a command of the command line, with its text and
//! its exit status: [`check`] (`streamlog check`), [`run`] (`streamlog ref run`) and
//! [`explore`] (`streamlog ref explore`). The parallel runtime and the devices are not
//! part of it: they need threads and a GPU, which a page does not give. A program reads
//! the modules of the standard library, but no other file.
//!
//! The functions here are plain Rust and are tested on the host; `wasm.rs` makes them the
//! exports of the WebAssembly module.

use std::cell::RefCell;
use streamlog_check::{Checker, Delta, Gamma, elaborate};
use streamlog_core::{Label, Outcome, Program, Symbol, Term};
use streamlog_psi::{
    End, Environment, Exploration, Fired, Machine, Move, Schedule, State, deadlock_report, every_run,
    interruption_report, validate,
};
use streamlog_syntax::{Diag, Syntax, excerpt, load_in, parse_written_value};

#[cfg(target_arch = "wasm32")]
mod wasm;

/// What a call shows: its text, and the exit status the same command of the command line
/// would end with (docs/syntax.md, *Exit statuses*).
#[derive(Clone, PartialEq, Eq, Debug)]
pub struct Report {
    pub status: u8,
    pub text: String,
}

/// The program was rejected.
const EX_DATAERR: u8 = 65;
/// Something went wrong inside.
const EX_INTERNAL: u8 = 70;

/// The name a message gives the program, by its syntax.
fn name(syntax: Syntax) -> &'static str {
    match syntax {
        Syntax::Formal => "program.sl",
        Syntax::Kl1 => "program.kl1",
    }
}

/// A message about the program, with the line of the source and a mark under the column
/// when it names one (docs/syntax.md, *Diagnostics*).
fn located(
    out: &mut String,
    src: &str,
    file: Option<&str>,
    line: Option<u32>,
    col: Option<u32>,
    text: &str,
    root: &str,
) {
    let file = file.filter(|f| !f.is_empty()).unwrap_or(root);
    match (line, col) {
        (Some(l), Some(c)) => {
            out.push_str(&format!("{file}:{l}:{c}: {text}\n"));
            if file == root {
                if let Some(ex) = excerpt(src, l, c) {
                    out.push_str(&ex);
                    out.push('\n');
                }
            }
        }
        _ => out.push_str(&format!("{file}: {text}\n")),
    }
}

fn diag(out: &mut String, src: &str, d: &Diag, root: &str) {
    let (line, col) = d.pos.map_or((None, None), |p| (Some(p.line), Some(p.col)));
    located(out, src, d.file.as_deref(), line, col, &d.msg, root);
}

/// Reads, checks and elaborates a program: the program and its warnings, or the report of
/// its rejection.
fn load(src: &str, syntax: Syntax) -> Result<(Program, String), Report> {
    let root = name(syntax);
    let (mut prog, warnings) = load_in(src, syntax, None).map_err(|ds| {
        let mut text = String::new();
        for d in &ds {
            diag(&mut text, src, d, root);
        }
        Report { status: EX_DATAERR, text }
    })?;
    let mut shown = String::new();
    for w in &warnings {
        diag(&mut shown, src, &Diag { msg: format!("warning: {}", w.msg), ..w.clone() }, root);
    }
    let sources = prog.sources.clone();
    if let Err(errors) = elaborate(&mut prog) {
        let mut text = shown;
        for e in &errors {
            let spot = sources.spot_at(&e.place, e.at.as_ref());
            let file = spot.map(|s| s.file.as_str()).or_else(|| sources.file_of(&e.place));
            located(&mut text, src, file, spot.map(|s| s.line), spot.map(|s| s.col), &e.to_string(), root);
        }
        return Err(Report { status: EX_DATAERR, text });
    }
    Ok((prog, shown))
}

/// `streamlog check`: the warnings, and that the program is well-formed and well-typed, or
/// the reasons for the rejection.
pub fn check(src: &str, syntax: Syntax) -> Report {
    match load(src, syntax) {
        Ok((_, warnings)) => {
            Report { status: 0, text: format!("{warnings}{}: well-formed and well-typed\n", name(syntax)) }
        }
        Err(report) => report,
    }
}

/// An input line read as an input event `c?v` (`streamlog run`'s line protocol): `None`
/// for a blank line or a comment, and the reason if the line is not an input.
fn input_line(prog: &Program, line: &str) -> Result<Option<(Symbol, Term)>, String> {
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
    let value = parse_written_value(prog, v.trim()).map_err(|d| d.to_string())?;
    if let Err(why) = Checker::new(prog).check(&Gamma::new(), &Delta::new(), &value, payload) {
        return Err(format!(
            "`{c}` carries {payload}, and `{}` is not a value of that type (§1.2, §3.2): {why}",
            v.trim()
        ));
    }
    Ok(Some((c, value.strip())))
}

/// The environment of a run: the input lines, read whenever the run waits.
struct Lines<'a> {
    prog: &'a Program,
    lines: std::vec::IntoIter<String>,
    notes: &'a RefCell<String>,
}

impl Environment for Lines<'_> {
    fn input(&mut self, receiving: &[Symbol]) -> Option<(Symbol, Term)> {
        loop {
            let line = self.lines.next()?;
            match input_line(self.prog, &line) {
                Ok(None) => continue,
                Ok(Some((c, _))) if !receiving.contains(&c) => self.notes.borrow_mut().push_str(&format!(
                    "streamlog: input `{}` ignored: no task is receiving on `{c}`\n",
                    line.trim()
                )),
                Ok(Some(input)) => return Some(input),
                Err(why) => self
                    .notes
                    .borrow_mut()
                    .push_str(&format!("streamlog: input `{}` ignored: {why}\n", line.trim())),
            }
        }
    }
}

/// How [`run`] runs a program.
#[derive(Clone, Debug)]
pub struct RunOptions {
    /// Round robin (`None`), or random with this seed.
    pub seed: Option<u64>,
    /// Show the input events and the outcome too (`--trace`).
    pub trace: bool,
    /// The most transitions; a run that takes more ends with status 5.
    pub max_steps: usize,
    /// Check the typing of every state (§4.1), as `ref run` does.
    pub validating: bool,
}

impl Default for RunOptions {
    fn default() -> RunOptions {
        RunOptions { seed: None, trace: false, max_steps: 1_000_000, validating: true }
    }
}

/// `streamlog ref run`: a run on the reference machine, with `input` as its input lines.
pub fn run(src: &str, syntax: Syntax, input: &str, options: &RunOptions) -> Report {
    let (prog, warnings) = match load(src, syntax) {
        Ok(loaded) => loaded,
        Err(report) => return report,
    };
    let machine = match Machine::new(&prog) {
        Ok(machine) => machine,
        Err(why) => return Report { status: EX_INTERNAL, text: format!("streamlog: {why}\n") },
    };
    let text = RefCell::new(warnings);
    let mut state = machine.initial();
    let mut errors = false;
    let mut observe = |s: &State, fired: &Fired| -> Result<(), String> {
        match &fired.label {
            Label::Out(..) => text.borrow_mut().push_str(&format!("{}\n", fired.label)),
            Label::Err(_) => {
                errors = true;
                text.borrow_mut().push_str(&format!("{}\n", fired.label));
            }
            // A failure that a group caught (v0.13): shown, and not an error of the run.
            Label::Caught(_) => text.borrow_mut().push_str(&format!("{}\n", fired.label)),
            Label::In(..) if options.trace => text.borrow_mut().push_str(&format!("{}\n", fired.label)),
            _ => {}
        }
        if options.validating {
            validate(&machine, s).map_err(|why| {
                format!("configuration typing fails after {:?} of task {}: {why}", fired.rule, fired.actor)
            })?;
        }
        Ok(())
    };
    let lines: Vec<String> = input.lines().map(str::to_string).collect();
    let mut env = Lines { prog: &prog, lines: lines.into_iter(), notes: &text };
    let schedule = match options.seed {
        Some(seed) => Schedule::Random(seed),
        None => Schedule::RoundRobin,
    };
    let result =
        streamlog_psi::run(&machine, &mut state, &schedule, &mut env, options.max_steps, &mut observe);
    let status = match result {
        Err(why) => {
            text.borrow_mut().push_str(&format!("streamlog: internal error: {why}\n"));
            EX_INTERNAL
        }
        Ok((_, End::Halted(outcome))) => {
            if options.trace {
                text.borrow_mut().push_str(&format!("{}\n", Label::Halt(outcome)));
            }
            match (outcome, errors) {
                (Outcome::Completed, false) => 0,
                (Outcome::Completed, true) => {
                    text.borrow_mut().push_str("streamlog: completed with errors\n");
                    1
                }
                (Outcome::Deadlocked, _) => {
                    text.borrow_mut().push_str(&format!("streamlog: {}", deadlock_report(&state)));
                    if errors { 3 } else { 2 }
                }
            }
        }
        Ok((_, End::Waiting)) => {
            let report = interruption_report(&machine, &state, errors);
            text.borrow_mut().push_str(&format!("streamlog: terminated at the end of input; {report}"));
            4
        }
        Ok((_, End::Budget)) => {
            let report = interruption_report(&machine, &state, errors);
            text.borrow_mut().push_str(&format!(
                "streamlog: resource stop: the limit of {} steps was reached; {report}",
                options.max_steps
            ));
            5
        }
        Ok((_, End::Deep | End::Memory)) => {
            let report = interruption_report(&machine, &state, errors);
            text.borrow_mut().push_str(&format!("streamlog: resource stop; {report}"));
            5
        }
    };
    Report { status, text: text.into_inner() }
}

fn show(trace: &[Label]) -> String {
    if trace.is_empty() {
        return "(no event)".into();
    }
    trace.iter().map(Label::to_string).collect::<Vec<_>>().join(" ")
}

fn schedule(out: &mut String, moves: &[Move]) {
    const SHOWN: usize = 200;
    for (i, step) in moves.iter().take(SHOWN).enumerate() {
        out.push_str(&format!("    {:>4}. {step}\n", i + 1));
    }
    if moves.len() > SHOWN {
        out.push_str(&format!("          … and {} more\n", moves.len() - SHOWN));
    }
}

/// `streamlog ref explore`: every interleaving of a small program on the reference machine,
/// the traces of its runs, a shortest schedule for each deadlock, and a fair run that never
/// ends if there is one; the input lines are offered to every interleaving.
pub fn explore(src: &str, syntax: Syntax, input: &str, max_states: usize) -> Report {
    let (prog, mut text) = match load(src, syntax) {
        Ok(loaded) => loaded,
        Err(report) => return report,
    };
    let mut inputs = Vec::new();
    for line in input.lines() {
        match input_line(&prog, line) {
            Ok(Some(i)) => inputs.push(i),
            Ok(None) => {}
            Err(why) => text.push_str(&format!("streamlog: input `{}` ignored: {why}\n", line.trim())),
        }
    }
    let machine = match Machine::new(&prog) {
        Ok(machine) => machine,
        Err(why) => return Report { status: EX_INTERNAL, text: format!("streamlog: {why}\n") },
    };
    let options = Exploration { max_states, keep: 100, validating: true, ..Exploration::default() };
    let runs = match every_run(&machine, machine.initial(), &inputs, &options) {
        Ok(runs) => runs,
        Err(why) => {
            return Report { status: EX_INTERNAL, text: format!("streamlog: internal error: {why}\n") };
        }
    };
    let c = runs.coverage;
    let root = name(syntax);
    match &runs.incomplete {
        None => text.push_str(&format!("{root}: every run explored: {} states, {} transitions\n", c.states, c.transitions)),
        Some(why) => text.push_str(&format!(
            "{root}: exploration incomplete: {why} ({} states, {} transitions); what follows was found and is real, but a list that says `none` is not concluded\n",
            c.states, c.transitions
        )),
    }
    let more = if runs.more { format!(" (the first {})", runs.traces.len()) } else { String::new() };
    text.push_str(&format!("traces of the runs that end{more}:\n"));
    for trace in &runs.traces {
        text.push_str(&format!("  {}\n", show(trace)));
    }
    let failing = runs.traces.iter().any(|trace| {
        trace.iter().any(|label| matches!(label, Label::Err(_) | Label::Halt(Outcome::Deadlocked)))
    });
    if runs.deadlocks.is_empty() {
        text.push_str("deadlocks: none\n");
    } else {
        text.push_str("deadlocks, each with a shortest schedule:\n");
        for (trace, moves) in &runs.deadlocks {
            text.push_str(&format!("  {}\n", show(trace)));
            schedule(&mut text, moves);
        }
    }
    match &runs.endless {
        None => text.push_str("runs that never end: none\n"),
        Some(endless) => {
            text.push_str(
                "runs that never end: some; a fair one (§3.7), as a schedule into a cycle and the cycle:\n",
            );
            schedule(&mut text, &endless.into);
            text.push_str(
                "  then, repeated without end (each time back in the same state up to a renaming):\n",
            );
            schedule(&mut text, &endless.cycle);
        }
    }
    let status = if runs.incomplete.is_some() {
        5
    } else if failing || !runs.deadlocks.is_empty() || runs.endless.is_some() {
        1
    } else {
        0
    };
    Report { status, text }
}

#[cfg(test)]
mod tests {
    use super::*;

    const HELLO: &str = "ext out : ch(int)\nmain = out⟨1⟩ . out⟨1 + 1⟩ . 0\n";

    #[test]
    fn a_program_is_checked_and_run_as_the_command_line_does() {
        assert_eq!(
            check(HELLO, Syntax::Formal),
            Report { status: 0, text: "program.sl: well-formed and well-typed\n".into() }
        );
        let r = run(HELLO, Syntax::Formal, "", &RunOptions { trace: true, ..RunOptions::default() });
        assert_eq!((r.status, r.text.as_str()), (0, "out!1\nout!2\n✓\n"));
    }

    #[test]
    fn a_rejection_shows_the_line_and_the_column() {
        let src = ":- ext out : ch(int).\n:- proc p(+int).\np(N) :- out ! N, out ! Y.\nmain :- p(1).\n";
        let r = check(src, Syntax::Kl1);
        assert_eq!(r.status, 65, "{}", r.text);
        assert!(
            r.text.contains("program.kl1:3:18: clause of p: the message `Y` is not known to be ground"),
            "{}",
            r.text
        );
        assert!(r.text.contains("  3 | p(N) :- out ! N, out ! Y."), "{}", r.text);
    }

    #[test]
    fn inputs_deadlocks_and_every_interleaving() {
        let echo = "ext inp : ch(int), out : ch(int)\nmain = inp(x) . out⟨x⟩ . 0\n";
        let r = run(echo, Syntax::Formal, "inp?7\n", &RunOptions::default());
        assert_eq!((r.status, r.text.as_str()), (0, "out!7\n"));
        let r = run(echo, Syntax::Formal, "", &RunOptions::default());
        assert_eq!(r.status, 4, "{}", r.text);
        let stuck = "ext out : ch(int)\nmain = (νc:int, 1) c(x) . out⟨x⟩ . 0\n";
        let r = run(stuck, Syntax::Formal, "", &RunOptions::default());
        assert_eq!(r.status, 2, "{}", r.text);
        assert!(r.text.contains("deadlock"), "{}", r.text);
        let race = "ext out : ch(int)\nmain = out⟨1⟩ . 0 | out⟨2⟩ . 0\n";
        let r = explore(race, Syntax::Formal, "", 10_000);
        assert_eq!(r.status, 0, "{}", r.text);
        assert!(r.text.contains("  out!1 out!2 ✓\n") && r.text.contains("  out!2 out!1 ✓\n"), "{}", r.text);
    }

    #[test]
    fn the_standard_library_is_there() {
        let src = ":- include(listkit).\n:- ext out : ch(int).\nmain :- once listkit::sum([1, 2, 3], S), out ! S.\n";
        let r = run(src, Syntax::Kl1, "", &RunOptions::default());
        assert_eq!((r.status, r.text.as_str()), (0, "out!6\n"));
    }
}
