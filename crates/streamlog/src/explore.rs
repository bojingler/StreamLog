//! `streamlog ref explore`: every interleaving of a small program on the reference
//! machine, with the traces of all its runs, a shortest schedule for each deadlock, and
//! whether some run never ends.
//!
//! Inputs come from standard input, one per line as for `run`, unless it is a terminal:
//! each run reads the next line whenever it is waiting, so the same lines are offered to
//! every interleaving. The status is 0 if every run ends with `✓` or waits at the end of
//! the input, without an `err`; 1 if some run deadlocks, emits an `err` or never ends; 5
//! if the program has more states than `--max-states`.

use crate::runs::input_line;
use crate::{EX_INTERNAL, load_program};
use std::io::{BufRead, IsTerminal};
use std::process::ExitCode;
use streamlog_core::{Label, Outcome};
use streamlog_psi::{Machine, Move, every_run};

pub struct Options {
    pub max_states: usize,
    /// How many traces are printed at most.
    pub traces: usize,
    pub validating: bool,
}

impl Default for Options {
    fn default() -> Options {
        Options { max_states: 1_000_000, traces: 100, validating: true }
    }
}

/// The moves of a schedule, numbered; a long one is cut.
fn print_schedule(moves: &[Move]) {
    const SHOWN: usize = 200;
    for (i, step) in moves.iter().take(SHOWN).enumerate() {
        println!("    {:>4}. {step}", i + 1);
    }
    if moves.len() > SHOWN {
        println!("          … and {} more", moves.len() - SHOWN);
    }
}

fn show(trace: &[Label]) -> String {
    if trace.is_empty() {
        return "(no event)".into();
    }
    trace.iter().map(Label::to_string).collect::<Vec<_>>().join(" ")
}

pub fn explore(path: &str, options: &Options) -> ExitCode {
    let prog = match load_program(path) {
        Ok(prog) => prog,
        Err(code) => return code,
    };
    let mut inputs = Vec::new();
    let stdin = std::io::stdin();
    if !stdin.is_terminal() {
        for line in stdin.lock().lines().map_while(Result::ok) {
            match input_line(&prog, &line) {
                Ok(Some(input)) => inputs.push(input),
                Ok(None) => {}
                Err(why) => eprintln!("streamlog: input `{}` ignored: {why}", line.trim()),
            }
        }
    }
    let machine = match Machine::new(&prog) {
        Ok(machine) => machine,
        Err(why) => {
            eprintln!("streamlog: {why}");
            return ExitCode::from(EX_INTERNAL);
        }
    };
    let runs = match every_run(
        &machine,
        machine.initial(),
        &inputs,
        options.max_states,
        options.traces,
        options.validating,
    ) {
        Ok(runs) => runs,
        Err(why) if why.contains("exceeds") || why.contains("memory") => {
            eprintln!("streamlog: resource stop: {why}");
            return ExitCode::from(5);
        }
        Err(why) => {
            eprintln!("streamlog: internal error: {why}");
            return ExitCode::from(EX_INTERNAL);
        }
    };
    let c = runs.coverage;
    println!("{path}: every run explored: {} states, {} transitions", c.states, c.transitions);
    let more = if runs.more { format!(" (the first {})", runs.traces.len()) } else { String::new() };
    println!("traces of the runs that end{more}:");
    for trace in &runs.traces {
        println!("  {}", show(trace));
    }
    let failing = runs.traces.iter().any(|trace| {
        trace.iter().any(|label| matches!(label, Label::Err(_) | Label::Halt(Outcome::Deadlocked)))
    });
    if runs.deadlocks.is_empty() {
        println!("deadlocks: none");
    } else {
        println!("deadlocks, each with a shortest schedule:");
        for (trace, moves) in &runs.deadlocks {
            println!("  {}", show(trace));
            print_schedule(moves);
        }
    }
    match &runs.endless {
        None => println!("runs that never end: none"),
        Some(moves) => {
            println!("runs that never end: some; a schedule into a cycle of states:");
            print_schedule(moves);
        }
    }
    ExitCode::from(if failing || !runs.deadlocks.is_empty() || runs.endless.is_some() { 1 } else { 0 })
}
