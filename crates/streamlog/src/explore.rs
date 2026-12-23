//! `streamlog ref explore`: every interleaving of a small program on the reference
//! machine, with the traces of all its runs, a shortest schedule for each deadlock, and a
//! fair run that never ends if there is one (§3.7), as a schedule into a cycle and the
//! cycle. States are taken up to renaming (`streamlog_psi::canon`).
//!
//! Inputs come from standard input, one per line as for `run`, unless it is a terminal or
//! no task of the program ever receives on an environment channel: each run reads the next
//! line whenever it is waiting, so the same lines are offered to every interleaving. They
//! are read to their end first, and a note says so if that takes longer than a moment. The status is 0 if every run ends with `✓` or waits at the end of
//! the input, without an `err`; 1 if some run deadlocks, emits an `err` or never ends; 5
//! if the exploration stopped at `--max-states` or filled the memory, after printing what
//! it found.

use crate::arrivals::lines_of;
use crate::runs::input_line;
use crate::{EX_INTERNAL, load_program};
use std::io::IsTerminal;
use std::process::ExitCode;
use streamlog_core::{Label, Outcome};
use streamlog_psi::{Exploration, Machine, Move, every_run};

/// How long `ref explore` reads its inputs before it says that it does.
const NOTE_AFTER: std::time::Duration = std::time::Duration::from_secs(1);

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
    if !stdin.is_terminal() && !prog.receivable().is_empty() {
        // All inputs are needed before the first run: say what the command waits for.
        let (_done, waiting) = std::sync::mpsc::channel::<()>();
        std::thread::spawn(move || {
            if waiting.recv_timeout(NOTE_AFTER) == Err(std::sync::mpsc::RecvTimeoutError::Timeout) {
                eprintln!(
                    "streamlog: reading the inputs from standard input until it ends; without inputs, run it with \
                     `< /dev/null`"
                );
            }
        });
        for line in lines_of(stdin.lock()) {
            let line = match line {
                Ok(line) => line,
                Err(why) => {
                    eprintln!("streamlog: input ignored: {why}");
                    continue;
                }
            };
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
    let exploration = Exploration {
        max_states: options.max_states,
        keep: options.traces,
        validating: options.validating,
        ..Exploration::default()
    };
    let runs = match every_run(&machine, machine.initial(), &inputs, &exploration) {
        Ok(runs) => runs,
        Err(why) => {
            eprintln!("streamlog: internal error: {why}");
            return ExitCode::from(EX_INTERNAL);
        }
    };
    let c = runs.coverage;
    match &runs.incomplete {
        None => println!("{path}: every run explored: {} states, {} transitions", c.states, c.transitions),
        Some(why) => println!(
            "{path}: exploration incomplete: {why} ({} states, {} transitions); what follows was found and is real, but \
             a list that says `none` is not concluded",
            c.states, c.transitions
        ),
    }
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
        Some(endless) => {
            println!(
                "runs that never end: some; a fair one (§3.7), as a schedule into a cycle and the cycle:"
            );
            print_schedule(&endless.into);
            println!("  then, repeated without end (each time back in the same state up to a renaming):");
            print_schedule(&endless.cycle);
        }
    }
    if runs.incomplete.is_some() {
        eprintln!("streamlog: resource stop: the exploration is incomplete (--max-states)");
        return ExitCode::from(5);
    }
    ExitCode::from(if failing || !runs.deadlocks.is_empty() || runs.endless.is_some() { 1 } else { 0 })
}
