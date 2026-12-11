//! `streamlog test`: programs held to what is written in them.
//!
//! A program file states in comment lines what must happen to it:
//!
//! - `% events: out!1 out!2 ✓`: an allowed trace, the lines that `--trace` prints, joined by
//!   spaces. Several such lines allow several traces.
//! - `% input: inp?5`: a line of standard input, in order.
//! - `% expect-error: <text>`: the program must be rejected, with a message that contains
//!   the text.
//! - `% max-steps: <n>`: the step limit of its runs on the reference machine.
//!
//! A file with `% events:` is run on the reference machine (round-robin, then `--runs`
//! random schedules) and on the parallel runtime (`--runs` times each with one worker, four
//! workers, four workers with turns of one transition, and the default). Every run must end
//! with the status of a run (0 to 4) and show one of the allowed traces. A file with none
//! of these lines is only checked.

use crate::runs::{self, Captured, PimOptions, RunOptions};
use crate::{EX_NOINPUT, EX_UNAVAILABLE};
use std::path::{Path, PathBuf};
use std::process::ExitCode;
use streamlog_check::elaborate;
use streamlog_core::Program;
use streamlog_pim::{Config, Policy};
use streamlog_psi::Schedule;
use streamlog_syntax::{Syntax, has_initial_process, load_in};

pub struct Options {
    pub paths: Vec<String>,
    /// How many times each configuration runs.
    pub runs: usize,
    /// The step limit of a reference run, unless the file sets one.
    pub max_steps: usize,
    /// The device of the batches of the runs on the parallel runtime.
    pub device: Option<String>,
    /// Whether the reference runs check configuration typing after every transition.
    pub validating: bool,
}

impl Default for Options {
    fn default() -> Options {
        Options { paths: Vec::new(), runs: 3, max_steps: 100_000, device: None, validating: true }
    }
}

/// The program files under a path: the path itself if it is a file, and the `.sl` and
/// `.kl1` files below it if it is a directory, in the order of their names.
fn collect(path: &Path, found: &mut Vec<PathBuf>) -> Result<(), String> {
    if path.is_dir() {
        let mut entries: Vec<PathBuf> = std::fs::read_dir(path)
            .map_err(|e| format!("{}: {e}", path.display()))?
            .filter_map(|entry| entry.ok().map(|entry| entry.path()))
            .collect();
        entries.sort();
        for entry in entries {
            if entry.is_dir() || entry.extension().is_some_and(|e| e == "sl" || e == "kl1") {
                collect(&entry, found)?;
            }
        }
        Ok(())
    } else if path.is_file() {
        found.push(path.to_path_buf());
        Ok(())
    } else {
        Err(format!("{}: no such file or directory", path.display()))
    }
}

/// The values of the lines `% key: value` of a file, in order.
fn directives(src: &str, key: &str) -> Vec<String> {
    let prefix = format!("% {key}:");
    src.lines().filter_map(|line| line.strip_prefix(&prefix).map(|rest| rest.trim().to_string())).collect()
}

/// A program read, elaborated and checked, or the messages that reject it. Its include
/// lines are relative to its file.
fn checked(name: &str, src: &str, syntax: Syntax) -> Result<Program, Vec<String>> {
    let (mut prog, _) = load_in(src, syntax, Some(Path::new(name)))
        .map_err(|diags| diags.iter().map(|d| d.located(name)).collect::<Vec<_>>())?;
    let sources = prog.sources.clone();
    elaborate(&mut prog).map_err(|errors| {
        errors
            .iter()
            .map(|e| format!("{}: {e}", sources.file_of(&e.place).unwrap_or(name)))
            .collect::<Vec<_>>()
    })?;
    Ok(prog)
}

pub fn test(options: &Options) -> ExitCode {
    let mut files = Vec::new();
    for path in &options.paths {
        if let Err(why) = collect(Path::new(path), &mut files) {
            eprintln!("streamlog: {why}");
            return ExitCode::from(EX_NOINPUT);
        }
    }
    if let Some(device) = &options.device {
        if let Err(why) = streamlog_devices::probe(device) {
            eprintln!("streamlog: the device `{device}` cannot be used: {why}");
            return ExitCode::from(EX_UNAVAILABLE);
        }
    }
    let (mut failed, mut skipped) = (0, 0);
    for file in &files {
        match one(file, options) {
            Some(true) => {}
            Some(false) => failed += 1,
            None => skipped += 1,
        }
    }
    let tested = files.len() - skipped;
    println!("{} of {tested} files passed", tested - failed);
    ExitCode::from(if failed == 0 { 0 } else { 1 })
}

/// Tests one file and says how it went: true if it passed, `None` if it is a file for others
/// to include, without an initial process, which is checked as part of the files that
/// include it.
fn one(file: &Path, options: &Options) -> Option<bool> {
    let name = file.display().to_string();
    let src = match std::fs::read_to_string(file) {
        Ok(src) => src,
        Err(e) => {
            println!("FAIL {name}: {e}");
            return Some(false);
        }
    };
    let syntax = Syntax::of_path(&name);
    if !has_initial_process(&src, syntax) {
        println!("skip {name} (no initial process: a file to include)");
        return None;
    }
    Some(judge(&name, &src, syntax, options))
}

/// Tests the program of one file.
fn judge(name: &str, src: &str, syntax: Syntax, options: &Options) -> bool {
    let expected_errors = directives(src, "expect-error");
    let prog = checked(name, src, syntax);
    if !expected_errors.is_empty() {
        return match prog {
            Ok(_) => {
                println!(
                    "FAIL {name}: accepted, but it must be rejected with `{}`",
                    expected_errors.join("`, `")
                );
                false
            }
            Err(messages) => {
                let missing: Vec<&String> = expected_errors
                    .iter()
                    .filter(|text| !messages.iter().any(|m| m.contains(text.as_str())))
                    .collect();
                if missing.is_empty() {
                    println!("ok   {name} (rejected as expected)");
                    true
                } else {
                    println!("FAIL {name}: rejected, but no message contains `{}`", missing[0]);
                    for m in &messages {
                        println!("  {m}");
                    }
                    false
                }
            }
        };
    }
    let prog = match prog {
        Ok(prog) => prog,
        Err(messages) => {
            println!("FAIL {name}: not accepted by `streamlog check`");
            for m in &messages {
                println!("  {m}");
            }
            return false;
        }
    };
    let allowed = directives(src, "events");
    if allowed.is_empty() {
        println!("ok   {name} (checked; it has no % events:)");
        return true;
    }
    let input = directives(src, "input");
    let max_steps = match directives(src, "max-steps").first() {
        None => options.max_steps,
        Some(n) => match n.replace('_', "").parse() {
            Ok(n) => n,
            Err(_) => {
                println!("FAIL {name}: `% max-steps: {n}` is not a number of steps");
                return false;
            }
        },
    };
    let lines = || -> runs::Input<'_> { Box::new(input.iter().cloned()) };
    let (mut passed, mut bad) = (0, 0);
    let mut judge = |label: &str, status: u8, out: Captured| {
        let trace = out.lines.into_inner().join(" ");
        if status <= 4 && allowed.contains(&trace) {
            passed += 1;
            return;
        }
        bad += 1;
        // The first failing run of a file is shown in full; the others are counted.
        if bad == 1 {
            println!("FAIL {name}: {label} (status {status})");
            println!("  got:      {trace}");
            for a in &allowed {
                println!("  allowed:  {a}");
            }
            for line in out.diagnostics.into_inner().lines().take(20) {
                println!("  stderr:   {line}");
            }
        }
    };
    let reference = |schedule: Schedule| {
        let out = Captured::default();
        let options = RunOptions { schedule, max_steps, trace: true, validating: options.validating };
        let status = runs::reference(&prog, &options, lines(), &out);
        (status, out)
    };
    let parallel = |workers: Option<usize>, quantum: Option<u32>| {
        let mut config = Config::default();
        if let Some(workers) = workers {
            config.workers = workers;
        }
        if let Some(quantum) = quantum {
            config.quantum = quantum;
        }
        config.batch = Some(Policy::default());
        let options = PimOptions { config, trace: true, device: options.device.clone() };
        let out = Captured::default();
        let status = runs::parallel(&prog, &options, lines(), &out);
        (status, out)
    };
    let (status, out) = reference(Schedule::RoundRobin);
    judge("ref run", status, out);
    for i in 1..=options.runs {
        let (status, out) = reference(Schedule::Random(i as u64));
        judge(&format!("ref run --schedule random:{i}"), status, out);
        let (status, out) = parallel(Some(1), None);
        judge("run --workers 1", status, out);
        let (status, out) = parallel(Some(4), None);
        judge("run --workers 4", status, out);
        let (status, out) = parallel(Some(4), Some(1));
        judge("run --workers 4 --quantum 1", status, out);
        let (status, out) = parallel(None, None);
        judge("run", status, out);
    }
    if bad == 0 {
        println!("ok   {name} ({passed} runs)");
        true
    } else {
        println!("     {bad} of {} runs of {name} failed", passed + bad);
        false
    }
}
