//! `streamlog test`: programs held to what is written in them.
//!
//! A program file states in comment lines what must happen to it:
//!
//! - `% events: out!1 out!2 ✓`: an allowed trace, the lines that `--trace` prints, joined by
//!   spaces. Several such lines allow several traces. `% events: none`: a run that shows none.
//! - `% input: inp?5`: a line of standard input, in order.
//! - `% expect-error: <text>`: the program must be rejected, with a message that contains
//!   the text.
//! - `% max-steps: <n>`: the step limit of its runs on the reference machine.
//! - `% validate: off`: its runs on the reference machine do not check configuration
//!   typing after every transition, as with `--no-validate` (`on`, the default, checks).
//! - `% host-…: …`: what the host of its runs is, for a program that includes the module `host`:
//!   its clock, files, arguments and connections ([`crate::test_host`]).
//!
//! A file with `% events:` is run on the reference machine (round-robin, then `--runs`
//! random schedules) and on the parallel runtime (`--runs` times each with one worker, four
//! workers, four workers with turns of one transition, and the default). Every run must end
//! with the status of a run (0 to 4) and show one of the allowed traces. When these runs do, the
//! reference machine explores the others as `streamlog ref explore` does, up to `--explore` states
//! ([`explored`]), so that a rare deadlock of a small program is found. A file with none of these
//! lines is only checked.
//!
//! An expectation that is never read would be a test that passes for nothing, so a file fails
//! if a line looks like one of these and is none, says nothing, or stands where it has no effect
//! ([`unread`]).

use crate::host::Served;
use crate::runs::{self, Captured, PimOptions, RunOptions};
use crate::test_host::{LINES, TestHost};
use crate::{EX_NOINPUT, EX_UNAVAILABLE};
use std::collections::BTreeSet;
use std::path::{Path, PathBuf};
use std::process::ExitCode;
use std::sync::{Arc, Mutex, PoisonError};
use streamlog_check::elaborate;
use streamlog_core::{Label, Program, Symbol, Term};
use streamlog_host::inside;
use streamlog_pim::{Config, Policy};
use streamlog_psi::account::{numbered, schedule_lines};
use streamlog_psi::{Exploration, Machine, Schedule, World, every_run_in};
use streamlog_syntax::{Disk, Files, Syntax, has_initial_process, load_with};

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
    /// The states that the exploration of the other runs of a file may visit; none, if 0.
    pub explore: usize,
    /// The transitions each run may take (the workspace server): a run that spends them
    /// leaves its file not concluded, rather than failed. None on the command line.
    pub budget: Option<u64>,
}

impl Default for Options {
    fn default() -> Options {
        Options {
            paths: Vec::new(),
            runs: 3,
            max_steps: 100_000,
            device: None,
            validating: true,
            explore: 5_000,
            budget: None,
        }
    }
}

/// What the test of one file found.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Verdict {
    Passed,
    Failed,
    /// A file without an initial process: a file to include.
    Skipped,
    /// A run spent the budget it was given: nothing is concluded about the file.
    Incomplete,
}

/// A file tested: its name, the verdict, and the lines that `streamlog test` prints for it.
pub struct FileResult {
    pub file: String,
    pub verdict: Verdict,
    pub lines: Vec<String>,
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

/// The words of the lines that are read, but for those of the host ([`LINES`]).
const WORDS: [&str; 5] = ["events", "input", "expect-error", "max-steps", "validate"];

fn words() -> impl Iterator<Item = &'static str> {
    WORDS.into_iter().chain(LINES)
}

/// How many letters are to be inserted, dropped, replaced or exchanged with their neighbour to
/// make `b` of `a`.
fn distance(a: &str, b: &str) -> usize {
    let (a, b): (Vec<char>, Vec<char>) = (a.chars().collect(), b.chars().collect());
    let mut rows: Vec<Vec<usize>> = vec![(0..=b.len()).collect()];
    for i in 1..=a.len() {
        let mut row = vec![i];
        for j in 1..=b.len() {
            let mut least = (rows[i - 1][j] + 1)
                .min(row[j - 1] + 1)
                .min(rows[i - 1][j - 1] + usize::from(a[i - 1] != b[j - 1]));
            if i > 1 && j > 1 && a[i - 1] == b[j - 2] && a[i - 2] == b[j - 1] {
                least = least.min(rows[i - 2][j - 2] + 1);
            }
            row.push(least);
        }
        rows.push(row);
    }
    rows[a.len()][b.len()]
}

/// The word that a comment begins with before its first colon, if it is one of [`words`] or close
/// to one: with a letter in four wrong, in capitals, or its parts joined otherwise. `text` is what
/// follows the `%`.
fn meant(text: &str) -> Option<(&str, &'static str)> {
    let written = text.trim_start_matches('%').split_once(':')?.0.trim();
    // A word is short; what precedes the colon of a sentence is long, and need not be measured.
    if written.is_empty() || written.len() > 24 {
        return None;
    }
    let word = written.to_lowercase().replace(['_', ' '], "-");
    // `% expect: 5` is no line of a test either. In the conformance suite it is another program's.
    if ["expect", "expects", "expected"].contains(&word.as_str()) {
        return Some((written, "events"));
    }
    let near = |w: &&str| distance(&word, w) <= w.len() / 4;
    words().filter(near).min_by_key(|w| distance(&word, w)).map(|w| (written, w))
}

/// What is wrong with the lines of a file that state an expectation, each with its line: what looks
/// like such a line and is not read, one that says nothing, and one without effect in this file.
/// `runs` says whether the file has an initial process.
fn unread(src: &str, runs: bool) -> Vec<(usize, String)> {
    let mut found = Vec::new();
    let conformance = !directives(src, "case").is_empty();
    let mut first = [None; WORDS.len()];
    let mut host = None;
    for (i, line) in src.lines().enumerate() {
        let Some(text) = line.trim_start().strip_prefix('%') else { continue };
        let Some((written, word)) = meant(text) else { continue };
        let Some(value) = line.strip_prefix(&format!("% {word}:")) else {
            if written == word {
                found.push((
                    i + 1,
                    format!("this line is not read: write `% {word}:` at its beginning, with one space"),
                ));
            } else if !(conformance && written == "expect") {
                let meant = match written.to_lowercase().as_str() {
                    "expect" | "expects" | "expected" => "`% events:` or `% expect-error:`".to_string(),
                    _ => format!("`% {word}:`"),
                };
                found.push((
                    i + 1,
                    format!("`% {written}:` is no line of a test; did you mean {meant}? (a remark may say it without the colon)"),
                ));
            }
            continue;
        };
        match WORDS.iter().position(|w| *w == word) {
            Some(at) => first[at].get_or_insert(i + 1),
            None => host.get_or_insert(i + 1),
        };
        // `% host-args:` alone: there are none.
        if value.trim().is_empty() && word != "host-args" {
            let hint = match word {
                "events" => "; for a run that shows no event, write `% events: none`",
                _ => "",
            };
            found.push((i + 1, format!("`% {word}:` says nothing{hint}")));
        }
    }
    // An expectation after code on its line. A text that does not lex has no such comments.
    for (line, text) in streamlog_syntax::comments(src).0 {
        let own = src.lines().nth(line as usize - 1).is_some_and(|l| l.trim_start().starts_with('%'));
        if let Some((written, _)) = meant(&text).filter(|(written, word)| !own && written == word) {
            found.push((
                line as usize,
                format!("`% {written}:` is not read after other text: give it a line of its own"),
            ));
        }
    }
    let [events, _, error, ..] = first;
    if let (Some(line), Some(_)) = (events, error) {
        found.push((
            line,
            "a program that must be rejected (`% expect-error:`) does not run, so it has no `% events:`"
                .into(),
        ));
    }
    if let Some(line) = host.filter(|_| runs && events.is_none()) {
        found.push((line, "without `% events:` the program does not run, so this line is not read".into()));
    }
    if let Some(line) = events.or(error).filter(|_| !runs) {
        found.push((
            line,
            "the file has no initial process (`main`), so it is not tested, and this line is not read".into(),
        ));
    }
    found.sort();
    found
}

/// A program read, elaborated and checked, or the messages that reject it. Its include
/// lines are relative to its file.
fn checked(
    name: &str,
    src: &str,
    syntax: Syntax,
    disk: &mut (dyn Files + Send),
) -> Result<Program, Vec<String>> {
    let (mut prog, ..) = load_with(src, syntax, Some(Path::new(name)), None, disk)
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
    let results = match test_files(options, &mut Disk, &mut |result| {
        for line in &result.lines {
            println!("{line}");
        }
        true
    }) {
        Ok(results) => results,
        Err((status, why)) => {
            eprintln!("streamlog: {why}");
            return ExitCode::from(status);
        }
    };
    let count = |v| results.iter().filter(|r| r.verdict == v).count();
    let tested = results.len() - count(Verdict::Skipped);
    println!("{} of {tested} files passed", count(Verdict::Passed));
    ExitCode::from(if count(Verdict::Passed) == tested { 0 } else { 1 })
}

/// Tests the files of `options`, handing each result to `each` as soon as it is known, and
/// gives them all; or the status and the reason why nothing could be tested. The programs, and the files that they name,
/// are read by `disk`.
pub fn test_files(
    options: &Options,
    disk: &mut (dyn Files + Send),
    each: &mut dyn FnMut(&FileResult) -> bool,
) -> Result<Vec<FileResult>, (u8, String)> {
    let mut files = Vec::new();
    for path in &options.paths {
        collect(Path::new(path), &mut files).map_err(|why| (EX_NOINPUT, why))?;
    }
    if let Some(device) = &options.device {
        if let Err(why) = streamlog_devices::usable(device) {
            return Err((EX_UNAVAILABLE, format!("the device `{device}` cannot be used: {why}")));
        }
    }
    let mut results = Vec::new();
    for file in &files {
        let result = one(file, options, disk);
        let go_on = each(&result);
        results.push(result);
        if !go_on {
            break;
        }
    }
    Ok(results)
}

/// Tests one file. A file without an initial process is a file for others to include, and
/// is checked as part of the files that include it.
fn one(file: &Path, options: &Options, disk: &mut (dyn Files + Send)) -> FileResult {
    let name = file.display().to_string();
    let mut lines = Vec::new();
    let verdict = match disk.source(file) {
        Err(e) => {
            lines.push(format!("FAIL {name}: {e}"));
            Verdict::Failed
        }
        Ok(src) => {
            let syntax = Syntax::of_path(&name);
            let runs = has_initial_process(&src, syntax);
            let unread = unread(&src, runs);
            if !unread.is_empty() {
                lines.push(format!("FAIL {name}: not everything it expects would be read"));
                lines.extend(unread.iter().map(|(line, why)| format!("  {name}:{line}: {why}")));
                Verdict::Failed
            } else if runs {
                judge(&name, &src, syntax, options, disk, &mut lines)
            } else {
                lines.push(format!("skip {name} (no initial process: a file to include)"));
                Verdict::Skipped
            }
        }
    };
    FileResult { file: name, verdict, lines }
}

/// The traces that a file allows and how it is run, for the exploration of its other runs.
struct Expected<'a> {
    allowed: &'a [String],
    input: &'a [String],
    host: Option<&'a TestHost>,
    validating: bool,
}

/// What is around the program of a test: its lines of input, and its host.
struct Around<'a> {
    prog: &'a Program,
    inputs: Vec<(Symbol, Term)>,
    host: Option<&'a TestHost>,
    /// The channels on which a task may ever receive.
    receivable: BTreeSet<Symbol>,
}

impl World for Around<'_> {
    /// How many lines were given, and the host.
    type State = (usize, Option<TestHost>);

    fn start(&self) -> Self::State {
        (0, self.host.cloned())
    }

    fn shown(&self, (_, host): &mut Self::State, label: &Label) {
        if let (Some(host), Label::Out(c, v)) = (host, label) {
            if *c == crate::host::out_channel() {
                host.request(self.prog, v);
            }
        }
    }

    /// As `Lines::next_input` does for a run: a reply that is ready, the next line, or what the
    /// host's clock brings; a line that no task takes now waits as long as the host can move the
    /// program on.
    fn next(&self, (given, host): &mut Self::State, receiving: &[Symbol]) -> Option<(Symbol, Term)> {
        let channel = crate::host::in_channel();
        let mut host = host.as_mut().filter(|_| receiving.contains(&channel));
        loop {
            if let Some(reply) = host.as_mut().and_then(|h| h.take_ready()) {
                return Some((channel, reply));
            }
            let busy = host.as_ref().is_some_and(|h| h.busy());
            match self.inputs.get(*given) {
                Some((c, _)) if !receiving.contains(c) && self.receivable.contains(c) && busy => {}
                Some(input) => {
                    *given += 1;
                    return Some(input.clone());
                }
                None if !busy => return None,
                None => {}
            }
            host.as_mut()?.wait(self.prog);
        }
    }

    fn in_trace(&self, label: &Label) -> bool {
        self.host.is_none() || !runs::is_talk(label)
    }

    fn fault(&self, (_, host): &Self::State) -> Option<String> {
        host.as_ref()?.fault()
    }
}

fn shown(trace: &str) -> &str {
    if trace.is_empty() { "none" } else { trace }
}

/// Looks among all runs of a program, on the reference machine and within the bounds of `options`,
/// for one that the file does not allow: another trace, a deadlock among them, or a run that never
/// ends. What was explored, or the lines that say what was found.
fn explored(prog: &Program, expected: &Expected<'_>, options: &Options) -> Result<String, Vec<String>> {
    let internal = |why: String| vec![format!("  internal error: {why}")];
    let inputs: Vec<_> =
        expected.input.iter().filter_map(|line| runs::input_line(prog, line).ok().flatten()).collect();
    let machine = Machine::new(prog).map_err(internal)?;
    let exploration = Exploration {
        max_states: options.explore,
        max_transitions: options.budget.map_or(usize::MAX, |b| usize::try_from(b).unwrap_or(usize::MAX)),
        // Among more traces than are allowed there is one that is not.
        keep: expected.allowed.len() + 1,
        validating: expected.validating,
        ..Exploration::default()
    };
    let around = Around { prog, inputs, host: expected.host, receivable: prog.receivable() };
    let runs =
        every_run_in(&machine, machine.initial(), &around, &exploration, &mut || false).map_err(internal)?;
    let states = runs.coverage.states;
    let line = |trace: &[Label]| trace.iter().map(Label::to_string).collect::<Vec<_>>().join(" ");
    let mut report = Vec::new();
    let deadlock = runs.deadlocks.iter().find(|(trace, _)| !expected.allowed.contains(&line(trace)));
    if let Some((trace, moves)) = deadlock {
        report.push(format!("  got:      {}", shown(&line(trace))));
        report.push("  a shortest way to this deadlock:".into());
        report.extend(schedule_lines(&machine, moves, false).iter().map(|l| format!("    {l}")));
    } else if let Some(trace) = runs.traces.iter().map(|t| line(t)).find(|t| !expected.allowed.contains(t)) {
        report.push(format!("  got:      {}", shown(&trace)));
    } else if let Some((why, moves)) = &runs.fault {
        report.push(format!("  at its end {why}"));
        report.push("  a shortest way to it:".into());
        report.extend(schedule_lines(&machine, moves, false).iter().map(|l| format!("    {l}")));
        return Err(report);
    } else if let Some(endless) = &runs.endless {
        report.push(format!(
            "  got:      a run that never ends: after {} steps this, again and again (`streamlog ref explore` shows the way there)",
            endless.into.len()
        ));
        report.extend(numbered(&endless.cycle).iter().map(|l| format!("    {l}")));
    } else {
        return Ok(match runs.incomplete {
            None => format!("every run explored, {states} states"),
            Some(_) => format!("{states} states explored, not every run"),
        });
    }
    report.extend(expected.allowed.iter().map(|a| format!("  allowed:  {}", shown(a))));
    Err(report)
}

/// Tests the program of one file.
fn judge(
    name: &str,
    src: &str,
    syntax: Syntax,
    options: &Options,
    disk: &mut (dyn Files + Send),
    report: &mut Vec<String>,
) -> Verdict {
    let expected_errors = directives(src, "expect-error");
    let prog = checked(name, src, syntax, disk);
    if !expected_errors.is_empty() {
        return match prog {
            Ok(_) => {
                report.push(format!(
                    "FAIL {name}: accepted, but it must be rejected with `{}`",
                    expected_errors.join("`, `")
                ));
                Verdict::Failed
            }
            Err(messages) => {
                let missing: Vec<&String> = expected_errors
                    .iter()
                    .filter(|text| !messages.iter().any(|m| m.contains(text.as_str())))
                    .collect();
                if missing.is_empty() {
                    report.push(format!("ok   {name} (rejected as expected)"));
                    Verdict::Passed
                } else {
                    report.push(format!("FAIL {name}: rejected, but no message contains `{}`", missing[0]));
                    for m in &messages {
                        report.push(format!("  {m}"));
                    }
                    Verdict::Failed
                }
            }
        };
    }
    let program = match prog {
        Ok(prog) => inside::loaded(prog, name),
        Err(messages) => {
            report.push(format!("FAIL {name}: not accepted by `streamlog check`"));
            for m in &messages {
                report.push(format!("  {m}"));
            }
            return Verdict::Failed;
        }
    };
    let prog = inside::program(&program);
    // `none` is no event: it stands for the trace of a run that shows none, and waits.
    let allowed: Vec<String> =
        directives(src, "events").into_iter().map(|t| if t == "none" { String::new() } else { t }).collect();
    if allowed.is_empty() {
        report.push(format!("ok   {name} (checked; it has no % events:)"));
        return Verdict::Passed;
    }
    let input = directives(src, "input");
    let max_steps = match directives(src, "max-steps").first() {
        None => options.max_steps,
        Some(n) => match n.replace('_', "").parse() {
            Ok(n) => n,
            Err(_) => {
                report.push(format!("FAIL {name}: `% max-steps: {n}` is not a number of steps"));
                return Verdict::Failed;
            }
        },
    };
    let validating = match directives(src, "validate").first().map(String::as_str) {
        None | Some("on") => options.validating,
        Some("off") => false,
        Some(other) => {
            report.push(format!("FAIL {name}: `% validate: {other}` is neither `on` nor `off`"));
            return Verdict::Failed;
        }
    };
    let host = match TestHost::of(prog, src) {
        Ok(host) => host,
        Err(wrong) => {
            report.push(format!("FAIL {name}: its host is not described"));
            report.extend(wrong.iter().map(|(line, why)| format!("  {name}:{line}: {why}")));
            return Verdict::Failed;
        }
    };
    // Every run has the lines of input and a host of its own, which is looked at when it ends.
    let feed = |host: &Option<Arc<Mutex<TestHost>>>| runs::Feed {
        host: host.clone().map(Served::Test),
        ..runs::Feed::lines(Box::new(input.iter().cloned()))
    };
    let own = || host.clone().map(|host| Arc::new(Mutex::new(host)));
    // A budget of the server bounds every run; a reference run that reaches it, below the
    // file's own step limit, is cut off like a parallel run that pauses.
    let max_steps =
        options.budget.map_or(max_steps, |b| max_steps.min(usize::try_from(b).unwrap_or(usize::MAX)));
    let budget_bounds = options.budget.is_some_and(|b| usize::try_from(b).is_ok_and(|b| b == max_steps));
    let (mut passed, mut bad, mut cut) = (0, 0, 0);
    let mut judge = |label: &str, (status, out, host): (u8, Captured, Option<Arc<Mutex<TestHost>>>)| {
        if status == runs::PAUSED || (status == 5 && budget_bounds && label.starts_with("ref")) {
            cut += 1;
            return;
        }
        let trace = out.lines.into_inner().join(" ");
        let expected = allowed.contains(&trace);
        let fault = host.and_then(|h| h.lock().unwrap_or_else(PoisonError::into_inner).fault());
        if status <= 4 && expected && fault.is_none() {
            passed += 1;
            return;
        }
        bad += 1;
        // The first failing run of a file is shown in full; the others are counted.
        if bad == 1 {
            report.push(format!("FAIL {name}: {label} (status {status})"));
            report.push(format!("  got:      {}", shown(&trace)));
            if !expected {
                report.extend(allowed.iter().map(|a| format!("  allowed:  {}", shown(a))));
            }
            report.extend(fault.map(|why| format!("  at its end {why}")));
            for line in out.diagnostics.into_inner().lines().take(20) {
                report.push(format!("  stderr:   {line}"));
            }
        }
    };
    let reference = |schedule: Schedule| {
        let out = Captured::default();
        let options = RunOptions { schedule, max_steps, trace: true, validating, steps: false };
        let host = own();
        let status = runs::reference(prog, &options, feed(&host), &out);
        (status, out, host)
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
        config.budget = options.budget;
        let options = PimOptions {
            config,
            trace: true,
            device: options.device.clone(),
            bulk_report: None,
            record: None,
            inspect: None,
        };
        let out = Captured::default();
        let host = own();
        let status = runs::parallel(&program, &options, feed(&host), &out);
        (status, out, host)
    };
    let first = reference(Schedule::RoundRobin);
    // A run that takes all its steps may be one that never ends, which the parallel runtime would
    // make for ever: the others are not made.
    let goes_on = first.0 == 5 && !budget_bounds;
    judge("ref run", first);
    for i in 1..=if goes_on { 0 } else { options.runs } {
        judge(&format!("ref run --schedule random:{i}"), reference(Schedule::Random(i as u64)));
        judge("run --workers 1", parallel(Some(1), None));
        judge("run --workers 4", parallel(Some(4), None));
        judge("run --workers 4 --quantum 1", parallel(Some(4), Some(1)));
        judge("run", parallel(None, None));
    }
    if bad > 0 {
        report.push(format!("     {bad} of {} runs of {name} failed", passed + bad + cut));
        if goes_on {
            report.push("     the others were not made: they might never end".into());
        }
        Verdict::Failed
    } else if cut > 0 {
        report.push(format!(
            "cut  {name}: {cut} of {} runs spent their budget of transitions; nothing is concluded",
            passed + cut
        ));
        Verdict::Incomplete
    } else if options.explore == 0 {
        report.push(format!("ok   {name} ({passed} runs)"));
        Verdict::Passed
    } else {
        match explored(
            prog,
            &Expected { allowed: &allowed, input: &input, host: host.as_ref(), validating },
            options,
        ) {
            Ok(note) => {
                report.push(format!("ok   {name} ({passed} runs; {note})"));
                Verdict::Passed
            }
            Err(lines) => {
                report.push(format!(
                    "FAIL {name}: {passed} runs passed, but the exploration of the others found one that is not allowed"
                ));
                report.extend(lines);
                Verdict::Failed
            }
        }
    }
}
