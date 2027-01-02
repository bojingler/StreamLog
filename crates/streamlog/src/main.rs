//! The `streamlog` command line.
//!
//! ```text
//! streamlog check <file>
//! streamlog fmt <file> [--formal | --ascii | --kl1] [--expand]
//! streamlog run <file> [--workers <n>] [--quantum <n>] [--max-tasks <n>] [--trace]
//!                      [--device <name>] [--batch <n>] [--flush <ms> | --flush none]
//!                      [--bulk-report] [--counters] [--batches] [--record <file>] [--inspect <ms>]
//!                      [boundary]
//! streamlog ref run <file> [--schedule round-robin | random:<seed>] [--max-steps <n>]
//!                          [--trace] [--no-validate] [--steps] [boundary]
//! streamlog replay <file> <record> [--max-steps <n>] [--no-validate]
//! boundary: [--io text | json] [--inputs quiescent | eager] [--seed <n>] [--allow-env]
//!           [--allow-read <path>]... [--allow-write <path>]... [--allow-listen <address:port>]...
//!           [--allow-connect <host:port>]... [--max-connections <n>] [writing] [-- <argument>...]
//! writing: [--write <channel>=<file> | <channel>=-]... [--format <channel>=<f>]...
//!          [--encoding <channel>=<e>]... [--decimals <channel>=<n>]... [--append] [--crlf]
//! streamlog ref explore <file> [--max-states <n>] [--traces <n>] [--moves] [--no-validate]
//! streamlog query <file> [<query>] [--answers <n>] [--max-steps <n>]
//! streamlog explain <file> <query> [--answers <n>] [--json]
//! streamlog plan <file> <query> [--device <name>]
//! streamlog mcp [--root <dir>] [--transcript <file> | none]
//! streamlog test <file or directory>... [--runs <n>] [--explore <n>] [--max-steps <n>] [--device <name>]
//!               [--no-validate]
//! streamlog conform [<directory>] [--machine pim | psi] [--repeats <n>] [--device <name>]
//! streamlog devices
//! streamlog device check <name> [--rounds <n>] [--seed <n>] [--rows <n>] [--dense-max]
//! streamlog bench [--rounds <n>] [--depth <n>] [--quantum <n>] [--nodes <n>] [--edges <n>] [--closures <n>]
//!                 [--batches <n>] [--in-flight <n>] [--runs <n>] [--workers <n>]... [--device <name>]...
//!                 [--dense <n,…> [--parts <k>] [--density <percent>] [--joins]]
//! streamlog --version
//! ```
//!
//! Every command takes `--max-memory <MiB> | none` (default: four fifths of the machine's memory):
//! the memory the process may use (`streamlog_memory`). A run that passes seven eighths of it stops with status 5
//! at its next safe point, and any command that reaches the limit itself exits with status
//! 5 at once.
//!
//! `run` executes a program on PIM, the parallel runtime; `ref run` executes it on PSI,
//! the reference machine. On PIM the queries of `@gpu all` are collected into batches of
//! at most `--batch` requests (256), flushed after `--flush` milliseconds (1) or when no
//! task can run, and evaluated on `--device` (`cores`). None of the three can change what a
//! program does (specification §5: batching must not be observable). The device also computes
//! `ext(p)` of the eligible predicates when the program is loaded.
//! A device that fails is made up for on the CPU, for the extensions or for the batch it
//! failed on, with a diagnostic on standard error.
//!
//! The exit status of either follows the implementation contract (specification §5,
//! X1–X5):
//!
//! | status | meaning |
//! | --- | --- |
//! | 0 | successful: `✓`, no `err` |
//! | 1 | completed with errors: `✓`, some `err` |
//! | 2 | deadlocked: `δ`, no `err` |
//! | 3 | deadlocked with errors: `δ`, some `err` |
//! | 4 | terminated from outside (here: end of input while the run was waiting) |
//! | 5 | resource stop (`run`: the limit on live tasks; `ref run`: the step limit, or a task nested more deeply than `ref run` allows; both: the memory limit) |
//!
//! Statuses of the tool itself, never of a run: 64 usage, 65 the program was rejected,
//! 66 the file could not be read, 69 the device cannot be used on this machine or the
//! machine does not run the program yet (one that uses specification v0.13), 70 an
//! internal check failed.
//!
//! `ref explore` runs every interleaving of a small program on the reference machine and
//! reports the traces of its runs, what led to each deadlock, and whether some
//! run never ends (see [`explore`]).
//!
//! `query` asks a program pure queries and prints their answers (see [`query`]).
//!
//! `test` holds program files to the `% events:` and `% expect-error:` lines written in
//! them, on both machines (see [`expect`]); its status is 0 if every file passed and 1
//! otherwise.
//!
//! `conform` runs the normative cases of the specification (see [`conform`]); its status
//! is 0 if every case passed and 1 otherwise. `devices` lists the devices and says which
//! of them this machine has. `device check` runs the device conformance tests of
//! `docs/implementation/device-contract.md` on one device: every primitive against `cpu`, bit for bit, whole
//! batches against the definition of an answer, and `ext(p)` of generated rules against
//! the definition of the least model; its status is 0 if the device passed, 1 if it
//! differs, and 69 if this machine does not have it. `bench` measures inference rates
//! (see [`bench`]); it checks the counts it reports and asserts nothing about speed.

mod bench;
mod conform;
mod expect;
mod explain;
mod explore;
mod host;
mod json;
mod mcp;
mod plan;
mod query;
mod replay;
mod runs;
mod test_host;
mod ways;
mod write;

use runs::{PimOptions, RunOptions, Stdio};
use std::io::Write;
use std::mem::ManuallyDrop;
use std::path::PathBuf;
use std::process::ExitCode;
use std::sync::Once;
use std::time::Duration;

use loading::Failure;
use streamlog_core::{Program, Style, expansion_to_string, program_to_string};
use streamlog_host::inside::{self, arrivals, loading, net};
use streamlog_pim::{Config, Policy};
use streamlog_psi::Schedule;
use streamlog_syntax::{expansion_to_kl1, program_to_kl1};

const USAGE: &str = "usage:
  streamlog check <file>
  streamlog fmt <file> [--formal | --ascii | --kl1] [--expand]
  streamlog run <file> [--workers <n>] [--quantum <n>] [--max-tasks <n>] [--trace]
                       [--device <name>] [--batch <n>] [--flush <ms> | --flush none]
                       [--bulk-report] [--counters] [--batches] [--record <file>] [--inspect <ms>]
                       [boundary]
  streamlog ref run <file> [--schedule round-robin | random:<seed>] [--max-steps <n>] [--trace]
                           [--no-validate] [--steps] [boundary]
  boundary: [--io text | json] [--inputs quiescent | eager] [--write <channel>=<file> | <channel>=-]...
            [--seed <n>] [--allow-env] [--allow-read <path>]... [--allow-write <path>]...
            [--allow-listen <address:port>]... [--allow-connect <host:port>]... [--max-connections <n>]
            [-- <argument>...]
  streamlog replay <file> <record> [--max-steps <n>] [--no-validate]
  streamlog ref explore <file> [--max-states <n>] [--traces <n>] [--moves] [--no-validate]
  streamlog query <file> [<query>] [--answers <n>] [--max-steps <n>]
  streamlog explain <file> <query> [--answers <n>] [--json]
  streamlog plan <file> <query> [--device <name>]
  streamlog mcp [--root <dir>] [--transcript <file> | none]
  streamlog test <file or directory>... [--runs <n>] [--explore <n>] [--max-steps <n>] [--device <name>]
                 [--no-validate]
  streamlog conform [<directory>] [--machine pim | psi] [--repeats <n>] [--device <name>]
  streamlog devices
  streamlog device check <name> [--rounds <n>] [--seed <n>] [--rows <n>] [--dense-max]
  streamlog bench [--rounds <n>] [--depth <n>] [--quantum <n>] [--nodes <n>] [--edges <n>] [--closures <n>]
                  [--batches <n>] [--in-flight <n>] [--runs <n>] [--workers <n>]... [--device <name>]...
                  [--dense <n,…> [--parts <k>] [--density <percent>] [--joins]]
  streamlog --version

Every command takes --max-memory <MiB> | none (default: four fifths of the memory of the
machine or the container, for mcp at most 2048): the memory the process may use. A run that
passes seven eighths of it stops with status 5, and so does any command that reaches the
limit itself.

A file ending in .kl1 is read in the KL1-flavoured syntax, any other file in the formal syntax.
`run` executes the program on the parallel runtime, `ref run` on the reference machine.
Both read inputs from standard input, one per line, as `c?v` or `c v`, whenever the run is waiting.
`ref explore` runs every interleaving on the reference machine, with the inputs of standard input offered to each,
and prints the traces of all runs, what led to each deadlock (every move with --moves), and a fair run that never ends, if any.
`query` asks the program a pure query, written in the program's syntax as after `once`, and prints its answers;
without one it reads queries at a prompt, where `;` asks for the next answer.
`explain` shows why each answer of a query over GPU-eligible predicates holds: one derivation, the shallowest,
the same on every run. `plan` shows how the bulk engine evaluates ext(p) for a query (components, the steps of
each rule, the rows of each round) on a device (default: cores); `run --bulk-report` writes the same report of the
evaluation at load to standard error.
`mcp` serves the programs of a directory to an assistant over the Model Context Protocol on standard input and output:
check, definitions, define and remove (written only if the program checks), query, run, explore, test, next.
`run` evaluates the queries of `@gpu all` in batches on a device (default: cores); see `streamlog devices`.
Writing, for `run` and `ref run`: --write <channel>=<file> | <channel>=- writes the sets sent on the channel to
the file (or rows to standard output) instead of the line c!v: .tsv/.tab, .json, .jsonl/.ndjson by extension, or
--format <channel>=tsv|json|jsonl; --encoding <channel>=utf-8|utf-16le|utf-16be|utf-32le|utf-32be (default utf-8);
--decimals <channel>=<n> writes every rational with n places, rounded half to even; --append keeps every set
instead of the last; --crlf ends lines with CR LF. A file that cannot be written ends the command with status 73.
--io json: events and inputs as JSON lines, {\"channel\": \"c\", \"value\": v}; values as --write writes JSON, a
rational that is no decimal as {\"rat\": \"n/d\"}; with --trace also {\"err\": e}, {\"caught\": e}, {\"outcome\": \"✓\"}.
--inputs eager: an input line is offered as soon as a task receives on its channel, and not only when the run waits
(the default, --inputs quiescent, keeps the moment at which a line arrives out of the run).
`run --counters` reports at the end, on standard error, what the run did: transitions and turns, calls and spawns
per procedure, messages per channel, outputs per environment channel, and how turns ended (waiting, parked, staged).
`run --batches` lists, at the end, every batch of @gpu all requests: its device, its requests by predicate, and why it
was formed (when full, after the timeout, when the workers were idle).
`run --record <file>` writes a record of the run: the order of the steps on each channel, the visible events with their
tasks, and the channels each task allocated. `replay <file> <record>` runs the reference machine along it and checks
that the run is one of its executions (status 0), or says at which step it is not (status 1).
The host: a program that includes the module host gets the time, timers, random numbers (--seed <n> repeats them),
its arguments (those after --), environment variables (only with --allow-env), files (only inside the directories of
--allow-read <path> and --allow-write <path>, a file or a directory, each repeatable) and TCP connections (only at the addresses of
--allow-listen <address:port> and --allow-connect <host:port>, each repeatable, the port may be *; at most 256 at a
time, or --max-connections <n>) from `run` and `ref run`.
`test` runs the program files given, or the .sl and .kl1 files in a directory, on both machines, and compares
every run with the traces in its `% events:` lines (inputs from its `% input:` lines); a file with `% expect-error:`
must be rejected with that message.
`conform` runs the cases of the specification in a conformance directory (default: ./conformance) on a machine.
`device check` runs the device conformance tests on one device; --dense-max adds the case at the size limit of the
dense plan (16384 constants), which takes long on `host`.
`bench` measures inference rates (LIPS): the pure engine top-down, one `all` and one `once` searched by all workers, and
ext(p) bottom-up on each device; and batches of bulk requests, several at a time, on each device. With --dense it
measures only the dense plan of ext(p) against the joins, on a ring of parts and a random relation of each size.";

const EX_USAGE: u8 = 64;
pub(crate) const EX_REJECTED: u8 = 65;
const EX_NOINPUT: u8 = 66;
const EX_UNAVAILABLE: u8 = 69;
pub(crate) const EX_INTERNAL: u8 = 70;

fn usage(why: &str) -> ExitCode {
    eprintln!("streamlog: {why}\n{USAGE}");
    ExitCode::from(EX_USAGE)
}

/// Reads, parses, elaborates and checks a program: what runs is the program of §1, with the
/// operator notation of the source expanded. On failure the diagnostics have been printed.
fn load_program(path: &str) -> Result<ManuallyDrop<Program>, ExitCode> {
    load_checked(path, false)
}

/// Loads, checks and elaborates a program; with `warn`, prints its warnings first
/// (`streamlog check`).
fn load_checked(path: &str, warn: bool) -> Result<ManuallyDrop<Program>, ExitCode> {
    load_source(path, None, warn).map(|(prog, _)| prog)
}

/// How many errors of a refused program are printed.
const MOST_ERRORS: usize = 20;

/// Loads, checks and elaborates a program, asked `query` if there is one (`streamlog
/// query`): then also the variables of the query. With `warn`, prints the program's warnings
/// first. Every message shows the line of the source it is about (`loading`).
///
/// A command loads one program and ends with it, so the program is never dropped: taking the
/// rows of its tables apart, which may be millions, took longer than reading them.
pub(crate) fn load_source(
    path: &str,
    query: Option<&str>,
    warn: bool,
) -> Result<(ManuallyDrop<Program>, Vec<String>), ExitCode> {
    match loading::load(path, query, &mut streamlog_syntax::Disk) {
        Ok(loaded) => {
            if warn {
                for w in &loaded.warnings {
                    eprintln!("{}", w.shown());
                }
            }
            Ok((ManuallyDrop::new(loaded.program), loaded.vars))
        }
        Err(Failure::Unreadable(why)) => {
            eprintln!("streamlog: {why}");
            Err(ExitCode::from(EX_NOINPUT))
        }
        Err(Failure::Rejected(messages, warnings)) => {
            if warn {
                for w in &warnings {
                    eprintln!("{}", w.shown());
                }
            }
            for m in messages.iter().take(MOST_ERRORS) {
                eprintln!("{}", m.shown());
            }
            if let Some(more) = messages.len().checked_sub(MOST_ERRORS).filter(|n| *n > 0) {
                eprintln!("streamlog: {more} more errors, not shown: these are the first {MOST_ERRORS}");
            }
            Err(ExitCode::from(EX_REJECTED))
        }
    }
}

fn parse_run_options(args: &[String]) -> Result<RunOptions, String> {
    let mut options = RunOptions {
        schedule: Schedule::RoundRobin,
        max_steps: usize::MAX,
        trace: false,
        validating: true,
        steps: false,
    };
    let mut i = 0;
    while i < args.len() {
        match args[i].as_str() {
            "--trace" => options.trace = true,
            "--no-validate" => options.validating = false,
            "--steps" => options.steps = true,
            "--schedule" => {
                i += 1;
                let value = args.get(i).ok_or("--schedule needs a value")?;
                options.schedule = match value.as_str() {
                    "round-robin" => Schedule::RoundRobin,
                    other => match other.strip_prefix("random:").and_then(|s| s.parse().ok()) {
                        Some(seed) => Schedule::Random(seed),
                        None => return Err(format!("unknown schedule `{other}`")),
                    },
                };
            }
            "--max-steps" => {
                i += 1;
                let value = args.get(i).ok_or("--max-steps needs a value")?;
                options.max_steps =
                    value.parse().map_err(|_| format!("`{value}` is not a number of steps"))?;
            }
            other => return Err(format!("unknown option `{other}`")),
        }
        i += 1;
    }
    Ok(options)
}

fn ref_run(path: &str, options: &RunOptions, writing: &write::Spec) -> ExitCode {
    match load_program(path) {
        Ok(prog) => {
            let json = runs::JsonOut { prog: &prog, inner: &Stdio };
            let inner: &dyn runs::Output = if writing.json { &json } else { &Stdio };
            match writing.resolve(&prog, inner, options.trace) {
                Ok(out) => {
                    let input = writing.feed(&prog);
                    ExitCode::from(runs::reference(&prog, options, input, &out))
                }
                Err(why) => usage(&why),
            }
        }
        Err(code) => code,
    }
}

fn parse_pim_options(args: &[&str]) -> Result<PimOptions, String> {
    let mut options = PimOptions {
        config: Config::default(),
        trace: false,
        device: None,
        bulk_report: None,
        record: None,
        inspect: None,
    };
    let mut policy = Policy::default();
    let mut i = 0;
    while i < args.len() {
        let option = args[i];
        // The positive number that follows the option.
        let number = |at: usize| -> Result<usize, String> {
            let value = args.get(at).ok_or(format!("{option} needs a value"))?;
            match value.parse::<usize>() {
                Ok(n) if n > 0 => Ok(n),
                _ => Err(format!("`{value}` is not a positive number")),
            }
        };
        match option {
            "--trace" => options.trace = true,
            "--bulk-report" => options.bulk_report = Some(String::new()),
            "--counters" => options.config.counters = true,
            "--batches" => options.config.batches = true,
            "--inspect" => {
                i += 1;
                options.inspect = Some(number(i)? as u64);
            }
            "--record" => {
                i += 1;
                let file = args.get(i).ok_or("--record needs a value, the file of the record")?;
                options.record = Some(file.to_string());
                options.config.recording = true;
            }
            "--workers" => {
                i += 1;
                options.config.workers = number(i)?;
            }
            "--quantum" => {
                i += 1;
                options.config.quantum =
                    u32::try_from(number(i)?).map_err(|_| "the quantum is too large".to_string())?;
            }
            "--max-tasks" => {
                i += 1;
                options.config.max_tasks = number(i)?;
            }
            "--batch" => {
                i += 1;
                policy.size = number(i)?;
            }
            "--flush" => {
                i += 1;
                policy.timeout = match args.get(i) {
                    Some(&"none") => None,
                    _ => Some(Duration::from_millis(number(i)? as u64)),
                };
            }
            "--device" => {
                i += 1;
                let name = args.get(i).ok_or("--device needs a name")?;
                if !streamlog_devices::known(name) {
                    return Err(format!(
                        "there is no device `{name}`; the devices are {}",
                        streamlog_devices::NAMES.join(", ")
                    ));
                }
                options.device = Some(name.to_string());
            }
            other => return Err(format!("unknown option `{other}`")),
        }
        i += 1;
    }
    options.config.batch = Some(policy);
    Ok(options)
}

fn pim_run(path: &str, options: &PimOptions, writing: &write::Spec) -> ExitCode {
    let mut options = options.clone();
    if options.bulk_report.is_some() {
        options.bulk_report = Some(path.to_string());
    }
    let options = &options;
    match load_program(path) {
        Ok(prog) => {
            // Never dropped, as the program itself (`load_source`).
            let program = ManuallyDrop::new(inside::loaded(ManuallyDrop::into_inner(prog), path));
            let prog = inside::program(&program);
            let together = runs::Together::default();
            let json = runs::JsonOut { prog, inner: &together };
            let inner: &dyn runs::Output = if writing.json { &json } else { &together };
            match writing.resolve(prog, inner, options.trace) {
                Ok(out) => {
                    let input = writing.feed(prog);
                    // SIGTERM or Ctrl-C ends the run, not the process: it still reports.
                    runs::end_on_request();
                    ExitCode::from(runs::parallel(&program, options, input, &out))
                }
                Err(why) => usage(&why),
            }
        }
        Err(code) => code,
    }
}

fn parse_explore_options(args: &[&str]) -> Result<explore::Options, String> {
    let mut options = explore::Options::default();
    let mut i = 0;
    while i < args.len() {
        let option = args[i];
        let number = |at: usize| -> Result<usize, String> {
            let value = args.get(at).ok_or(format!("{option} needs a value"))?;
            match value.parse::<usize>() {
                Ok(n) if n > 0 => Ok(n),
                _ => Err(format!("`{value}` is not a positive number")),
            }
        };
        match option {
            "--max-states" => {
                i += 1;
                options.max_states = number(i)?;
            }
            "--traces" => {
                i += 1;
                options.traces = number(i)?;
            }
            "--moves" => options.every_move = true,
            "--no-validate" => options.validating = false,
            other => return Err(format!("unknown option `{other}`")),
        }
        i += 1;
    }
    Ok(options)
}

fn parse_test_options(args: &[&str]) -> Result<expect::Options, String> {
    let mut options = expect::Options::default();
    let mut i = 0;
    while i < args.len() {
        let option = args[i];
        let number = |at: usize| -> Result<usize, String> {
            let value = args.get(at).ok_or(format!("{option} needs a value"))?;
            value.parse::<usize>().map_err(|_| format!("`{value}` is not a number"))
        };
        match option {
            "--runs" => {
                i += 1;
                options.runs = number(i)?;
            }
            "--max-steps" => {
                i += 1;
                options.max_steps = number(i)?;
            }
            "--device" => {
                i += 1;
                let name = args.get(i).ok_or("--device needs a name")?;
                if !streamlog_devices::known(name) {
                    return Err(format!(
                        "there is no device `{name}`; the devices are {}",
                        streamlog_devices::NAMES.join(", ")
                    ));
                }
                options.device = Some(name.to_string());
            }
            "--explore" => {
                i += 1;
                options.explore = number(i)?;
            }
            "--no-validate" => options.validating = false,
            option if option.starts_with("--") => return Err(format!("unknown option `{option}`")),
            path => options.paths.push(path.to_string()),
        }
        i += 1;
    }
    if options.paths.is_empty() {
        return Err("`test` needs a file or a directory".into());
    }
    Ok(options)
}

fn parse_plan_options(args: &[&str]) -> Result<plan::Options, String> {
    let mut options = plan::Options::default();
    let mut i = 0;
    while i < args.len() {
        match args[i] {
            "--device" => {
                i += 1;
                let name = args.get(i).ok_or("--device needs a name")?;
                if !streamlog_devices::known(name) {
                    return Err(format!(
                        "there is no device `{name}`; the devices are {}",
                        streamlog_devices::NAMES.join(", ")
                    ));
                }
                options.device = Some(name.to_string());
            }
            option if option.starts_with("--") => return Err(format!("unknown option `{option}`")),
            query if options.query.is_none() => options.query = Some(query.to_string()),
            _ => return Err("`plan` takes one query; put it in quotes".into()),
        }
        i += 1;
    }
    Ok(options)
}

fn parse_explain_options(args: &[&str]) -> Result<explain::Options, String> {
    let mut options = explain::Options::default();
    let mut i = 0;
    while i < args.len() {
        match args[i] {
            "--answers" => {
                i += 1;
                let value = args.get(i).ok_or("--answers needs a value")?;
                options.answers = Some(match value.parse::<usize>() {
                    Ok(n) if n > 0 => n,
                    _ => return Err(format!("`{value}` is not a positive number")),
                });
            }
            "--json" => options.json = true,
            option if option.starts_with("--") => return Err(format!("unknown option `{option}`")),
            query if options.query.is_none() => options.query = Some(query.to_string()),
            _ => return Err("`explain` takes one query; put it in quotes".into()),
        }
        i += 1;
    }
    Ok(options)
}

fn parse_query_options(args: &[&str]) -> Result<query::Options, String> {
    let mut options = query::Options::default();
    let mut i = 0;
    while i < args.len() {
        let option = args[i];
        let number = |at: usize| -> Result<u64, String> {
            let value = args.get(at).ok_or(format!("{option} needs a value"))?;
            match value.parse::<u64>() {
                Ok(n) if n > 0 => Ok(n),
                _ => Err(format!("`{value}` is not a positive number")),
            }
        };
        match option {
            "--answers" => {
                i += 1;
                options.answers = Some(number(i)? as usize);
            }
            "--max-steps" => {
                i += 1;
                options.max_steps = Some(number(i)?);
            }
            option if option.starts_with("--") => return Err(format!("unknown option `{option}`")),
            query if options.query.is_none() => options.query = Some(query.to_string()),
            _ => return Err("`query` takes one query; put it in quotes".into()),
        }
        i += 1;
    }
    if options.answers.is_some() && options.query.is_none() {
        return Err(
            "--answers goes with a query on the command line; at the prompt, `;` asks for the next answer"
                .into(),
        );
    }
    Ok(options)
}

fn parse_mcp_options(args: &[&str]) -> Result<mcp::Options, String> {
    let mut options = mcp::Options {
        root: PathBuf::from("."),
        transcript: Some(PathBuf::from(".streamlog/transcript.log")),
    };
    let mut i = 0;
    while i < args.len() {
        let value = args.get(i + 1).ok_or(format!("{} needs a value", args[i]))?;
        match args[i] {
            "--root" => options.root = PathBuf::from(value),
            "--transcript" if *value == "none" => options.transcript = None,
            "--transcript" => options.transcript = Some(PathBuf::from(value)),
            other => return Err(format!("unknown option `{other}`")),
        }
        i += 2;
    }
    Ok(options)
}

fn parse_conform_options(args: &[&str]) -> Result<conform::Options, String> {
    let mut options = conform::Options::default();
    let mut i = 0;
    while i < args.len() {
        match args[i] {
            "--machine" => {
                i += 1;
                options.target = match args.get(i) {
                    Some(&"pim") => conform::Target::Pim,
                    Some(&"psi") => conform::Target::Psi,
                    Some(other) => return Err(format!("unknown machine `{other}`")),
                    None => return Err("--machine needs a value".into()),
                };
            }
            "--repeats" => {
                i += 1;
                let value = args.get(i).ok_or("--repeats needs a value")?;
                options.repeats = value.parse().map_err(|_| format!("`{value}` is not a number of runs"))?;
            }
            "--device" => {
                i += 1;
                let name = args.get(i).ok_or("--device needs a name")?;
                if !streamlog_devices::known(name) {
                    return Err(format!(
                        "there is no device `{name}`; the devices are {}",
                        streamlog_devices::NAMES.join(", ")
                    ));
                }
                options.device = name.to_string();
                options.device_extensions = true;
            }
            option if option.starts_with("--") => return Err(format!("unknown option `{option}`")),
            dir => options.dir = dir.into(),
        }
        i += 1;
    }
    Ok(options)
}

/// `streamlog devices`: every device, and whether this machine has it.
fn devices() -> ExitCode {
    // `cuda` is the first NVIDIA GPU; a machine with more lists each further one after it.
    let further = streamlog_devices::cuda_devices().into_iter().skip(1);
    for name in streamlog_devices::NAMES.into_iter().flat_map(|name| {
        let more: Vec<&str> = if name == "cuda" { further.clone().collect() } else { Vec::new() };
        std::iter::once(name).chain(more)
    }) {
        match streamlog_devices::probe(name) {
            Ok(what) => println!("{name:<8} available      {what}"),
            Err(why) => println!("{name:<8} not available  {why}"),
        }
    }
    println!(
        "A device is conforming on a machine when `streamlog device check <name>` and \
         `streamlog conform --device <name>` both pass there."
    );
    ExitCode::SUCCESS
}

/// `streamlog device check`: the device conformance tests on one device.
fn device_check(name: &str, args: &[&str]) -> ExitCode {
    let (mut rounds, mut seed, mut rows) = (300usize, 1u64, 70_000usize);
    let dense_max = args.contains(&"--dense-max");
    let args: Vec<&str> = args.iter().copied().filter(|a| *a != "--dense-max").collect();
    let mut i = 0;
    while i < args.len() {
        let Some(value) = args.get(i + 1).and_then(|v| v.parse::<u64>().ok()) else {
            return usage(&format!("{} needs a number", args[i]));
        };
        match args[i] {
            "--rounds" => rounds = value as usize,
            "--seed" => seed = value,
            "--rows" => rows = value as usize,
            other => return usage(&format!("unknown option `{other}`")),
        }
        i += 2;
    }
    if !streamlog_devices::known(name) {
        return usage(&format!(
            "there is no device `{name}`; the devices are {}",
            streamlog_devices::NAMES.join(", ")
        ));
    }
    match streamlog_devices::probe(name) {
        Err(why) => {
            eprintln!("streamlog: the device `{name}` cannot be used: {why}");
            return ExitCode::from(EX_UNAVAILABLE);
        }
        Ok(what) if what.is_empty() => println!("device `{name}`"),
        Ok(what) => println!("device `{name}` ({what})"),
    }
    let started = std::time::Instant::now();
    match streamlog_devices::check(name, seed, rounds, rows) {
        Ok(n) => {
            // The plan of the Neural Engine before the last line, which says what passed.
            if !dense_max {
                neural_engine_plan(name);
            }
            println!(
                "ok    {n} rounds from seed {seed}, inputs of up to {rows} rows: every primitive agrees with \
                 `cpu` bit for bit, every batch and every ext(p) with its definition ({:.1} s)",
                started.elapsed().as_secs_f64()
            );
            if !dense_max {
                return ExitCode::SUCCESS;
            }
            let started = std::time::Instant::now();
            match streamlog_devices::check_dense_max(name, seed) {
                Ok(()) => {
                    neural_engine_plan(name);
                    println!(
                        "ok    at the limit of the dense plan, {} constants: a product and a closure whose results \
                         are known ({:.1} s)",
                        streamlog_delta::datalog::DENSE_MAX,
                        started.elapsed().as_secs_f64()
                    );
                    ExitCode::SUCCESS
                }
                Err(difference) => {
                    println!("FAIL  {difference}");
                    ExitCode::from(1)
                }
            }
        }
        Err(difference) => {
            println!("FAIL  {difference}");
            ExitCode::from(1)
        }
    }
}

/// After a check of `ane` or `xpu`: where Core ML planned the products of each size the
/// Neural Engine was given.
fn neural_engine_plan(name: &str) {
    if let Some(plan) = runs::neural_engine_plan(name) {
        println!("      {plan}");
    }
}

fn parse_bench_options(args: &[&str]) -> Result<bench::Options, String> {
    let mut options = bench::Options::default();
    let mut i = 0;
    while i < args.len() {
        if args[i] == "--joins" {
            options.joins = true;
            i += 1;
            continue;
        }
        let value = args.get(i + 1).ok_or(format!("{} needs a value", args[i]))?;
        let number = || match value.parse::<usize>() {
            Ok(n) if n > 0 => Ok(n),
            _ => Err(format!("`{value}` is not a positive number")),
        };
        match args[i] {
            "--rounds" => options.rounds = number()?,
            "--depth" => options.depth = number()?,
            "--nodes" => options.nodes = number()?,
            "--edges" => options.edges = number()?,
            "--closures" => options.closures = number()?,
            "--batches" => options.batches = number()?,
            "--in-flight" => options.in_flight = number()?,
            "--runs" => options.runs = number()?,
            "--parts" => options.parts = number()?,
            "--density" => options.density = number()?.min(100),
            "--dense" => {
                for size in value.split(',') {
                    match size.trim().parse::<usize>() {
                        Ok(n) if (1..=streamlog_delta::datalog::DENSE_MAX).contains(&n) => {
                            options.dense.push(n)
                        }
                        _ => return Err(format!("`{size}` is not a size of the dense plan (1 to 16384)")),
                    }
                }
            }
            "--workers" => options.workers.push(number()?),
            "--quantum" => options.quantum = Some(number()?.min(u32::MAX as usize) as u32),
            "--device" if streamlog_devices::known(value) => options.devices.push(value.to_string()),
            "--device" => return Err(format!("there is no device `{value}`")),
            other => return Err(format!("unknown option `{other}`")),
        }
        i += 2;
    }
    Ok(options)
}

/// The version line: the version of this build, its stage (alpha while the major version is
/// 0, beta from `1.0.0-beta.1` on), the commit it was built from, the specification it implements, and the devices
/// built in.
fn version() -> String {
    let version = env!("CARGO_PKG_VERSION");
    let stage = if version.starts_with("0.") {
        "alpha"
    } else if version.contains("-beta") {
        "beta"
    } else {
        "release"
    };
    format!(
        "streamlog {version} ({stage}), commit {}, specification v0.13.16\ndevices built in: {}",
        env!("STREAMLOG_COMMIT"),
        streamlog_devices::built_in().join(", ")
    )
}

/// The allocator counts the bytes in use, so that the process keeps to `--max-memory`.
#[global_allocator]
static MEMORY: streamlog_memory::Counting = streamlog_memory::Counting;

/// The memory limit without `--max-memory`, in MiB: four fifths of what the machine or the container has
/// ([`streamlog_memory::installed`]). The rest is for the system, and for what its allocator keeps beside what is counted.
fn default_max_memory(of: Option<usize>) -> usize {
    /// Where the system does not say what there is.
    const UNKNOWN: usize = 8192;
    of.map_or(UNKNOWN, |bytes| ((bytes / 5 * 4) >> 20).max(1))
}

/// The limit of `streamlog mcp`, which an assistant starts without being asked, is no higher than this.
const DEFAULT_MAX_MEMORY_SERVER: usize = 2048;

/// Takes `--max-memory <MiB> | none` out of the arguments, wherever it is, and sets the
/// limit of the process: the default, the number given, or none.
fn memory_limit(args: &mut Vec<String>) -> Result<(), String> {
    let mut mib = Some(default_max_memory(streamlog_memory::installed()));
    if args.first().map(String::as_str) == Some("mcp") {
        mib = mib.map(|mib| mib.min(DEFAULT_MAX_MEMORY_SERVER));
    }
    // What stands after `--` is for the program.
    let own = args.iter().position(|a| a == "--").unwrap_or(args.len());
    if let Some(at) = args[..own].iter().position(|a| a == "--max-memory") {
        let value = args[..own].get(at + 1).ok_or("--max-memory needs a value")?.clone();
        mib = match value.as_str() {
            "none" => None,
            _ => match value.parse::<usize>() {
                Ok(n) if n > 0 => Some(n),
                _ => return Err(format!("`{value}` is not a positive number of MiB")),
            },
        };
        args.drain(at..at + 2);
    }
    match mib {
        Some(mib) => {
            let bytes = mib.checked_mul(1 << 20).ok_or("the memory limit is too large")?;
            streamlog_memory::set_limit(Some(bytes));
            streamlog_memory::exit_at_limit(
                5,
                format!("streamlog: resource stop: the memory limit of {mib} MiB is reached (--max-memory)"),
            );
        }
        None => streamlog_memory::set_limit(None),
    }
    Ok(())
}

/// Every command runs on a stack that holds the deepest program the parsers accept
/// (`streamlog_core::deep`).
fn main() -> ExitCode {
    on_panic();
    streamlog_devices::pool::for_all_work();
    streamlog_core::deep(command)
}

/// A reader that closes the output early (`streamlog run p.sl | head -1`) makes the next
/// write fail with a broken pipe, which the printing of the standard library turns into a
/// panic. The command then ends quietly, with the status a shell reports for a process
/// that SIGPIPE ended, 141. Every other panic is reported as before, and, unless it is about printing (a full disk), it
/// is a fault of StreamLog: the first one says where to report it.
fn on_panic() {
    static SAID: Once = Once::new();
    let report = std::panic::take_hook();
    std::panic::set_hook(Box::new(move |info| {
        let payload = info.payload();
        let message = payload
            .downcast_ref::<String>()
            .map(String::as_str)
            .or_else(|| payload.downcast_ref::<&str>().copied())
            .unwrap_or("");
        let broken = message.contains("Broken pipe") || message.contains("(os error 232)");
        let printing = message.starts_with("failed printing to");
        if printing && broken {
            std::process::exit(141);
        }
        report(info);
        if !printing {
            // Not `eprint!`: it panics itself when standard error is closed.
            SAID.call_once(|| drop(std::io::stderr().write_all(please_report().as_bytes())));
        }
    }));
}

/// What follows the message of a fault of StreamLog itself, a panic or an internal error (status 70): where to report it,
/// and the build it happened in.
pub(crate) fn please_report() -> String {
    let version = version();
    format!(
        "streamlog: this is a fault of StreamLog, not of your program. Please report it, with the program if you can:\n  \
         {}/issues/new/choose\n  {}\n",
        env!("CARGO_PKG_REPOSITORY"),
        version.lines().next().unwrap_or_default()
    )
}

fn command() -> ExitCode {
    let mut args: Vec<String> = std::env::args().skip(1).collect();
    if let Err(why) = memory_limit(&mut args) {
        return usage(&why);
    }
    let args: Vec<&str> = args.iter().map(String::as_str).collect();
    // `--help` or `-h` after a command (`streamlog run --help`) asks for the usage too; it
    // was taken for a file name (status 66) before 0.3.0.
    if args.iter().take_while(|a| **a != "--").any(|a| matches!(*a, "--help" | "-h")) {
        println!("{USAGE}");
        return ExitCode::SUCCESS;
    }
    match args.as_slice() {
        ["check", path] => match load_checked(path, true) {
            Ok(_) => {
                println!("{path}: well-formed and well-typed");
                ExitCode::SUCCESS
            }
            Err(code) => code,
        },
        ["fmt", path, rest @ ..] => {
            let prog = match load_program(path) {
                Ok(prog) => prog,
                Err(code) => return code,
            };
            // `--expand` prints the program of §1 that runs, without the operator notation.
            let expand = rest.contains(&"--expand");
            let rest: Vec<&str> = rest.iter().copied().filter(|o| *o != "--expand").collect();
            let formal = |style| {
                if expand { expansion_to_string(&prog, style) } else { program_to_string(&prog, style) }
            };
            let kl1 = if expand { expansion_to_kl1(&prog) } else { program_to_kl1(&prog) };
            let text = match rest.as_slice() {
                [] | ["--formal"] => formal(Style::Unicode),
                ["--ascii"] => formal(Style::Ascii),
                ["--kl1"] => match kl1 {
                    Ok(text) => text,
                    Err(why) => {
                        eprintln!("streamlog: {why}");
                        return ExitCode::from(EX_REJECTED);
                    }
                },
                _ => return usage("unknown option for `fmt`"),
            };
            print!("{text}");
            ExitCode::SUCCESS
        }
        ["run", path, rest @ ..] => {
            let parsed = write::take(rest).and_then(|(rest, writing)| {
                let rest: Vec<&str> = rest.iter().map(String::as_str).collect();
                parse_pim_options(&rest).map(|options| (options, writing))
            });
            match parsed {
                Ok((options, writing)) => pim_run(path, &options, &writing),
                Err(why) => usage(&why),
            }
        }
        ["ref", "run", path, rest @ ..] => match write::take(rest) {
            Ok((rest, writing)) => match parse_run_options(&rest) {
                Ok(options) => ref_run(path, &options, &writing),
                Err(why) => usage(&why),
            },
            Err(why) => usage(&why),
        },
        ["replay", path, record, rest @ ..] => {
            let mut max_steps = 10_000_000usize;
            let mut validating = true;
            let mut i = 0;
            while i < rest.len() {
                match rest[i] {
                    "--no-validate" => validating = false,
                    "--max-steps" => {
                        i += 1;
                        match rest.get(i).and_then(|n| n.parse().ok()) {
                            Some(n) => max_steps = n,
                            None => return usage("--max-steps needs a positive number"),
                        }
                    }
                    other => return usage(&format!("unknown option for `replay`: {other}")),
                }
                i += 1;
            }
            let prog = match load_program(path) {
                Ok(prog) => prog,
                Err(code) => return code,
            };
            let text = match std::fs::read_to_string(record) {
                Ok(text) => text,
                Err(e) => {
                    eprintln!("streamlog: {record}: {e}");
                    return ExitCode::from(66);
                }
            };
            match streamlog_core::deep(|| replay::replay(&prog, &text, max_steps, validating)) {
                Ok(summary) => {
                    println!("{summary}");
                    ExitCode::SUCCESS
                }
                Err(why) => {
                    eprintln!("streamlog: replay failed: {why}");
                    ExitCode::from(1)
                }
            }
        }
        ["ref", "explore", path, rest @ ..] => match parse_explore_options(rest) {
            Ok(options) => explore::explore(path, &options),
            Err(why) => usage(&why),
        },
        ["plan", path, rest @ ..] => match parse_plan_options(rest) {
            Ok(options) => plan::plan(path, &options),
            Err(why) => usage(&why),
        },
        ["explain", path, rest @ ..] => match parse_explain_options(rest) {
            Ok(options) => explain::explain(path, &options),
            Err(why) => usage(&why),
        },
        ["query", path, rest @ ..] => match parse_query_options(rest) {
            Ok(options) => query::query(path, &options),
            Err(why) => usage(&why),
        },
        ["mcp", rest @ ..] => match parse_mcp_options(rest) {
            Ok(options) => mcp::serve(options),
            Err(why) => usage(&why),
        },
        ["test", rest @ ..] => match parse_test_options(rest) {
            Ok(options) => expect::test(&options),
            Err(why) => usage(&why),
        },
        ["conform", rest @ ..] => match parse_conform_options(rest) {
            Ok(options) => conform::conform(&options),
            Err(why) => usage(&why),
        },
        ["bench", rest @ ..] => match parse_bench_options(rest) {
            Ok(options) => bench::bench(&options),
            Err(why) => usage(&why),
        },
        ["devices"] => devices(),
        ["device", "check", name, rest @ ..] => device_check(name, rest),
        ["--version"] | ["-V"] | ["version"] => {
            println!("{}", version());
            ExitCode::SUCCESS
        }
        ["help"] => {
            println!("{USAGE}");
            ExitCode::SUCCESS
        }
        [] => usage("no command given"),
        _ => usage("unknown command"),
    }
}

#[cfg(test)]
mod tests {
    use std::process::Command;

    #[test]
    fn the_memory_limit_is_four_fifths_of_what_there_is() {
        const GIB: usize = 1 << 30;
        let limits = [Some(16 * GIB), Some(GIB / 2), Some(1), None].map(super::default_max_memory);
        assert_eq!(limits, [13_107, 409, 1, 8192]);
    }

    /// The test runs itself again, as a process that panics.
    #[test]
    fn a_crash_says_where_to_report_it() {
        const HOW: &str = "STREAMLOG_TEST_CRASH";
        match std::env::var(HOW).as_deref() {
            Ok("two threads") => {
                super::on_panic();
                let crash = || std::thread::spawn(|| panic!("made for the test")).join();
                assert!(crash().is_err() && crash().is_err());
                return;
            }
            Ok("full disk") => {
                super::on_panic();
                let full = "failed printing to stdout: No space left on device (os error 28)";
                assert!(std::thread::spawn(move || panic!("{full}")).join().is_err());
                return;
            }
            _ => {}
        }
        let stderr = |how: &str| {
            let out = Command::new(std::env::current_exe().unwrap())
                .args(["--exact", "tests::a_crash_says_where_to_report_it", "--nocapture"])
                .env(HOW, how)
                .output()
                .unwrap();
            assert!(out.status.success(), "{out:?}");
            String::from_utf8(out.stderr).unwrap()
        };
        let text = stderr("two threads");
        assert_eq!(text.matches("made for the test").count(), 2, "{text}");
        assert_eq!(text.matches("/StreamLog/issues/new/choose").count(), 1, "said once: {text}");
        assert!(text.contains(concat!("  streamlog ", env!("CARGO_PKG_VERSION"), " (")), "{text}");
        let text = stderr("full disk");
        assert!(text.contains("No space left on device"), "{text}");
        assert!(!text.contains("/issues"), "a full disk is no fault of ours: {text}");
    }
}
