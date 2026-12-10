//! The `streamlog` command line.
//!
//! ```text
//! streamlog check <file>
//! streamlog fmt <file> [--formal | --ascii | --kl1] [--expand]
//! streamlog run <file> [--workers <n>] [--quantum <n>] [--max-tasks <n>] [--trace]
//!                      [--device <name>] [--batch <n>] [--flush <ms> | --flush none]
//! streamlog ref run <file> [--schedule round-robin | random:<seed>] [--max-steps <n>]
//!                          [--trace] [--no-validate]
//! streamlog conform [<directory>] [--machine pim | psi] [--repeats <n>] [--device <name>]
//! streamlog devices
//! streamlog device check <name> [--rounds <n>] [--seed <n>] [--rows <n>]
//! streamlog bench [--rounds <n>] [--depth <n>] [--quantum <n>] [--nodes <n>] [--edges <n>] [--closures <n>]
//!                 [--batches <n>] [--in-flight <n>] [--runs <n>] [--workers <n>]... [--device <name>]...
//! streamlog --version
//! ```
//!
//! Every command takes `--max-memory <MiB> | none` (default 8192): the memory the process
//! may use (`streamlog_memory`). A run that passes seven eighths of it stops with status 5
//! at its next safe point, and any command that reaches the limit itself exits with status
//! 5 at once.
//!
//! `run` executes a program on PIM, the parallel runtime; `ref run` executes it on PSI,
//! the reference machine. On PIM the queries of `@gpu all` are collected into batches of
//! at most `--batch` requests (256), flushed after `--flush` milliseconds (1) or when no
//! task can run, and evaluated on `--device` (`cpu`). None of the three can change what a
//! program does (specification §5: batching must not be observable). With `--device` the
//! device also computes `ext(p)` of the eligible predicates when the program is loaded;
//! without it, `cores` does.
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
//! 66 the file could not be read, 69 the device cannot be used on this machine, 70 an
//! internal check failed.
//!
//! `conform` runs the normative cases of the specification (see [`conform`]); its status
//! is 0 if every case passed and 1 otherwise. `devices` lists the devices and says which
//! of them this machine has. `device check` runs the device conformance tests of
//! `docs/device-abi.md` on one device: every primitive against `cpu`, bit for bit, whole
//! batches against the definition of an answer, and `ext(p)` of generated rules against
//! the definition of the least model; its status is 0 if the device passed, 1 if it
//! differs, and 69 if this machine does not have it. `bench` measures inference rates
//! (see [`bench`]); it checks the counts it reports and asserts nothing about speed.

mod bench;
mod conform;

use std::io::{self, BufRead, Write};
use std::process::ExitCode;
use std::time::Duration;
use streamlog_check::{Checker, Delta, Gamma, elaborate};
use streamlog_core::{Label, Outcome, Program, Style, Symbol, Term, expansion_to_string, program_to_string};
use streamlog_pim::{Config, Event, Policy, Stop};
use streamlog_psi::{
    End, Environment, Fired, Machine, Schedule, State, deadlock_report, interruption_report, run, validate,
};
use streamlog_syntax::{Syntax, expansion_to_kl1, load, parse_written_value, program_to_kl1};

const USAGE: &str = "usage:
  streamlog check <file>
  streamlog fmt <file> [--formal | --ascii | --kl1] [--expand]
  streamlog run <file> [--workers <n>] [--quantum <n>] [--max-tasks <n>] [--trace]
                       [--device <name>] [--batch <n>] [--flush <ms> | --flush none]
  streamlog ref run <file> [--schedule round-robin | random:<seed>] [--max-steps <n>] [--trace] [--no-validate]
  streamlog conform [<directory>] [--machine pim | psi] [--repeats <n>] [--device <name>]
  streamlog devices
  streamlog device check <name> [--rounds <n>] [--seed <n>] [--rows <n>]
  streamlog bench [--rounds <n>] [--depth <n>] [--quantum <n>] [--nodes <n>] [--edges <n>] [--closures <n>]
                  [--batches <n>] [--in-flight <n>] [--runs <n>] [--workers <n>]... [--device <name>]...
  streamlog --version

Every command takes --max-memory <MiB> | none (default 8192): the memory the process may
use. A run that passes seven eighths of it stops with status 5, and so does any command
that reaches the limit itself.

A file ending in .kl1 is read in the KL1-flavoured syntax, any other file in the formal syntax.
`run` executes the program on the parallel runtime, `ref run` on the reference machine.
Both read inputs from standard input, one per line, as `c?v` or `c v`, whenever the run is waiting.
`run` evaluates the queries of `@gpu all` in batches on a device (default: cpu); see `streamlog devices`.
`conform` runs the cases of the specification in a conformance directory (default: ./conformance) on a machine.
`device check` runs the device conformance tests on one device.
`bench` measures inference rates (LIPS): the pure engine top-down, one `all` and one `once` searched by all workers, and
ext(p) bottom-up on each device; and batches of bulk requests, several at a time, on each device.";

const EX_USAGE: u8 = 64;
const EX_REJECTED: u8 = 65;
const EX_NOINPUT: u8 = 66;
const EX_UNAVAILABLE: u8 = 69;
const EX_INTERNAL: u8 = 70;

fn usage(why: &str) -> ExitCode {
    eprintln!("streamlog: {why}\n{USAGE}");
    ExitCode::from(EX_USAGE)
}

/// Reads, parses, elaborates and checks a program: what runs is the program of §1, with the
/// operator notation of the source expanded. On failure the diagnostics have been printed.
fn load_program(path: &str) -> Result<Program, ExitCode> {
    let src = std::fs::read_to_string(path).map_err(|e| {
        eprintln!("streamlog: {path}: {e}");
        ExitCode::from(EX_NOINPUT)
    })?;
    let mut prog = load(&src, Syntax::of_path(path)).map_err(|diags| {
        for d in diags {
            eprintln!("{path}:{d}");
        }
        ExitCode::from(EX_REJECTED)
    })?;
    elaborate(&mut prog).map_err(|errors| {
        for e in errors {
            eprintln!("{path}: {e}");
        }
        ExitCode::from(EX_REJECTED)
    })?;
    Ok(prog)
}

/// The environment of a run: one input per line of standard input.
struct Lines<'p> {
    prog: &'p Program,
    lines: io::Lines<io::StdinLock<'static>>,
}

impl Environment for Lines<'_> {
    fn input(&mut self, receiving: &[Symbol]) -> Option<(Symbol, Term)> {
        self.next_input(receiving)
    }
}

impl Lines<'_> {
    /// The next well-formed input for a channel on which a task is receiving; `None` at
    /// the end of standard input.
    fn next_input(&mut self, receiving: &[Symbol]) -> Option<(Symbol, Term)> {
        loop {
            // End of input: the environment has gone, and the run is ended from outside.
            let line = self.lines.next()?.ok()?;
            let line = line.trim();
            if line.is_empty() || line.starts_with('%') {
                continue;
            }
            let Some((c, v)) = line.split_once('?').or_else(|| line.split_once(char::is_whitespace)) else {
                eprintln!("streamlog: input `{line}` ignored: expected `c?v` or `c v`");
                continue;
            };
            let c = Symbol::new(c.trim());
            let Some(payload) = self.prog.ext_payload(&c) else {
                eprintln!("streamlog: input `{line}` ignored: `{c}` is not an environment channel");
                continue;
            };
            if !receiving.contains(&c) {
                eprintln!("streamlog: input `{line}` ignored: no task is receiving on `{c}`");
                continue;
            }
            // R-IN: the environment may supply only values of the payload type (§3.2), read
            // at that type (§1.2): `4/2` is an input for a `rat` channel and not for an `int`
            // one.
            let value = match parse_written_value(self.prog, v.trim()) {
                Ok(value) => value,
                Err(d) => {
                    eprintln!("streamlog: input `{line}` ignored: {d}");
                    continue;
                }
            };
            if let Err(why) = Checker::new(self.prog).check(&Gamma::new(), &Delta::new(), &value, payload) {
                eprintln!(
                    "streamlog: input `{line}` ignored: `{c}` carries {payload}, and `{}` is not a value of that type (§1.2, §3.2): {why}",
                    v.trim()
                );
                continue;
            }
            return Some((c, value.strip()));
        }
    }
}

struct RunOptions {
    schedule: Schedule,
    max_steps: usize,
    trace: bool,
    validating: bool,
}

fn parse_run_options(args: &[String]) -> Result<RunOptions, String> {
    let mut options =
        RunOptions { schedule: Schedule::RoundRobin, max_steps: usize::MAX, trace: false, validating: true };
    let mut i = 0;
    while i < args.len() {
        match args[i].as_str() {
            "--trace" => options.trace = true,
            "--no-validate" => options.validating = false,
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

fn ref_run(path: &str, options: &RunOptions) -> ExitCode {
    let prog = match load_program(path) {
        Ok(prog) => prog,
        Err(code) => return code,
    };
    let machine = match Machine::new(&prog) {
        Ok(machine) => machine,
        Err(why) => {
            eprintln!("streamlog: {why}");
            return ExitCode::from(EX_INTERNAL);
        }
    };
    let mut state = machine.initial();
    let mut errors = false;
    let trace = options.trace;
    let validating = options.validating;
    let mut observe = |s: &State, fired: &Fired| -> Result<(), String> {
        match &fired.label {
            Label::Out(..) => {
                println!("{}", fired.label);
                let _ = io::stdout().flush();
            }
            Label::Err(_) => {
                errors = true;
                if trace {
                    println!("{}", fired.label);
                } else {
                    eprintln!("{}", fired.label);
                }
            }
            Label::In(..) if trace => println!("{}", fired.label),
            _ => {}
        }
        if validating {
            validate(&machine, s).map_err(|why| {
                format!("configuration typing fails after {:?} of task {}: {why}", fired.rule, fired.actor)
            })?;
        }
        Ok(())
    };
    let mut env = Lines { prog: &prog, lines: io::stdin().lock().lines() };
    let result = run(&machine, &mut state, &options.schedule, &mut env, options.max_steps, &mut observe);
    let _ = io::stdout().flush();
    match result {
        Err(why) => {
            eprintln!("streamlog: internal error: {why}");
            ExitCode::from(EX_INTERNAL)
        }
        Ok((_, End::Halted(outcome))) => {
            if trace {
                println!("{}", Label::Halt(outcome));
            }
            match (outcome, errors) {
                (Outcome::Completed, false) => ExitCode::from(0),
                (Outcome::Completed, true) => {
                    eprintln!("streamlog: completed with errors");
                    ExitCode::from(1)
                }
                (Outcome::Deadlocked, _) => {
                    eprint!("streamlog: {}", deadlock_report(&state));
                    ExitCode::from(if errors { 3 } else { 2 })
                }
            }
        }
        Ok((_, End::Waiting)) => {
            eprint!(
                "streamlog: terminated at the end of input; {}",
                interruption_report(&machine, &state, errors)
            );
            ExitCode::from(4)
        }
        Ok((_, End::Budget)) => {
            eprint!(
                "streamlog: resource stop: the limit of {} steps was reached; {}",
                options.max_steps,
                interruption_report(&machine, &state, errors)
            );
            ExitCode::from(5)
        }
        Ok((_, End::Deep)) => {
            eprint!(
                "streamlog: resource stop: the process of a task, or a goal of its search, nests more than {} levels; {}",
                streamlog_psi::MAX_TASK_NESTING,
                interruption_report(&machine, &state, errors)
            );
            ExitCode::from(5)
        }
        Ok((_, End::Memory)) => {
            eprint!(
                "streamlog: resource stop: the memory in use passed seven eighths of the limit of {} MiB (--max-memory); {}",
                streamlog_memory::limit().unwrap_or(0) >> 20,
                interruption_report(&machine, &state, errors)
            );
            ExitCode::from(5)
        }
    }
}

struct PimOptions {
    config: Config,
    trace: bool,
    /// The device of the batches, if one was named.
    device: Option<String>,
}

fn parse_pim_options(args: &[&str]) -> Result<PimOptions, String> {
    let mut options = PimOptions { config: Config::default(), trace: false, device: None };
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
                if !streamlog_devices::NAMES.contains(name) {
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

fn pim_run(path: &str, options: &PimOptions) -> ExitCode {
    let prog = match load_program(path) {
        Ok(prog) => prog,
        Err(code) => return code,
    };
    // A device that was asked for and cannot be used ends the run before it starts. A
    // device that fails later is made up for on the CPU, with a diagnostic: when it
    // computes the extensions here, and for a batch it fails on during the run.
    let loaded = match &options.device {
        None => streamlog_pim::load(&prog),
        Some(device) => {
            if let Err(why) = streamlog_devices::probe(device) {
                eprintln!("streamlog: the device `{device}` cannot be used: {why}");
                return ExitCode::from(EX_UNAVAILABLE);
            }
            let on_device = streamlog_pim::load_with(&prog, &|rules| {
                streamlog_devices::extensions(device, rules).map(|evaluation| evaluation.ext)
            });
            on_device.or_else(|why| {
                eprintln!(
                    "streamlog: the device `{device}` did not compute the extensions ({why}); they were \
                     computed on the CPU"
                );
                streamlog_pim::load(&prog)
            })
        }
    };
    let code = match loaded {
        Ok(code) => code,
        Err(why) => {
            eprintln!("streamlog: {why}");
            return ExitCode::from(EX_INTERNAL);
        }
    };
    let mut config = options.config.clone();
    if let Some(device) = &options.device {
        match streamlog_devices::engine(device, &code.extensions()) {
            Ok(engine) => config.engine = Some(engine),
            Err(why) => {
                eprintln!("streamlog: the device `{device}` cannot be used: {why}");
                return ExitCode::from(EX_UNAVAILABLE);
            }
        }
    }
    let mut env = Lines { prog: &prog, lines: io::stdin().lock().lines() };
    let mut machine = streamlog_pim::Machine::start(code, config);
    let trace = options.trace;
    let mut told = 0;
    loop {
        // What a device failed on, once each, as it happens.
        let diagnostics = machine.device_diagnostics();
        for diagnostic in &diagnostics[told.min(diagnostics.len())..] {
            eprintln!("streamlog: {diagnostic}");
        }
        told = diagnostics.len();
        // The run is not timed: the host waits for the next event as long as it takes.
        match machine.wait_event() {
            Event::Label(label) => match &label {
                Label::Err(_) if !trace => eprintln!("{label}"),
                _ => {
                    println!("{label}");
                    let _ = io::stdout().flush();
                }
            },
            // Quiescent: only the environment can move the program on.
            Event::Quiescent => match env.next_input(&machine.receiving()) {
                Some((c, v)) => match machine.offer(&c, &v) {
                    Ok(()) if trace => println!("{}", Label::In(c, v)),
                    Ok(()) => {}
                    Err(why) => eprintln!("streamlog: input ignored: {why}"),
                },
                // End of input: the environment has gone, and the run is ended from outside.
                None => {
                    eprint!("streamlog: terminated at the end of input; {}", machine.interrupt());
                    return ExitCode::from(4);
                }
            },
            Event::Halt(outcome) => {
                let errors = machine.census().errors;
                if trace {
                    println!("{}", Label::Halt(outcome));
                }
                return match (outcome, errors) {
                    (Outcome::Completed, false) => ExitCode::from(0),
                    (Outcome::Completed, true) => {
                        eprintln!("streamlog: completed with errors");
                        ExitCode::from(1)
                    }
                    (Outcome::Deadlocked, _) => {
                        eprint!("streamlog: {}", machine.deadlock_report());
                        ExitCode::from(if errors { 3 } else { 2 })
                    }
                };
            }
            Event::Stopped(Stop::Resource(why)) => {
                eprint!("streamlog: resource stop: {why}; {}", machine.interrupt());
                return ExitCode::from(5);
            }
            Event::Stopped(Stop::Fault(why)) => {
                eprintln!("streamlog: internal error: {why}");
                return ExitCode::from(EX_INTERNAL);
            }
        }
    }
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
                if !streamlog_devices::NAMES.contains(name) {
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
    for name in streamlog_devices::NAMES {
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
    if !streamlog_devices::NAMES.contains(&name) {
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
            println!(
                "ok    {n} rounds from seed {seed}, inputs of up to {rows} rows: every primitive agrees with \
                 `cpu` bit for bit, every batch and every ext(p) with its definition ({:.1} s)",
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

fn parse_bench_options(args: &[&str]) -> Result<bench::Options, String> {
    let mut options = bench::Options::default();
    let mut i = 0;
    while i < args.len() {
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
            "--workers" => options.workers.push(number()?),
            "--quantum" => options.quantum = Some(number()?.min(u32::MAX as usize) as u32),
            "--device" if streamlog_devices::NAMES.contains(value) => options.devices.push(value.to_string()),
            "--device" => return Err(format!("there is no device `{value}`")),
            other => return Err(format!("unknown option `{other}`")),
        }
        i += 2;
    }
    Ok(options)
}

/// The version line: the version of this build, its stage (alpha while the major version is
/// 0), the commit it was built from, the specification it implements, and the devices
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
        "streamlog {version} ({stage}), commit {}, specification v0.10.1\ndevices built in: {}",
        env!("STREAMLOG_COMMIT"),
        streamlog_devices::built_in().join(", ")
    )
}

/// The allocator counts the bytes in use, so that the process keeps to `--max-memory`.
#[global_allocator]
static MEMORY: streamlog_memory::Counting = streamlog_memory::Counting;

/// The memory limit without `--max-memory`, in MiB.
const DEFAULT_MAX_MEMORY: usize = 8192;

/// Takes `--max-memory <MiB> | none` out of the arguments, wherever it is, and sets the
/// limit of the process: the default, the number given, or none.
fn memory_limit(args: &mut Vec<String>) -> Result<(), String> {
    let mut mib = Some(DEFAULT_MAX_MEMORY);
    if let Some(at) = args.iter().position(|a| a == "--max-memory") {
        let value = args.get(at + 1).ok_or("--max-memory needs a value")?.clone();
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
    streamlog_core::deep(command)
}

fn command() -> ExitCode {
    let mut args: Vec<String> = std::env::args().skip(1).collect();
    if let Err(why) = memory_limit(&mut args) {
        return usage(&why);
    }
    let args: Vec<&str> = args.iter().map(String::as_str).collect();
    match args.as_slice() {
        ["check", path] => match load_program(path) {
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
        ["run", path, rest @ ..] => match parse_pim_options(rest) {
            Ok(options) => pim_run(path, &options),
            Err(why) => usage(&why),
        },
        ["ref", "run", path, rest @ ..] => {
            let rest: Vec<String> = rest.iter().map(|s| s.to_string()).collect();
            match parse_run_options(&rest) {
                Ok(options) => ref_run(path, &options),
                Err(why) => usage(&why),
            }
        }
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
        ["help"] | ["--help"] | ["-h"] => {
            println!("{USAGE}");
            ExitCode::SUCCESS
        }
        [] => usage("no command given"),
        _ => usage("unknown command"),
    }
}
