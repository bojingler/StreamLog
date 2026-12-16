//! `streamlog conform`: the normative cases of the specification, read from a conformance
//! directory and run on one of the two machines.
//!
//! | Group | Specification | How a case is run |
//! | --- | --- | --- |
//! | N | §2.6 | The checker's verdict, and for a rejection its reason |
//! | examples | §3.8–§3.10 | Uncontrolled: every run produces the trace |
//! | B | §5.3 | Uncontrolled: every run produces the trace |
//! | S | §5.2 | Uncontrolled |
//! | C | none: this implementation's cases on the contract of §5 | Uncontrolled |
//! | G | §5.1 | Controlled, with the default script or the scripts of the case, and uncontrolled |
//! | O | none: the front end's operator and list notation (§6, item 15) | The expansion, the verdict, uncontrolled runs, and `fmt`, in both syntaxes |
//!
//! On the parallel runtime the requests of `@gpu all` are batched and evaluated on a
//! device (`--device`, by default `cpu`). Every run then also keeps the batch record of
//! §5.1 and is checked against it: a case that names a batch-shape set runs each of its
//! scripts twice, in the shared and in the separate shape; every other controlled run is
//! in the separate shape; the uncontrolled runs force nothing, so the flush conditions
//! fire by themselves. A device that fails, so that a batch had to be evaluated
//! elsewhere, fails the case: the answer was right, and the device was not the one tested.
//! With `--device`, the device also computes `ext(p)` of every program when it is loaded,
//! and a failure there fails the case too.
//!
//! "Every run" means every interleaving on the reference machine, which explores them all,
//! and a set of runs with one to sixteen workers and turns of varied length on the parallel
//! runtime, whose scheduling is its own. A case whose script ends in `stop` never ends by
//! itself: the reference machine runs it under its round-robin scheduler.

use std::fs;
use std::path::{Path, PathBuf};
use std::process::ExitCode;
use std::sync::Arc;
use std::time::Duration;
use streamlog_check::elaborate;
use streamlog_core::{Label, Program, Style, canonical_to_string, program_to_string};
use streamlog_delta::Engine;
use streamlog_harness::{
    Controlled, Item, Query, Shape, SharedLog, TestLog, check_record, parse_controlled, parse_queries,
    parse_script, run_default, run_script, run_uncontrolled,
};
use streamlog_pim::Batching;
use streamlog_pim::code::Code;
use streamlog_syntax::{Diag, Syntax, load_in, program_to_kl1};

/// The machine the cases are run on.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Target {
    /// The reference machine.
    Psi,
    /// The parallel runtime.
    Pim,
}

pub struct Options {
    pub target: Target,
    pub dir: PathBuf,
    /// On the parallel runtime: the number of runs with turns of random length, per number
    /// of workers.
    pub repeats: u64,
    /// On the parallel runtime: the device that evaluates the batches of `@gpu all`.
    pub device: String,
    /// Whether the device also computes `ext(p)` when a program is loaded. Without it the
    /// runtime computes the extensions on the CPU, as a run without `--device` does.
    pub device_extensions: bool,
}

impl Default for Options {
    fn default() -> Options {
        Options {
            target: Target::Pim,
            dir: PathBuf::from("conformance"),
            repeats: 4,
            device: "cpu".into(),
            device_extensions: false,
        }
    }
}

const OPERATORS: [&str; 3] = ["all", "tabled all", "@gpu all"];
/// The binders the single-component cases of §5.1 are written under.
const PREFIX: &str = "(∃s:set(node)) (∃sb:set(boxed)) (∃bset:set(node)) (∃sp:set(pair(node, node))) (∃ss:set(string)) (∃w:string) (∃x:node) (∃y:node) (∃z:node)";
/// The binders the cases G22–G33 of §5.1 (specification v0.12) are written under, besides
/// [`PREFIX`]: their sets of pairs with numbers and of numbers, and their variables `n`,
/// `m` and `k` (`bulk/cases-v012.txt`).
const PREFIX_V012: &str = "(∃sn:set(pair(node, int))) (∃si:set(int)) (∃n:int) (∃m:node) (∃k:int)";
/// The bound on the exploration of the reference machine, in states.
const STATES: usize = 2_000_000;
/// The bound on a run of the reference machine under its fair scheduler, in transitions.
const STEPS: usize = 100_000;
/// How long a run of the parallel runtime may go without an observation (§5.1).
const WATCHDOG: Duration = Duration::from_secs(30);

/// The value of the directive `% key: value` of a case file.
fn directive(src: &str, key: &str) -> Option<String> {
    src.lines().find_map(|l| l.strip_prefix(&format!("% {key}:")).map(|v| v.trim().to_string()))
}

/// The directives `% key NAME: value` of a case file, in order.
fn named(src: &str, key: &str) -> Vec<(String, String)> {
    src.lines()
        .filter_map(|l| l.strip_prefix(&format!("% {key} ")))
        .filter_map(|l| l.split_once(':'))
        .map(|(name, value)| (name.trim().to_string(), value.trim().to_string()))
        .collect()
}

/// The rows `name | what | P₀ | script` of a case table, as (name, P₀, script).
fn rows(table: &str) -> Result<Vec<(String, String, String)>, String> {
    table
        .lines()
        .filter(|l| !l.starts_with('%') && !l.trim().is_empty())
        .map(|l| match l.split(" | ").collect::<Vec<_>>().as_slice() {
            [name, _, p0, script] => {
                Ok((name.trim().to_string(), p0.trim().to_string(), script.trim().to_string()))
            }
            _ => Err(format!("malformed case row: {l}")),
        })
        .collect()
}

/// The operators a bulk case is run with.
fn operators(name: &str, program: &str) -> Vec<&'static str> {
    if !program.contains("OP") {
        vec![""] // G16: written with `all`
    } else if name == "G11" || name == "G24" || name == "G32" {
        vec!["tabled all", "@gpu all"] // no completed trace under `all` (Theorem 4(c))
    } else {
        OPERATORS.to_vec()
    }
}

/// Parses, elaborates and checks a program; `Err` carries every diagnostic. `file` is the
/// file it comes from, which its include lines are relative to, if it may include files.
fn checked(src: &str, syntax: Syntax, file: Option<&Path>) -> Result<Program, Vec<String>> {
    let mut prog = read(src, syntax, file)?;
    elaborate(&mut prog).map_err(|es| es.iter().map(ToString::to_string).collect::<Vec<_>>())?;
    Ok(prog)
}

/// Parses and lowers a program; a diagnostic about an included file names it.
fn read(src: &str, syntax: Syntax, file: Option<&Path>) -> Result<Program, Vec<String>> {
    let shown = |d: &Diag| if d.file.is_some() { d.located("") } else { d.to_string() };
    load_in(src, syntax, file).map(|(prog, _)| prog).map_err(|ds| ds.iter().map(shown).collect())
}

/// A program of a case, ready to run on the target.
struct Subject<'o> {
    options: &'o Options,
    prog: Program,
    /// The compiled program, on the parallel runtime.
    code: Option<Arc<Code>>,
    /// The engine on the device of the run, on the parallel runtime.
    engine: Option<Arc<dyn Engine>>,
}

/// How many physical batches a set of runs formed, and of how many requests.
#[derive(Default)]
struct Batches {
    batches: usize,
    requests: usize,
}

impl Batches {
    fn add(&mut self, log: &TestLog) {
        self.batches += log.batches.len();
        self.requests += log.batches.iter().map(|b| b.requests.len()).sum::<usize>();
    }

    fn summary(&self, device: &str) -> String {
        match self.batches {
            0 => String::new(),
            1 => format!("; 1 batch of {} on {device}", self.requests),
            n => format!("; {n} batches, {} requests on {device}", self.requests),
        }
    }
}

impl<'o> Subject<'o> {
    fn new(
        options: &'o Options,
        src: &str,
        syntax: Syntax,
        file: Option<&Path>,
    ) -> Result<Subject<'o>, String> {
        let prog =
            checked(src, syntax, file).map_err(|ds| format!("the program is rejected: {}", ds.join("; ")))?;
        let code = match options.target {
            Target::Psi => None,
            Target::Pim if options.device_extensions => Some(
                streamlog_pim::load_with(&prog, &|rules| {
                    streamlog_devices::extensions(&options.device, rules).map(|evaluation| evaluation.ext)
                })
                .map_err(|why| format!("the extensions on the device `{}`: {why}", options.device))?,
            ),
            Target::Pim => Some(streamlog_pim::load(&prog)?),
        };
        let engine = match &code {
            None => None,
            Some(code) => Some(
                streamlog_devices::engine(&options.device, &code.extensions())
                    .map_err(|why| format!("the device `{}` cannot be used: {why}", options.device))?,
            ),
        };
        Ok(Subject { options, prog, code, engine })
    }

    /// The record of a run on the parallel runtime, checked: its grouping and timing are
    /// those of the shape, every batch ran on the device of the run (on `xpu`, on one of
    /// its members), and the device did not fail.
    fn recorded(
        &self,
        log: Option<TestLog>,
        diagnostics: Vec<String>,
        shape: &Shape,
    ) -> Result<TestLog, String> {
        if let Some(failure) = diagnostics.first() {
            return Err(format!("the device failed: {failure}"));
        }
        let log = log.ok_or("the run kept no batch record")?;
        check_record(&log, shape).map_err(|failure| format!("{failure}\n{log}"))?;
        let devices = match self.options.device.as_str() {
            "xpu" => streamlog_devices::xpu_members(),
            device => vec![device],
        };
        if let Some(batch) = log.batches.iter().find(|b| !devices.contains(&b.device.as_str())) {
            return Err(format!(
                "batch {} was evaluated on `{}`, not on {}",
                batch.id,
                batch.device,
                devices.iter().map(|d| format!("`{d}`")).collect::<Vec<_>>().join(" or ")
            ));
        }
        Ok(log)
    }

    /// The configurations a case is run under on the parallel runtime.
    fn configs(&self) -> Vec<streamlog_pim::Config> {
        use streamlog_pim::Config;
        let mut out = Vec::new();
        for workers in [1, 2, 4, 16] {
            let base = Config { workers, engine: self.engine.clone(), ..Config::default() };
            out.push(base.clone());
            out.push(Config { quantum: 1, ..base.clone() });
            for seed in 0..self.options.repeats {
                out.push(Config {
                    quantum: 2 + (seed as u32 * 13) % 60,
                    jitter: Some(seed * 31 + workers as u64),
                    ..base.clone()
                });
            }
        }
        out
    }

    /// The uncontrolled harness (§5.2): every run produces exactly `script`. `Ok` says how
    /// much was run.
    fn uncontrolled(&self, script: &str) -> Result<String, String> {
        let items = parse_script(&self.prog, script)?;
        match &self.code {
            None => {
                let machine = streamlog_psi::Machine::new(&self.prog)?;
                if matches!(items.last(), Some(Item::Stop)) {
                    return fair_run(&machine, &items);
                }
                let coverage =
                    streamlog_psi::check_script(&machine, machine.initial(), &items, STATES, true)?;
                Ok(format!("every interleaving ({} states)", coverage.states))
            }
            Some(code) => {
                let configs = self.configs();
                let mut batches = Batches::default();
                for config in configs.iter().cloned() {
                    let what = format!(
                        "with {} worker(s), quantum {}, jitter {:?}",
                        config.workers, config.quantum, config.jitter
                    );
                    // Nothing is forced here: the flush conditions of §5 fire by themselves.
                    let config = streamlog_pim::Config { record: Some(SharedLog::new()), ..config };
                    let mut run = streamlog_pim::UncontrolledRun::new(code.clone(), config);
                    run.watchdog = WATCHDOG;
                    run_uncontrolled(&mut run, &items).map_err(|e| format!("{what}: {e}"))?;
                    let machine = run.machine();
                    let log = self
                        .recorded(machine.test_log(), machine.device_diagnostics(), &Shape::Free)
                        .map_err(|e| format!("{what}: {e}"))?;
                    batches.add(&log);
                }
                Ok(format!("{} runs{}", configs.len(), batches.summary(&self.options.device)))
            }
        }
    }

    /// Runs `f` on the program under the controlled harness (§5.1), with the components
    /// labelled in textual order. On the parallel runtime the requests of `@gpu all` are
    /// grouped as `batching` says, and the batch record must show `shape`.
    fn controlled<R>(
        &self,
        labels: &[&str],
        batching: Batching,
        shape: &Shape,
        f: impl FnOnce(&mut dyn Controlled) -> Result<R, String>,
    ) -> Result<(R, String), String> {
        match &self.code {
            None => {
                let machine = streamlog_psi::Machine::new(&self.prog)?;
                Ok((f(&mut streamlog_psi::ControlledRun::new(&machine, labels)?)?, String::new()))
            }
            Some(code) => {
                let mut run =
                    streamlog_pim::ControlledRun::on(code.clone(), labels, batching, self.engine.clone())?;
                let result = f(&mut run)?;
                let log = self.recorded(run.test_log(), run.device_diagnostics(), shape)?;
                let mut batches = Batches::default();
                batches.add(&log);
                Ok((result, batches.summary(&self.options.device)))
            }
        }
    }

    /// The default script of the controlled harness, with every request in a batch of
    /// its own. Returns the trace and what was batched.
    fn default_script(
        &self,
        labels: &[&str],
        before: &[streamlog_harness::Step],
    ) -> Result<(String, String), String> {
        let (run, batched) =
            self.controlled(labels, Batching::Separate, &Shape::Separate(vec![]), |machine| {
                run_default(machine, before)
            })?;
        Ok((run.trace(), batched))
    }

    /// The events a script of the uncontrolled harness requires, as the controlled harness
    /// prints a trace.
    fn events(&self, script: &str) -> Result<String, String> {
        let items = parse_script(&self.prog, script)?;
        Ok(items.iter().map(ToString::to_string).collect::<Vec<_>>().join(" "))
    }
}

/// A case that never ends, on the reference machine: under round-robin scheduling the
/// events of the script occur, in order, within the step bound.
fn fair_run(machine: &streamlog_psi::Machine<'_>, items: &[Item]) -> Result<String, String> {
    let mut expected: Vec<&Label> = Vec::new();
    for item in &items[..items.len() - 1] {
        match item {
            Item::Event(label) => expected.push(label),
            other => return Err(format!("`{other}` before `stop` is not supported in a fair run")),
        }
    }
    let mut state = machine.initial();
    let mut seen = 0;
    let mut steps = 0usize;
    let mut observe = |s: &streamlog_psi::State, f: &streamlog_psi::Fired| -> Result<(), String> {
        streamlog_psi::validate(machine, s)?;
        steps += 1;
        if f.label.is_visible() {
            if expected.get(seen) != Some(&&f.label) {
                return Err(format!("unexpected event `{}`", f.label));
            }
            seen += 1;
        }
        // The harness stops the run when it has seen the events.
        if seen == expected.len() { Err("stop".into()) } else { Ok(()) }
    };
    let result = streamlog_psi::run(
        machine,
        &mut state,
        &streamlog_psi::Schedule::RoundRobin,
        &mut streamlog_psi::Silent,
        STEPS,
        &mut observe,
    );
    match result {
        Err(stop) if stop == "stop" => Ok(format!("round-robin, stopped after {steps} transitions")),
        Err(why) => Err(why),
        Ok((_, streamlog_psi::End::Budget)) => {
            Err(format!("the events did not occur within {STEPS} transitions under round-robin"))
        }
        Ok((trace, end)) => {
            Err(format!("the run ended ({end:?}) with `{}`", streamlog_psi::show_trace(&trace)))
        }
    }
}

struct Report {
    cases: usize,
    failed: usize,
    /// Cases of what specification v0.12 adds, which this machine does not run yet (W5).
    deferred: usize,
}

impl Report {
    fn not_yet(&mut self, name: &str) {
        self.deferred += 1;
        println!("--    {name:<42} not yet run on this machine (specification v0.12)");
    }

    fn case(&mut self, name: &str, result: Result<String, String>) {
        self.cases += 1;
        match result {
            Ok(how) => println!("ok    {name:<42} {how}"),
            Err(why) => {
                self.failed += 1;
                println!("FAIL  {name:<42} {why}");
            }
        }
    }
}

struct Suite<'o> {
    options: &'o Options,
    report: Report,
}

impl Suite<'_> {
    /// Whether this machine runs a case of what specification v0.12 adds, the program `src`
    /// with the operator `op` (empty for a case without one): the reference machine runs
    /// them all (since 0.2.24); the parallel runtime runs negated calls and aggregates in its
    /// pure engine (since 0.2.25), `tabled all` over the predicates that only v0.12 makes
    /// eligible (since 0.2.26), and `@gpu all` over those with negated calls (since 0.2.28)
    /// and with aggregates and computed values (since 0.2.29), but not yet over those with
    /// relation positions (W5, slice 4).
    fn runs_v012(&self, op: &str, src: &str) -> bool {
        self.options.target == Target::Psi
            || op != "@gpu all"
            || streamlog_syntax::load_formal(src)
                .is_ok_and(|prog| streamlog_check::gpu_query_with_relation_positions(&prog).is_none())
    }

    /// The fixtures, one after the other.
    fn fixtures(&self, names: &[&str]) -> Result<String, String> {
        let mut out = String::new();
        for name in names {
            out.push_str(&self.read(name)?);
            out.push('\n');
        }
        Ok(out)
    }

    fn read(&self, name: &str) -> Result<String, String> {
        let path = self.options.dir.join(name);
        streamlog_syntax::read_source(&path).map_err(|e| format!("{}: {e}", path.display()))
    }

    fn files(&self, dir: &str) -> Result<Vec<PathBuf>, String> {
        let path = self.options.dir.join(dir);
        let mut out: Vec<PathBuf> = fs::read_dir(&path)
            .map_err(|e| format!("{}: {e}", path.display()))?
            .filter_map(|entry| entry.ok().map(|e| e.path()))
            .filter(|p| p.extension().is_some_and(|x| x == "sl" || x == "kl1"))
            .collect();
        out.sort();
        Ok(out)
    }

    fn subject(&self, src: &str) -> Result<Subject<'_>, String> {
        Subject::new(self.options, src, Syntax::Formal, None)
    }

    /// N1–N18 (§2.6): the verdict of the checker, and the reason of a rejection.
    fn static_cases(&mut self) -> Result<(), String> {
        for path in self.files("static")? {
            let src = streamlog_syntax::read_source(&path).map_err(|e| format!("{}: {e}", path.display()))?;
            let name = directive(&src, "case").unwrap_or_else(|| file_name(&path));
            let result = match (directive(&src, "expect").as_deref(), checked(&src, Syntax::Formal, None)) {
                (Some("accept"), Ok(_)) => Ok("accepted".to_string()),
                (Some("accept"), Err(ds)) => Err(format!("rejected: {}", ds.join("; "))),
                (Some("reject"), Ok(_)) => Err("accepted, but the specification rejects it".to_string()),
                (Some("reject"), Err(ds)) => match directive(&src, "reason") {
                    Some(reason) if ds.iter().any(|d| d.contains(&reason)) => {
                        Ok(format!("rejected: {reason}"))
                    }
                    Some(reason) => {
                        Err(format!("rejected, but not because of `{reason}`: {}", ds.join("; ")))
                    }
                    None => Err("the case file gives no reason".to_string()),
                },
                _ => Err("the case file has no `% expect:` directive".to_string()),
            };
            self.report.case(&name, result);
        }
        Ok(())
    }

    /// O1–O37: the operator and list notation, patterns and clause sets of the front end
    /// (§6, item 15). A case is judged in its own syntax, and, if the front end reads it,
    /// printed in the other syntax with its notation, read back and judged again. A case expects a rejection
    /// with its reason, or an expansion (`% expands-to:`, a program of §1 compared up to
    /// the names of variables) and runs (`% events:`); `fmt` must read back to itself.
    fn notation(&mut self) -> Result<(), String> {
        for path in self.files("notation")? {
            if file_name(&path).ends_with(".core.sl") {
                continue;
            }
            let src = streamlog_syntax::read_source(&path).map_err(|e| format!("{}: {e}", path.display()))?;
            let name = directive(&src, "case").unwrap_or_else(|| file_name(&path));
            let result = self.notation_case(&src, &path);
            self.report.case(&name, result);
        }
        Ok(())
    }

    fn notation_case(&self, src: &str, path: &Path) -> Result<String, String> {
        // A case may include files, from `notation/include/` (O38-O40); the case printed in
        // the other syntax reads them from the same place.
        let syntax = Syntax::of_path(&path.to_string_lossy());
        let dir = Some(path);
        let print = |prog: &Program, syntax: Syntax| match syntax {
            Syntax::Formal => Ok(program_to_string(prog, Style::Unicode)),
            Syntax::Kl1 => program_to_kl1(prog),
        };
        let other = match syntax {
            Syntax::Formal => Syntax::Kl1,
            Syntax::Kl1 => Syntax::Formal,
        };
        let mut variants = vec![(src.to_string(), syntax)];
        if let Ok(prog) = read(src, syntax, dir) {
            variants.push((print(&prog, other)?, other));
        }
        let both = if variants.len() == 2 { "in both syntaxes" } else { "in its syntax" };
        if directive(src, "expect").as_deref() == Some("reject") {
            let reason = directive(src, "reason").ok_or("the case file gives no reason")?;
            for (text, syntax) in &variants {
                match checked(text, *syntax, dir) {
                    Ok(_) => {
                        return Err(format!(
                            "accepted in the {} syntax, but the case rejects it",
                            spelled(*syntax)
                        ));
                    }
                    // Variables are capitalised in the KL1-flavoured syntax.
                    Err(ds) if ds.iter().any(|d| d.to_lowercase().contains(&reason.to_lowercase())) => {}
                    Err(ds) => {
                        return Err(format!(
                            "rejected in the {} syntax, but not because of `{reason}`: {}",
                            spelled(*syntax),
                            ds.join("; ")
                        ));
                    }
                }
            }
            return Ok(format!("rejected {both}: {reason}"));
        }
        let expected = match directive(src, "expands-to") {
            Some(file) => {
                let core = self.read(&format!("notation/{file}"))?;
                let prog =
                    checked(&core, Syntax::Formal, dir).map_err(|ds| format!("{file}: {}", ds.join("; ")))?;
                Some(canonical_to_string(&prog))
            }
            None => None,
        };
        let events = directive(src, "events");
        if expected.is_none() && events.is_none() {
            return Err("the case file has no `% expands-to:`, `% events:` or `% expect: reject`".into());
        }
        for (text, syntax) in &variants {
            let prog = checked(text, *syntax, dir)
                .map_err(|ds| format!("rejected in the {} syntax: {}", spelled(*syntax), ds.join("; ")))?;
            // `fmt` prints the notation, and what it prints reads back to itself.
            let printed = print(&prog, *syntax)?;
            let again = read(&printed, *syntax, dir).map_err(|ds| {
                format!("`fmt` in the {} syntax does not read back: {ds:?}\n{printed}", spelled(*syntax))
            })?;
            if print(&again, *syntax)? != printed {
                return Err(format!(
                    "`fmt` in the {} syntax does not reach a fixed point:\n{printed}",
                    spelled(*syntax)
                ));
            }
            if let Some(expected) = &expected {
                let got = canonical_to_string(&prog);
                if &got != expected {
                    return Err(format!(
                        "the expansion in the {} syntax differs:\n{got}\nexpected:\n{expected}",
                        spelled(*syntax)
                    ));
                }
            }
            if let Some(events) = &events {
                Subject::new(self.options, text, *syntax, dir)?.uncontrolled(events)?;
            }
        }
        let what = match (&expected, &events) {
            (Some(_), Some(_)) => "expansion and events",
            (Some(_), None) => "expansion",
            _ => "events",
        };
        Ok(format!("{what} {both}"))
    }

    /// The worked examples (§3.8–§3.10), in both syntaxes.
    fn examples(&mut self) -> Result<(), String> {
        for path in self.files("examples")? {
            let src = streamlog_syntax::read_source(&path).map_err(|e| format!("{}: {e}", path.display()))?;
            let syntax = Syntax::of_path(&path.to_string_lossy());
            let result = match directive(&src, "events") {
                None => Err("the file has no `% events:` directive".to_string()),
                Some(events) => Subject::new(self.options, &src, syntax, Some(&path))
                    .and_then(|subject| subject.uncontrolled(&events)),
            };
            self.report.case(&file_name(&path), result);
        }
        Ok(())
    }

    /// A case table whose cases run under the uncontrolled harness: B (§5.3), S (§5.2).
    fn table(&mut self, fixtures: &[&str], table: &str, v012: bool) -> Result<(), String> {
        let fixture = self.fixtures(fixtures)?;
        for (name, p0, script) in rows(&self.read(table)?)? {
            if v012 && !self.runs_v012("", "") {
                self.report.not_yet(&name);
                continue;
            }
            let result = self
                .subject(&format!("{fixture}\nmain = {p0}\n"))
                .and_then(|subject| subject.uncontrolled(&script));
            self.report.case(&name, result);
        }
        Ok(())
    }

    /// A case file with an initial process and one uncontrolled script, over a fixture.
    fn file(&mut self, name: &str, fixture: &str, file: &str) -> Result<(), String> {
        let fixture = self.read(fixture)?;
        let case = self.read(file)?;
        let script = directive(&case, "script").ok_or(format!("{file}: no `% script:` directive"))?;
        let result =
            self.subject(&format!("{fixture}\n{case}")).and_then(|subject| subject.uncontrolled(&script));
        self.report.case(name, result);
        Ok(())
    }

    /// A case file with `OP` and one uncontrolled script, once per operator: S7.
    fn per_operator(&mut self, name: &str, file: &str) -> Result<(), String> {
        let fixture = self.read("fixtures/bulk.sl")?;
        let case = self.read(file)?;
        let script = directive(&case, "script").ok_or(format!("{file}: no `% script:` directive"))?;
        for op in OPERATORS {
            let result = self
                .subject(&format!("{fixture}\n{}", case.replace("OP", op)))
                .and_then(|subject| subject.uncontrolled(&script));
            self.report.case(&format!("{name} with {op}"), result);
        }
        Ok(())
    }

    /// The single-component cases of §5.1: the default script of the controlled harness
    /// gives the required events, and so does every run under the machine's own scheduling.
    fn bulk_table(&mut self, fixtures: &[&str], cases: &str, prefix: &str, v012: bool) -> Result<(), String> {
        let fixture = self.fixtures(fixtures)?;
        for (name, program, events) in rows(&self.read(cases)?)? {
            for op in operators(&name, &program) {
                let src = format!("{fixture}\nmain = {prefix} {}\n", program.replace("OP", op));
                if v012 && !self.runs_v012(op, &src) {
                    self.report.not_yet(&if op.is_empty() {
                        name.clone()
                    } else {
                        format!("{name} with {op}")
                    });
                    continue;
                }
                let result = self.subject(&src).and_then(|subject| {
                    let required = subject.events(&events)?;
                    let (trace, batched) = subject.default_script(&[], &[])?;
                    if trace != required {
                        return Err(format!("the default script gives `{trace}`"));
                    }
                    subject.uncontrolled(&events).map(|how| format!("default script{batched}; {how}"))
                });
                let name = if op.is_empty() { name.clone() } else { format!("{name} with {op}") };
                self.report.case(&name, result);
            }
        }
        Ok(())
    }

    /// G10: the default script with assertions before the outcome, and uncontrolled runs.
    fn g10(&mut self) -> Result<(), String> {
        let fixture = self.read("fixtures/bulk.sl")?;
        let case = self.read("bulk/G10.sl")?;
        let need = |key: &str| directive(&case, key).ok_or(format!("bulk/G10.sl: no `% {key}:` directive"));
        let (labels, events, before) = (need("labels")?, need("events")?, need("before-outcome")?);
        let labels: Vec<&str> = labels.split_whitespace().collect();
        for op in OPERATORS {
            let result =
                self.subject(&format!("{fixture}\n{}", case.replace("OP", op))).and_then(|subject| {
                    let before = parse_controlled(&subject.prog, &before)?;
                    let (trace, batched) = subject.default_script(&labels, &before)?;
                    if trace != events {
                        return Err(format!("the default script gives `{trace}`"));
                    }
                    // The waiter's event is ordered by the poisoning under every schedule.
                    subject
                        .uncontrolled(&format!("{events} inspect(φ) = Err(fail)"))
                        .map(|how| format!("default script{batched}; {how}"))
                });
            self.report.case(&format!("G10 with {op}"), result);
        }
        Ok(())
    }

    /// A case with scripts of its own and a batch-shape set: G12, G17. A backend that
    /// batches runs each script in both shapes; that is `@gpu all` on the parallel runtime.
    fn scripted(&mut self, name: &str, fixtures: &[&str], file: &str, v012: bool) -> Result<(), String> {
        let fixture = self.fixtures(fixtures)?;
        let case = self.read(file)?;
        let labels = directive(&case, "labels").ok_or(format!("{file}: no `% labels:` directive"))?;
        let labels: Vec<&str> = labels.split_whitespace().collect();
        let set: Vec<Query> = directive(&case, "batch-shape")
            .ok_or(format!("{file}: no `% batch-shape:` directive"))
            .and_then(|set| parse_queries(&set))?;
        let events = named(&case, "events");
        for op in operators(name, &case) {
            let batching = self.options.target == Target::Pim && op == "@gpu all";
            let shapes: Vec<(&str, Batching, Shape)> = if batching {
                vec![
                    (", shared batch", Batching::Shared(set.clone()), Shape::Shared(set.clone())),
                    (", separate batches", Batching::Separate, Shape::Separate(set.clone())),
                ]
            } else {
                vec![("", Batching::Separate, Shape::Free)]
            };
            for (script_name, script) in named(&case, "script") {
                for (shape_name, batching, shape) in &shapes {
                    if v012 && !self.runs_v012(op, &format!("{fixture}\n{}", case.replace("OP", op))) {
                        self.report.not_yet(&format!("{name} {script_name} with {op}{shape_name}"));
                        continue;
                    }
                    let result =
                        self.subject(&format!("{fixture}\n{}", case.replace("OP", op))).and_then(|subject| {
                            let required = events
                                .iter()
                                .find(|(n, _)| *n == script_name)
                                .map(|(_, e)| e)
                                .ok_or(format!("{file}: no events for script {script_name}"))?;
                            let script = parse_controlled(&subject.prog, &script)?;
                            let (run, batched) =
                                subject.controlled(&labels, batching.clone(), shape, |machine| {
                                    run_script(machine, &script)
                                })?;
                            if &run.trace() != required {
                                return Err(format!("the script gives `{}`", run.trace()));
                            }
                            Ok(format!("script {script_name}{batched}"))
                        });
                    self.report.case(&format!("{name} {script_name} with {op}{shape_name}"), result);
                }
            }
        }
        Ok(())
    }

    fn all(&mut self) -> Result<(), String> {
        self.static_cases()?;
        self.examples()?;
        self.table(&["fixtures/controls.sl"], "controls/cases.txt", false)?;
        self.table(&["fixtures/controls.sl", "fixtures/controls-v012.sl"], "controls/cases-v012.txt", true)?;
        self.table(&["fixtures/spawn.sl"], "spawn/cases.txt", false)?;
        self.per_operator("S7", "spawn/S7.sl")?;
        self.table(&["fixtures/contract.sl"], "contract/cases.txt", false)?;
        self.file("C7", "fixtures/contract.sl", "contract/C7.sl")?;
        self.file("C8", "fixtures/contract.sl", "contract/C8.sl")?;
        self.bulk_table(&["fixtures/bulk.sl"], "bulk/cases.txt", PREFIX, false)?;
        let v012 = ["fixtures/bulk.sl", "fixtures/bulk-v012.sl"];
        self.bulk_table(&v012, "bulk/cases-v012.txt", &format!("{PREFIX} {PREFIX_V012}"), true)?;
        self.g10()?;
        self.scripted("G12", &["fixtures/bulk.sl"], "bulk/G12.sl", false)?;
        self.scripted("G17", &["fixtures/bulk.sl"], "bulk/G17.sl", false)?;
        self.scripted("G32", &v012, "bulk/G32.sl", true)?;
        self.file("G19", "fixtures/bulk.sl", "bulk/G19.sl")?;
        self.notation()
    }
}

fn spelled(syntax: Syntax) -> &'static str {
    match syntax {
        Syntax::Formal => "formal",
        Syntax::Kl1 => "KL1-flavoured",
    }
}

fn file_name(path: &Path) -> String {
    path.file_name().map_or_else(|| path.display().to_string(), |n| n.to_string_lossy().into_owned())
}

/// Runs every case of the directory. Status 0 if every case passed, 1 if some case
/// failed, 66 if the directory could not be read.
pub fn conform(options: &Options) -> ExitCode {
    let machine = match options.target {
        Target::Psi => "PSI, the reference machine",
        Target::Pim => "PIM, the parallel runtime",
    };
    println!("conformance cases of {} on {machine}", options.dir.display());
    if options.target == Target::Pim {
        match streamlog_devices::probe(&options.device) {
            Ok(what) if what.is_empty() => println!("bulk queries on the device `{}`", options.device),
            Ok(what) => println!("bulk queries on the device `{}` ({what})", options.device),
            Err(why) => {
                eprintln!("streamlog: the device `{}` cannot be used: {why}", options.device);
                return ExitCode::from(69);
            }
        }
    }
    let mut suite = Suite { options, report: Report { cases: 0, failed: 0, deferred: 0 } };
    if let Err(why) = suite.all() {
        eprintln!("streamlog: {why}");
        return ExitCode::from(66);
    }
    let Report { cases, failed, deferred } = suite.report;
    println!("{cases} cases, {failed} failed");
    if deferred > 0 {
        println!(
            "{deferred} cases of specification v0.12 not yet run on this machine (W5: `@gpu all` over predicates with relation positions follows, with the bulk engine)"
        );
    }
    if options.target == Target::Psi {
        println!(
            "note: the reference machine evaluates each bulk query when its task is committed and \
             forms no batches; the batch shapes and the batch record of §5.1 do not apply to it."
        );
    }
    ExitCode::from(u8::from(failed > 0))
}
