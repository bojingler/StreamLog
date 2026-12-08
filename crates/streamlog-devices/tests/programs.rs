//! Generated programs of the GPU-eligible fragment on every device this machine has,
//! against the reference machine: random tables, random function-free clauses (recursion
//! included) and random queries, as `streamlog-gen` makes them.
//!
//! A single query has one visible trace, and the runtime with the device must produce it,
//! under its own scheduler and under the controlled harness. Many queries at once form
//! real batches of several requests; there the events of every task must be the ones the
//! reference gives for that task alone, whatever the grouping.
//!
//! In every run the batch record must be well-formed, must name the device, and the device
//! must not have failed: a batch that fell back to `cpu` would give the right events too.
//!
//! The number of generated programs per device is `STREAMLOG_DEVICE_RUNS` (default 40).

use std::sync::Arc;
use std::time::Duration;
use streamlog_check::check_program;
use streamlog_core::{Label, Program};
use streamlog_devices::{engine, extensions, probe};
use streamlog_gen::{Eligible, Rng, eligible};
use streamlog_harness::{Shape, SharedLog, check_record, run_default};
use streamlog_pim::code::Code;
use streamlog_pim::{Batching, Config, ControlledRun, Event, Machine as Pim, Policy};
use streamlog_psi::{End, Fired, Machine as Psi, Schedule, Silent, State, run};
use streamlog_syntax::load_formal;

const WATCHDOG: Duration = Duration::from_secs(30);

fn runs() -> u64 {
    std::env::var("STREAMLOG_DEVICE_RUNS").ok().and_then(|s| s.parse().ok()).unwrap_or(40)
}

/// The devices of this machine that have primitives of their own.
fn devices() -> Vec<&'static str> {
    let mut out = Vec::new();
    for name in ["cpu", "host", "metal", "opencl", "cuda"] {
        match probe(name) {
            Ok(_) => out.push(name),
            Err(why) => eprintln!("`{name}` is not available here and was not tested: {why}"),
        }
    }
    out
}

/// Parses, checks and compiles a program, with `ext(p)` computed on the device. It must be
/// the relation that the runtime computes on the CPU.
fn load(src: &str, device: &str, what: &str) -> (Program, Arc<Code>) {
    let prog =
        load_formal(src).unwrap_or_else(|d| panic!("{what}: the program does not parse: {d:?}\n{src}"));
    check_program(&prog).unwrap_or_else(|e| {
        let errors: Vec<String> = e.iter().map(ToString::to_string).collect();
        panic!("{what}: the program is rejected: {}\n{src}", errors.join("; "))
    });
    let code = streamlog_pim::load_with(&prog, &|rules| extensions(device, rules).map(|e| e.ext))
        .unwrap_or_else(|e| panic!("{what}: {e}\n{src}"));
    let on_cpu = streamlog_pim::load(&prog).unwrap_or_else(|e| panic!("{what}: {e}\n{src}"));
    assert_eq!(code.extensions(), on_cpu.extensions(), "{what}: ext on the device differs\n{src}");
    (prog, code)
}

/// The labels of a single-task program on the reference machine, without the outcome.
fn reference(prog: &Program, what: &str) -> Vec<String> {
    let machine = Psi::new(prog).unwrap();
    let mut state = machine.initial();
    let mut observe = |_: &State, _: &Fired| Ok(());
    let (trace, end) =
        run(&machine, &mut state, &Schedule::RoundRobin, &mut Silent, 20_000, &mut observe).unwrap();
    assert!(matches!(end, End::Halted(_)), "{what}: the reference has no outcome");
    trace.iter().filter(|l| !matches!(l, Label::Halt(_))).map(ToString::to_string).collect()
}

/// One run on the runtime to its outcome: the labels, and the checked record.
fn device_run(code: &Arc<Code>, config: Config, device: &str, what: &str) -> (Vec<String>, Vec<usize>) {
    let record = SharedLog::new();
    let machine = Pim::start(code.clone(), Config { record: Some(record.clone()), ..config });
    loop {
        match machine.next_event(WATCHDOG) {
            Some(Event::Label(_)) => {}
            Some(Event::Halt(_)) => break,
            other => panic!("{what}: {other:?}; {:?}", machine.trace()),
        }
    }
    assert_eq!(machine.device_diagnostics(), Vec::<String>::new(), "{what}: the device failed");
    let log = record.snapshot();
    check_record(&log, &Shape::Free).unwrap_or_else(|e| panic!("{what}: {e}\n{log}"));
    for batch in &log.batches {
        assert_eq!(batch.device, device, "{what}: batch {} was evaluated elsewhere\n{log}", batch.id);
    }
    let labels = machine.trace().iter().map(ToString::to_string).collect();
    (labels, log.batches.iter().map(|b| b.requests.len()).collect())
}

/// The bodies of the tasks of a fragment: every query, and every pair into one destination.
fn tasks(fragment: &Eligible) -> Vec<String> {
    let body = |src: String| -> String {
        let main = src.rsplit_once("\nmain = ").expect("an initial process").1;
        main.trim().to_string()
    };
    let mut out: Vec<String> =
        fragment.queries.iter().map(|q| body(fragment.program(q, "@gpu all"))).collect();
    for pair in fragment.queries.windows(2) {
        if let Some(src) = fragment.program_with_bound_destination(&pair[0], &pair[1], "@gpu all") {
            out.push(body(src));
        }
    }
    out
}

#[test]
fn a_generated_query_gives_the_events_of_the_reference_on_every_device() {
    for device in devices() {
        let (mut compared, mut failures, mut nonempty) = (0, 0, 0);
        for seed in 0..runs() {
            let fragment = eligible(&mut Rng::new(seed));
            for (i, task) in tasks(&fragment).iter().enumerate() {
                let what = format!("`{device}`, seed {seed}, task {i}");
                let src = format!("{}\nmain = {task}\n", fragment.decls);
                let (prog, code) = load(&src, device, &what);
                let expected = reference(&prog, &what);
                failures += expected.iter().any(|l| l == "err(fail)") as usize;
                nonempty += expected.iter().any(|l| l.contains("!{") && !l.contains("!{}")) as usize;
                let on_device = engine(device, &code.extensions()).unwrap_or_else(|e| panic!("{what}: {e}"));

                // Under the machine's own scheduler: the flush conditions fire by themselves.
                let config = Config {
                    workers: 1 + (seed % 4) as usize,
                    engine: Some(on_device.clone()),
                    ..Config::default()
                };
                let (labels, _) = device_run(&code, config, device, &what);
                assert_eq!(labels, expected, "{what}: the runtime differs from the reference\n{src}");

                // Under the controlled harness, every request in a batch of its own.
                let mut test_mode = ControlledRun::on(code.clone(), &[], Batching::Separate, Some(on_device))
                    .unwrap_or_else(|e| panic!("{what}: {e}\n{src}"));
                let controlled =
                    run_default(&mut test_mode, &[]).unwrap_or_else(|e| panic!("{what}: {e}\n{src}"));
                let mut expected_trace = expected.clone();
                expected_trace.push("✓".into());
                assert_eq!(
                    controlled.trace(),
                    expected_trace.join(" "),
                    "{what}: the harness differs\n{src}"
                );
                assert_eq!(test_mode.device_diagnostics(), Vec::<String>::new(), "{what}: the device failed");
                let log = test_mode.test_log().expect("a record");
                check_record(&log, &Shape::Separate(vec![])).unwrap_or_else(|e| panic!("{what}: {e}\n{log}"));
                assert!(log.batches.iter().all(|b| b.device == device), "{what}\n{log}");
                compared += 1;
            }
        }
        eprintln!(
            "`{device}`: {compared} programs compared; {failures} end in err(fail), {nonempty} report rows"
        );
        assert!(compared > 0 && failures > 0 && nonempty > 0, "the generated queries are not varied enough");
    }
}

#[test]
fn many_queries_at_once_are_batched_and_each_task_gets_its_own_answer_on_every_device() {
    for device in devices() {
        let (mut programs, mut largest, mut shared) = (0, 0, 0);
        for seed in 0..runs() {
            let fragment = eligible(&mut Rng::new(1000 + seed));
            let what = format!("`{device}`, seed {}", 1000 + seed);
            // Every task three times: equal requests in one batch must not be confused either.
            let bodies = tasks(&fragment);
            let mut expected: Vec<String> = Vec::new();
            for task in &bodies {
                let (prog, _) = load(&format!("{}\nmain = {task}\n", fragment.decls), device, &what);
                let labels = reference(&prog, &what);
                for _ in 0..3 {
                    expected.extend(labels.iter().cloned());
                }
            }
            expected.sort();
            let all: Vec<String> = bodies.iter().flat_map(|t| vec![format!("( {t} )"); 3]).collect();
            let src = format!("{}\nmain = {}\n", fragment.decls, all.join("\n     | "));
            let (_, code) = load(&src, device, &what);
            let on_device = engine(device, &code.extensions()).unwrap_or_else(|e| panic!("{what}: {e}"));

            let policies = [
                Policy::default(),
                Policy { size: 4, timeout: None },
                Policy { size: 1000, timeout: None },
                Policy { size: 1, ..Policy::default() },
            ];
            for (k, policy) in policies.into_iter().enumerate() {
                let what = format!("{what}, {policy:?}");
                let config = Config {
                    workers: [1, 4, 16, 2][k],
                    quantum: if seed % 2 == 0 { 1 } else { 256 },
                    batch: Some(policy),
                    engine: Some(on_device.clone()),
                    ..Config::default()
                };
                let (mut labels, batches) = device_run(&code, config, device, &what);
                labels.sort();
                assert_eq!(
                    labels, expected,
                    "{what}: some task did not get the events of its own query\n{src}"
                );
                assert!(batches.iter().all(|n| *n <= policy.size), "{what}: {batches:?}");
                largest = largest.max(batches.iter().copied().max().unwrap_or(0));
                shared += batches.iter().filter(|n| **n > 1).count();
            }
            programs += 1;
        }
        eprintln!(
            "`{device}`: {programs} programs; {shared} batches of several requests, the largest of {largest}"
        );
        assert!(shared > 0 && largest >= 4, "no real batch was formed on `{device}`");
    }
}
