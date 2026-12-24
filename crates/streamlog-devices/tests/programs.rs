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
//! The composite device `xpu` is run with its members in turn, so that every member
//! evaluates batches, and with a member that fails.
//!
//! The number of generated programs per device is `STREAMLOG_DEVICE_RUNS` (default 40).

use std::collections::BTreeMap;
use std::sync::Arc;
use std::time::Duration;
use streamlog_check::elaborate;
use streamlog_core::{Label, Program};
use streamlog_delta::{Answer, Computed, Engine, Pace, Request};
use streamlog_devices::xpu::{Member, Route, Xpu};
use streamlog_devices::{engine, extensions, probe, xpu_engine, xpu_members};
use streamlog_gen::{Eligible, Rng, eligible, eligible_v012};
use streamlog_harness::{Shape, SharedLog, check_record, run_default};
use streamlog_pim::code::Code;
use streamlog_pim::{Batching, Config, ControlledRun, Event, Machine as Pim, Policy};
use streamlog_psi::{End, Fired, Machine as Psi, Schedule, Silent, State, run};
use streamlog_syntax::load_formal;

const WATCHDOG: Duration = Duration::from_secs(30);

fn runs() -> u64 {
    std::env::var("STREAMLOG_DEVICE_RUNS").ok().and_then(|s| s.parse().ok()).unwrap_or(40)
}

/// The devices of this machine, `rows` aside.
fn devices() -> Vec<&'static str> {
    let mut out = Vec::new();
    let further = streamlog_devices::cuda_devices().into_iter().skip(1);
    for name in
        ["cpu", "host", "cores", "metal", "opencl", "cuda"].into_iter().chain(further).chain(["ane", "xpu"])
    {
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
    let mut prog =
        load_formal(src).unwrap_or_else(|d| panic!("{what}: the program does not parse: {d:?}\n{src}"));
    elaborate(&mut prog).unwrap_or_else(|e| {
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

/// The devices a batch record may name in a run on `device`: on `xpu`, its members.
fn named(device: &'static str) -> Vec<&'static str> {
    if device == "xpu" { xpu_members() } else { vec![device] }
}

/// One run on the runtime to its outcome: the labels, and of every batch of the checked
/// record, its number of requests and its device, which must be one of `on`.
fn device_run(
    code: &Arc<Code>,
    config: Config,
    on: &[&str],
    what: &str,
) -> (Vec<String>, Vec<(usize, String)>) {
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
        assert!(
            on.contains(&batch.device.as_str()),
            "{what}: batch {} was evaluated elsewhere\n{log}",
            batch.id
        );
    }
    let labels = machine.trace().iter().map(ToString::to_string).collect();
    (labels, log.batches.iter().map(|b| (b.requests.len(), b.device.clone())).collect())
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

/// One program of a single task on `device`, under the machine's own scheduler and under
/// the controlled harness, against the reference: whether it ends in `err(fail)`, and
/// whether it reports rows.
/// Whether the reference failed and whether it reported rows, and how many relation
/// instances the device computed itself and how many it took from the CPU.
fn compare(device: &'static str, src: &str, seed: u64, what: &str) -> (bool, bool, Computed) {
    let (prog, code) = load(src, device, what);
    let expected = reference(&prog, what);
    let failure = expected.iter().any(|l| l == "err(fail)");
    let nonempty = expected.iter().any(|l| l.contains("!{") && !l.contains("!{}"));
    let on_device =
        engine(device, &code.extensions(), code.instances()).unwrap_or_else(|e| panic!("{what}: {e}"));

    // Under the machine's own scheduler: the flush conditions fire by themselves.
    let config =
        Config { workers: 1 + (seed % 4) as usize, engine: Some(on_device.clone()), ..Config::traced() };
    let (labels, _) = device_run(&code, config, &named(device), what);
    assert_eq!(labels, expected, "{what}: the runtime differs from the reference\n{src}");

    // Under the controlled harness, every request in a batch of its own.
    let mut test_mode = ControlledRun::on(code.clone(), &[], Batching::Separate, Some(on_device.clone()))
        .unwrap_or_else(|e| panic!("{what}: {e}\n{src}"));
    let controlled = run_default(&mut test_mode, &[]).unwrap_or_else(|e| panic!("{what}: {e}\n{src}"));
    let mut expected_trace = expected.clone();
    expected_trace.push("✓".into());
    assert_eq!(controlled.trace(), expected_trace.join(" "), "{what}: the harness differs\n{src}");
    assert_eq!(test_mode.device_diagnostics(), Vec::<String>::new(), "{what}: the device failed");
    let log = test_mode.test_log().expect("a record");
    check_record(&log, &Shape::Separate(vec![])).unwrap_or_else(|e| panic!("{what}: {e}\n{log}"));
    assert!(log.batches.iter().all(|b| named(device).contains(&b.device.as_str())), "{what}\n{log}");
    (failure, nonempty, on_device.instances_computed())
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
                let (failure, rows, _) = compare(device, &src, seed, &what);
                failures += failure as usize;
                nonempty += rows as usize;
                compared += 1;
            }
        }
        eprintln!(
            "`{device}`: {compared} programs compared; {failures} end in err(fail), {nonempty} report rows"
        );
        assert!(compared > 0 && failures > 0 && nonempty > 0, "the generated queries are not varied enough");
    }
}

/// Specification v0.12: generated stratified programs with negated calls and aggregates, on
/// every device: `ext(p)` by anti-joins on the device, with the predicates that aggregate
/// computed on the CPU at load and read as tables, the same as on `cores`, and the events
/// of the reference.
#[test]
fn a_generated_v012_query_gives_the_events_of_the_reference_on_every_device() {
    for device in devices() {
        let (mut compared, mut negating, mut nonempty, mut relational) = (0, 0, 0, 0);
        let (mut on_device, mut on_cpu) = (0, 0);
        for seed in 0..runs() {
            let fragment = eligible_v012(&mut Rng::new(3000 + seed));
            for (i, task) in tasks(&fragment).iter().enumerate() {
                let src = format!("{}\nmain = {task}\n", fragment.decls);
                let Ok(prog) = streamlog_syntax::load_formal(&src) else { panic!("{src}") };
                let what = format!("`{device}`, v0.12 seed {seed}, task {i}");
                let (_, rows, computed) = compare(device, &src, seed, &what);
                on_device += computed.on_device;
                on_cpu += computed.on_cpu;
                negating += streamlog_check::bulk_query_needs_v012(&prog).is_some() as usize;
                relational += task.contains("r0(") as usize;
                nonempty += rows as usize;
                compared += 1;
            }
        }
        eprintln!(
            "`{device}`: {compared} v0.12 programs compared, {negating} of them over negated calls or aggregates, {relational} over relation instances ({on_device} instances computed on the device, {on_cpu} on the CPU); {nonempty} report rows"
        );
        // Every instance of these programs can be said as rules, so a device computes each
        // itself (the engine over rows takes them all from the CPU).
        if device != "rows" {
            assert!(
                on_device > 0 && on_cpu == 0,
                "`{device}`: {on_device} instances on the device, {on_cpu} on the CPU"
            );
        }
        assert!(
            compared > 0 && negating > 0 && nonempty > 0 && relational > 0,
            "the generated queries are not varied enough"
        );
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
            let on_device = engine(device, &code.extensions(), code.instances())
                .unwrap_or_else(|e| panic!("{what}: {e}"));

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
                    ..Config::traced()
                };
                let (mut labels, batches) = device_run(&code, config, &named(device), &what);
                let batches: Vec<usize> = batches.into_iter().map(|(n, _)| n).collect();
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

/// An engine that fails on every batch: a member of `xpu` gone wrong.
struct Failing;

impl Engine for Failing {
    fn device(&self) -> &str {
        "failing"
    }

    fn evaluate(&self, _: &[Request]) -> Result<Vec<Answer>, String> {
        Err("an injected failure".into())
    }
}

/// Many queries at once, each in a batch of its own, on `xpu` with its members in turn:
/// every task gets the events of its own query, every batch was evaluated, whole, on one
/// member, and every member evaluated some. Then the same with a member that fails: the
/// batches it took are evaluated again on `cpu`, with a diagnostic for each, and the
/// events do not change.
#[test]
fn xpu_evaluates_each_batch_on_one_member_and_survives_a_failing_member() {
    let members = xpu_members();
    let mut used: BTreeMap<String, usize> = BTreeMap::new();
    let (mut programs, mut redone) = (0, 0);
    for seed in 0..runs() {
        let fragment = eligible(&mut Rng::new(2000 + seed));
        let what = format!("`xpu`, seed {}", 2000 + seed);
        let bodies = tasks(&fragment);
        let mut expected: Vec<String> = Vec::new();
        for task in &bodies {
            let (prog, _) = load(&format!("{}\nmain = {task}\n", fragment.decls), "xpu", &what);
            expected.extend(reference(&prog, &what));
        }
        expected.sort();
        let all: Vec<String> = bodies.iter().map(|t| format!("( {t} )")).collect();
        let src = format!("{}\nmain = {}\n", fragment.decls, all.join("\n     | "));
        let (_, code) = load(&src, "xpu", &what);
        let config = |engine: Arc<dyn Engine>| Config {
            workers: 4,
            batch: Some(Policy { size: 1, timeout: None }),
            engine: Some(engine),
            ..Config::traced()
        };

        let xpu = xpu_engine(&code.extensions(), code.instances(), Route::Each)
            .unwrap_or_else(|e| panic!("{what}: {e}"));
        let (mut labels, batches) = device_run(&code, config(Arc::new(xpu)), &members, &what);
        labels.sort();
        assert_eq!(labels, expected, "{what}: some task did not get the events of its own query\n{src}");
        for (_, device) in batches {
            *used.entry(device).or_default() += 1;
        }

        // A failing member first, then `cores`.
        let cores =
            engine("cores", &code.extensions(), code.instances()).unwrap_or_else(|e| panic!("{what}: {e}"));
        let member = |engine: Arc<dyn Engine>| Member::new(engine, Arc::new(Pace::of_speed(1.0)));
        let broken =
            Xpu::new(vec![member(Arc::new(Failing)), member(cores)], Route::Each).expect("two members");
        let machine = Pim::start(code.clone(), config(Arc::new(broken)));
        loop {
            match machine.next_event(WATCHDOG) {
                Some(Event::Label(_)) => {}
                Some(Event::Halt(_)) => break,
                other => panic!("{what}: {other:?}; {:?}", machine.trace()),
            }
        }
        let mut labels: Vec<String> = machine.trace().iter().map(ToString::to_string).collect();
        labels.sort();
        assert_eq!(labels, expected, "{what}: a failing member changed the events\n{src}");
        let diagnostics = machine.device_diagnostics();
        assert!(
            diagnostics
                .iter()
                .all(|d| d.contains("device `failing` failed") && d.ends_with("evaluated on `cpu`")),
            "{what}: {diagnostics:?}"
        );
        redone += diagnostics.len();
        programs += 1;
    }
    eprintln!(
        "`xpu`: {programs} programs; batches per member {used:?}; {redone} batches of the failing member redone on `cpu`"
    );
    for member in &members {
        assert!(used.get(*member).copied().unwrap_or(0) > 0, "`{member}` evaluated no batch: {used:?}");
    }
    assert!(redone > 0, "the failing member took no batch");
}
