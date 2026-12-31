//! The conformance suites of specification §5 on the parallel runtime: the examples, the
//! behavioural controls B (§5.3), spawn conformance S (§5.2) and backend conformance G
//! (§5.1) for `all`, `tabled all` and `@gpu all`. The requests of `@gpu all` are batched
//! and evaluated on the `cpu` device here; the batch shapes and the batch record are the
//! subject of `batching.rs`, and the other devices that of `streamlog-devices`.
//!
//! Scheduling is the machine's own, so one run shows one interleaving. Every uncontrolled
//! case is therefore repeated: with one to sixteen workers, with turns of the whole
//! quantum, of a single transition, and of random length. `STREAMLOG_PIM_REPEATS` sets the
//! number of random configurations per worker count (default 4).

use std::fs;
use std::path::PathBuf;
use std::sync::Arc;
use std::time::Duration;
use streamlog_check::elaborate;
use streamlog_core::{Outcome, Program};
use streamlog_harness::{parse_controlled, parse_script, run_default, run_script, run_uncontrolled};
use streamlog_pim::code::Code;
use streamlog_pim::{Config, ControlledRun, Event, Machine, Stop, UncontrolledRun};
use streamlog_syntax::load_formal;

const OPERATORS: [&str; 3] = ["all", "tabled all", "@gpu all"];
const PREFIX: &str = "(∃s:set(node)) (∃sb:set(boxed)) (∃bset:set(node)) (∃sp:set(pair(node, node))) (∃ss:set(string)) (∃w:string) (∃x:node) (∃y:node) (∃z:node)";

fn conformance(name: &str) -> String {
    let path = PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("../../conformance").join(name);
    fs::read_to_string(&path).unwrap_or_else(|e| panic!("{}: {e}", path.display()))
}

fn load(src: &str) -> (Program, Arc<Code>) {
    let mut prog = load_formal(src).unwrap_or_else(|ds| {
        panic!("{}\n{src}", ds.iter().map(|d| d.to_string()).collect::<Vec<_>>().join("\n"))
    });
    elaborate(&mut prog).unwrap_or_else(|es| {
        panic!("{}\n{src}", es.iter().map(|e| e.to_string()).collect::<Vec<_>>().join("\n"))
    });
    let code = streamlog_pim::load(&prog).unwrap_or_else(|e| panic!("{e}\n{src}"));
    (prog, code)
}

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

/// The rows `name | what | P₀ | script` of a case table.
fn cases(table: &str) -> Vec<(String, String, String)> {
    table
        .lines()
        .filter(|l| !l.starts_with('%') && !l.trim().is_empty())
        .map(|l| {
            let cols: Vec<&str> = l.split(" | ").collect();
            assert_eq!(cols.len(), 4, "malformed case row: {l}");
            (cols[0].trim().to_string(), cols[2].trim().to_string(), cols[3].trim().to_string())
        })
        .collect()
}

/// The operators a bulk case is run with.
fn operators(name: &str, program: &str) -> Vec<&'static str> {
    if !program.contains("OP") {
        vec![""] // G16: written with `all`
    } else if name == "G11" {
        vec!["tabled all", "@gpu all"] // no completed trace under `all` (Theorem 4(c))
    } else {
        OPERATORS.to_vec()
    }
}

fn repeats() -> u64 {
    std::env::var("STREAMLOG_PIM_REPEATS").ok().and_then(|s| s.parse().ok()).unwrap_or(4)
}

/// The configurations every uncontrolled case is run under.
fn configs() -> Vec<Config> {
    let mut out = Vec::new();
    for workers in [1, 2, 3, 4, 8, 16] {
        out.push(Config { collect: Some(1), workers, ..Config::traced() });
        // Every search gives back the frames it cannot reach before every step.
        out.push(Config { collect: Some(0), workers, quantum: 1, ..Config::traced() });
        for seed in 0..repeats() {
            out.push(Config {
                collect: Some(1),
                workers,
                quantum: 2 + (seed as u32 * 13) % 60,
                jitter: Some(seed * 31 + workers as u64),
                ..Config::traced()
            });
        }
    }
    out
}

/// The script of the uncontrolled harness passes under every configuration.
fn passes(what: &str, prog: &Program, code: &Arc<Code>, script: &str) -> usize {
    let script = parse_script(prog, script).unwrap_or_else(|e| panic!("{what}: {e}"));
    let configs = configs();
    for config in &configs {
        let mut run = UncontrolledRun::new(code.clone(), config.clone());
        run.watchdog = Duration::from_secs(30);
        run_uncontrolled(&mut run, &script).unwrap_or_else(|e| {
            panic!("{what} under {config:?}: {e}\nvisible labels so far: {:?}", run.machine().trace())
        });
    }
    configs.len()
}

#[test]
fn the_examples_of_the_specification() {
    for name in ["ex1.sl", "ex2.sl", "ex3.sl"] {
        let src = conformance(&format!("examples/{name}"));
        let (prog, code) = load(&src);
        passes(name, &prog, &code, &directive(&src, "events").unwrap());
    }
}

#[test]
fn behavioural_controls_b1_to_b27() {
    let fixture = conformance("fixtures/controls.sl");
    let table = cases(&conformance("controls/cases.txt"));
    assert_eq!(table.len(), 28, "B1–B27 and the `once` variant of B7");
    for (name, p0, trace) in table {
        let (prog, code) = load(&format!("{fixture}\nmain = {p0}\n"));
        passes(&name, &prog, &code, &trace);
    }
}

#[test]
fn spawn_conformance_s1_to_s7() {
    let fixture = conformance("fixtures/spawn.sl");
    let table = cases(&conformance("spawn/cases.txt"));
    // S1 to S5, and S6a and S6b as written: they never end, and the script stops the run
    // when the event that fair scheduling owes has been seen.
    assert_eq!(table.len(), 7);
    for (name, p0, script) in table {
        let (prog, code) = load(&format!("{fixture}\nmain = {p0}\n"));
        passes(&name, &prog, &code, &script);
    }
    let bulk = conformance("fixtures/bulk.sl");
    let s7 = conformance("spawn/S7.sl");
    for op in OPERATORS {
        let (prog, code) = load(&format!("{bulk}\n{}", s7.replace("OP", op)));
        passes(&format!("S7 with {op}"), &prog, &code, &directive(&s7, "script").unwrap());
    }
}

/// The contract cases are not cases of the specification. Each pins down a clause of the
/// implementation contract (§5, F2, F4, F6) or of a rule of §3 that the normative suites
/// leave to a single waiter, a single message or a single owner; the reference machine
/// establishes their required events (`streamlog-psi`, `tests/suites.rs`).
#[test]
fn contract_cases_c1_to_c13() {
    let fixture = conformance("fixtures/contract.sl");
    let mut table: Vec<(String, String, String)> = cases(&conformance("contract/cases.txt"))
        .into_iter()
        .map(|(name, p0, script)| (name, format!("{fixture}\nmain = {p0}\n"), script))
        .collect();
    // C7 and C8 are parallel compositions, in files of their own.
    for name in ["C7", "C8"] {
        let case = conformance(&format!("contract/{name}.sl"));
        table.push((name.to_string(), format!("{fixture}\n{case}"), directive(&case, "script").unwrap()));
    }
    assert_eq!(table.len(), 13);
    for (name, src, script) in table {
        let (prog, code) = load(&src);
        passes(&name, &prog, &code, &script);
    }
}

#[test]
fn single_component_bulk_cases() {
    let fixture = conformance("fixtures/bulk.sl");
    let table = conformance("bulk/cases.txt");
    let mut runs = 0;
    for (name, program, events) in cases(&table) {
        for op in operators(&name, &program) {
            let what = format!("{name} with `{op}`");
            let (prog, code) = load(&format!("{fixture}\nmain = {PREFIX} {}\n", program.replace("OP", op)));

            // Under the controlled harness, with the default script.
            let mut test_mode =
                ControlledRun::new(code.clone(), &[]).unwrap_or_else(|e| panic!("{what}: {e}"));
            let result = run_default(&mut test_mode, &[]).unwrap_or_else(|e| panic!("{what}: {e}"));
            let required = parse_script(&prog, &events).unwrap();
            let required: Vec<String> = required.iter().map(ToString::to_string).collect();
            assert_eq!(result.trace(), required.join(" "), "{what}\n{}", result.log.join("\n"));
            // The batch record of §5.1 is about `@gpu all`: no other form is staged.
            let batches = test_mode.test_log().expect("the test mode keeps the record").batches;
            assert!(op == "@gpu all" || batches.is_empty(), "{what}: {batches:?}");

            // "The required events are the same under every schedule."
            passes(&what, &prog, &code, &events);
            runs += 1;
        }
    }
    // 16 cases with three operators, G11 with two, G16 with one.
    assert_eq!(runs, 16 * 3 + 2 + 1);
}

#[test]
fn g10_the_mismatch_with_an_owned_future() {
    let fixture = conformance("fixtures/bulk.sl");
    let case = conformance("bulk/G10.sl");
    let labels = directive(&case, "labels").unwrap();
    let labels: Vec<&str> = labels.split_whitespace().collect();
    let events = directive(&case, "events").unwrap();
    for op in OPERATORS {
        let (prog, code) = load(&format!("{fixture}\n{}", case.replace("OP", op)));
        let before_outcome = parse_controlled(&prog, &directive(&case, "before-outcome").unwrap()).unwrap();
        let mut test_mode = ControlledRun::new(code.clone(), &labels).unwrap();
        let result =
            run_default(&mut test_mode, &before_outcome).unwrap_or_else(|e| panic!("G10 with {op}: {e}"));
        assert_eq!(result.trace(), events, "G10 with `{op}`\n{}", result.log.join("\n"));

        // The waiter's event is ordered by the poisoning under every schedule.
        passes(&format!("G10 with {op}"), &prog, &code, &format!("{events} inspect(φ) = Err(fail)"));
    }
}

fn scripted_case(file: &str, scripts: usize) {
    let fixture = conformance("fixtures/bulk.sl");
    let case = conformance(file);
    let labels = directive(&case, "labels").unwrap();
    let labels: Vec<&str> = labels.split_whitespace().collect();
    let scripts_found = named(&case, "script");
    let events: Vec<(String, String)> = named(&case, "events");
    assert_eq!(scripts_found.len(), scripts, "{file}");
    for op in OPERATORS {
        let (prog, code) = load(&format!("{fixture}\n{}", case.replace("OP", op)));
        for (name, script) in &scripts_found {
            let required = &events
                .iter()
                .find(|(n, _)| n == name)
                .unwrap_or_else(|| panic!("{file}: no events for {name}"))
                .1;
            let script = parse_controlled(&prog, script).unwrap_or_else(|e| panic!("{file} {name}: {e}"));
            let mut test_mode = ControlledRun::new(code.clone(), &labels).unwrap();
            let result = run_script(&mut test_mode, &script)
                .unwrap_or_else(|e| panic!("{file} {name} with {op}: {e}"));
            assert_eq!(&result.trace(), required, "{file} {name} with `{op}`\n{}", result.log.join("\n"));
        }
    }
}

#[test]
fn g12_routing_under_both_orders_of_the_continuations() {
    scripted_case("bulk/G12.sl", 4);
}

#[test]
fn g17_a_failing_and_a_succeeding_request_pending_together() {
    scripted_case("bulk/G17.sl", 2);
}

#[test]
fn script_errors_are_reported_and_do_nothing() {
    let fixture = conformance("fixtures/bulk.sl");
    let case = conformance("bulk/G17.sl").replace("OP", "tabled all");
    let (prog, code) = load(&format!("{fixture}\n{case}"));
    let run_with = |script: &str| {
        let script = parse_controlled(&prog, script).unwrap();
        let mut test_mode = ControlledRun::new(code.clone(), &["W1", "W2", "F", "G"]).unwrap();
        run_script(&mut test_mode, &script)
    };
    // A release of a task that stands at a query.
    let e = run_with("release(F) reach(F,1) release(F)").unwrap_err();
    assert!(e.contains("script error"), "{e}");
    // A release of a suspended task.
    let e = run_with("release(W1) suspended(W1) release(W1)").unwrap_err();
    assert!(e.contains("script error"), "{e}");
    // A commit of a task that is between queries.
    let e = run_with("release(G) commit(G,1) commit(G,2)").unwrap_err();
    assert!(e.contains("script error"), "{e}");
    // A commit with the wrong query number.
    let e = run_with("release(F) commit(F,2)").unwrap_err();
    assert!(e.contains("script error"), "{e}");
    // A notification the command did not report.
    let e = run_with("release(F) suspended(F)").unwrap_err();
    assert!(e.contains("did not report"), "{e}");
    // A script that does not fit the program: a task could still move at the end.
    let e = run_with("release(F) reach(F,1)").unwrap_err();
    assert!(e.contains("does not fit the program"), "{e}");
    // A program outside the fragment is not a test program.
    let spawn = conformance("fixtures/spawn.sl");
    let (_, code) = load(&format!("{spawn}\nmain = (νφ:int) spawn late(φ!) . spawn show(φ) . 0\n"));
    assert!(ControlledRun::new(code, &[]).is_err());
}

#[test]
fn g19_a_lone_query_under_load() {
    let fixture = conformance("fixtures/bulk.sl");
    let case = conformance("bulk/G19.sl");
    let (prog, code) = load(&format!("{fixture}\n{case}"));
    // `spin` never ends; with one worker the query is answered only if `spin` yields (F1).
    passes("G19", &prog, &code, &directive(&case, "script").unwrap());
}

fn next(machine: &Machine) -> Event {
    machine.next_event(Duration::from_secs(30)).expect("an event within the watchdog")
}

#[test]
fn the_deadlock_diagnostic_names_the_task_the_future_and_its_owner() {
    let fixture = conformance("fixtures/controls.sl");
    let (_, code) = load(&format!("{fixture}\nmain = (νφ:int) wait φ(x) . (φ! := 0) . 0\n"));
    let machine = Machine::start(code, Config { collect: Some(1), workers: 2, ..Config::traced() });
    assert_eq!(next(&machine), Event::Halt(Outcome::Deadlocked));
    let report = machine.deadlock_report();
    assert!(report.starts_with("deadlock: 1 task remains, and none can move"), "{report}");
    assert!(report.contains("waitf(φ#0)"), "{report}");
    assert!(report.contains("`φ#0` is unresolved; this task itself owns `φ#0!`"), "{report}");
    assert!(report.contains("cycle: task 0 → task 0"), "{report}");

    // Two tasks that wait for one another through two futures, and a third blocked on a
    // channel that nobody reads.
    let src = "proc a : +fut(int) × prom(int)\n\
               a(f, u) :- wait f(x) . (u := x) . 0\n\
               proc full : +ch(int)\n\
               full(c) :- c⟨1⟩ . c⟨2⟩ . 0\n\
               main = (νφ:int) (νψ:int) (νc:int, 1) spawn a(φ, ψ!) . spawn a(ψ, φ!) . spawn full(c) . 0\n";
    let (_, code) = load(src);
    let machine = Machine::start(code, Config { collect: Some(1), workers: 4, ..Config::traced() });
    assert_eq!(next(&machine), Event::Halt(Outcome::Deadlocked));
    let report = machine.deadlock_report();
    assert!(report.starts_with("deadlock: 3 tasks remain, and none can move"), "{report}");
    assert!(report.contains("blk(c#2)"), "{report}");
    assert!(report.contains("the mailbox of `c#2` holds 1 of 1 messages"), "{report}");
    assert!(report.contains("cycle: task "), "{report}");
}

#[test]
fn a_run_ended_from_outside_says_whether_it_was_waiting() {
    let fixture = conformance("fixtures/spawn.sl");
    let (_, code) = load(&format!("{fixture}\nmain = (νφ:int) spawn late(φ!) . spawn show(φ) . 0\n"));
    let machine = Machine::start(code, Config { collect: Some(1), workers: 3, ..Config::traced() });
    assert_eq!(next(&machine), Event::Quiescent);
    assert_eq!(machine.receiving().iter().map(ToString::to_string).collect::<Vec<_>>(), ["go"]);
    let report = machine.interrupt();
    assert!(report.contains("waiting for input on go (the state was quiescent)"), "{report}");
    assert!(report.contains("no error was shown (no `err` label)"), "{report}");
    assert!(report.contains("2 tasks remained"), "{report}");
}

#[test]
fn the_task_limit_stops_the_run_with_a_diagnostic() {
    let fixture = conformance("fixtures/spawn.sl");
    let (_, code) = load(&format!("{fixture}\nmain = spawn fork(0) . 0\n"));
    let machine =
        Machine::start(code, Config { collect: Some(1), workers: 4, max_tasks: 500, ..Config::traced() });
    match next(&machine) {
        Event::Stopped(Stop::Resource(why)) => assert!(why.contains("500 live tasks"), "{why}"),
        other => panic!("expected a resource stop, found {other:?}"),
    }
    let report = machine.interrupt();
    assert!(report.contains("the state was not quiescent"), "{report}");
    assert!(machine.census().live <= 500);
    assert!(machine.task_list().contains("runnable, at"), "{}", machine.task_list());
}
