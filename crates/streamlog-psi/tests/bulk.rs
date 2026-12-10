//! Backend conformance (specification §5.1) on the reference machine: the cases G1–G18,
//! G20 and G21 under the controlled harness, for each query operator, and G19 under the
//! fair scheduler.
//!
//! The reference machine is the evaluator the other machines are compared with, so what
//! these tests check is the specification itself: that the rules of §3, executed literally,
//! give the events its tables derive by hand.

use std::fs;
use std::path::PathBuf;
use streamlog_check::{check_program, elaborate};
use streamlog_core::Program;
use streamlog_harness::{Item, parse_controlled, parse_script, run_default, run_script};
use streamlog_psi::{ControlledRun, Machine, Schedule, Silent, check_script, run, validate};
use streamlog_syntax::{load_formal, load_kl1, program_to_kl1};

const OPERATORS: [&str; 3] = ["all", "tabled all", "@gpu all"];
const PREFIX: &str = "(∃s:set(node)) (∃sb:set(boxed)) (∃bset:set(node)) (∃sp:set(pair(node, node))) (∃ss:set(string)) (∃w:string) (∃x:node) (∃y:node) (∃z:node)";

fn conformance(name: &str) -> String {
    let path = PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("../../conformance").join(name);
    fs::read_to_string(&path).unwrap_or_else(|e| panic!("{}: {e}", path.display()))
}

fn load(src: &str) -> Program {
    let mut prog = load_formal(src).unwrap_or_else(|ds| {
        panic!("{}\n{src}", ds.iter().map(|d| d.to_string()).collect::<Vec<_>>().join("\n"))
    });
    elaborate(&mut prog).unwrap_or_else(|es| {
        panic!("{}\n{src}", es.iter().map(|e| e.to_string()).collect::<Vec<_>>().join("\n"))
    });
    prog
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

/// The operators a case is run with.
fn operators(name: &str, program: &str) -> Vec<&'static str> {
    if !program.contains("OP") {
        vec![""] // G16: written with `all`
    } else if name == "G11" {
        vec!["tabled all", "@gpu all"] // no completed trace under `all` (Theorem 4(c))
    } else {
        OPERATORS.to_vec()
    }
}

#[test]
fn single_component_cases_under_the_default_script() {
    let fixture = conformance("fixtures/bulk.sl");
    let table = conformance("bulk/cases.txt");
    let mut runs = 0;
    for row in table.lines().filter(|l| !l.starts_with('%') && !l.trim().is_empty()) {
        let cols: Vec<&str> = row.split(" | ").collect();
        assert_eq!(cols.len(), 4, "malformed case row: {row}");
        let (name, program, events) = (cols[0].trim(), cols[2].trim(), cols[3].trim());
        for op in operators(name, program) {
            let prog = load(&format!("{fixture}\nmain = {PREFIX} {}\n", program.replace("OP", op)));
            let machine = Machine::new(&prog).unwrap();

            // Under the harness, with the default script.
            let mut test_mode =
                ControlledRun::new(&machine, &[]).unwrap_or_else(|e| panic!("{name} with {op}: {e}"));
            let result = run_default(&mut test_mode, &[]).unwrap_or_else(|e| panic!("{name} with {op}: {e}"));
            let required = parse_script(&prog, events).unwrap();
            let required: Vec<String> = required.iter().map(ToString::to_string).collect();
            assert_eq!(result.trace(), required.join(" "), "{name} with `{op}`\n{}", result.log.join("\n"));

            // "The required events are the same under every schedule": all interleavings.
            let script = parse_script(&prog, events).unwrap();
            check_script(&machine, machine.initial(), &script, 2_000_000, true)
                .unwrap_or_else(|e| panic!("{name} with {op}, uncontrolled: {e}"));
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
        let prog = load(&format!("{fixture}\n{}", case.replace("OP", op)));
        let machine = Machine::new(&prog).unwrap();
        let before_outcome = parse_controlled(&prog, &directive(&case, "before-outcome").unwrap()).unwrap();
        let mut test_mode = ControlledRun::new(&machine, &labels).unwrap();
        let result =
            run_default(&mut test_mode, &before_outcome).unwrap_or_else(|e| panic!("G10 with {op}: {e}"));
        assert_eq!(result.trace(), events, "G10 with `{op}`\n{}", result.log.join("\n"));

        // The waiter's event is ordered by the poisoning under every schedule.
        let script = parse_script(&prog, &format!("{events} inspect(φ) = Err(fail)")).unwrap();
        check_script(&machine, machine.initial(), &script, 2_000_000, true)
            .unwrap_or_else(|e| panic!("G10 with {op}, uncontrolled: {e}"));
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
        let prog = load(&format!("{fixture}\n{}", case.replace("OP", op)));
        // The same program read back from its rendering in the KL1-flavoured syntax: the
        // components keep their order, so the labels and the scripts apply unchanged.
        let printed = program_to_kl1(&prog).unwrap();
        let reread = load_kl1(&printed).unwrap_or_else(|d| panic!("{file} with {op}: {d:?}\n{printed}"));
        check_program(&reread).unwrap_or_else(|e| panic!("{file} with {op}: {e:?}\n{printed}"));
        for (syntax, prog) in [("formal", &prog), ("KL1", &reread)] {
            let machine = Machine::new(prog).unwrap();
            for (name, script) in &scripts_found {
                let required = &events
                    .iter()
                    .find(|(n, _)| n == name)
                    .unwrap_or_else(|| panic!("{file}: no events for {name}"))
                    .1;
                // The KL1-flavoured syntax capitalises the names the `ν` prefix binds.
                let script = match syntax {
                    "KL1" => script.replace("inspect(φ)", "inspect(Φ)").replace("inspect(ψ)", "inspect(Ψ)"),
                    _ => script.clone(),
                };
                let script = parse_controlled(prog, &script).unwrap_or_else(|e| panic!("{file} {name}: {e}"));
                let mut test_mode = ControlledRun::new(&machine, &labels).unwrap();
                let result = run_script(&mut test_mode, &script)
                    .unwrap_or_else(|e| panic!("{file} {name} with {op} ({syntax}): {e}"));
                assert_eq!(
                    &result.trace(),
                    required,
                    "{file} {name} with `{op}` ({syntax})\n{}",
                    result.log.join("\n")
                );
            }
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
    let prog = load(&format!("{fixture}\n{case}"));
    let machine = Machine::new(&prog).unwrap();
    let run_with = |script: &str| {
        let script = parse_controlled(&prog, script).unwrap();
        let mut test_mode = ControlledRun::new(&machine, &["W1", "W2", "F", "G"]).unwrap();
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
    let prog = load(&format!("{spawn}\nmain = (νφ:int) spawn late(φ!) . spawn show(φ) . 0\n"));
    let machine = Machine::new(&prog).unwrap();
    assert!(ControlledRun::new(&machine, &[]).is_err());
}

#[test]
fn g19_a_lone_query_under_load() {
    let fixture = conformance("fixtures/bulk.sl");
    let case = conformance("bulk/G19.sl");
    let prog = load(&format!("{fixture}\n{case}"));
    let script = parse_script(&prog, &directive(&case, "script").unwrap()).unwrap();
    let [Item::Event(expected), Item::Stop] = script.as_slice() else { panic!("unexpected script") };
    let machine = Machine::new(&prog).unwrap();
    let mut state = machine.initial();
    let mut seen = None;
    let mut observe = |s: &streamlog_psi::State, f: &streamlog_psi::Fired| {
        validate(&machine, s)?;
        if f.label.is_visible() {
            seen = Some(f.label.clone());
            return Err("stop".to_string());
        }
        Ok(())
    };
    // `spin` never ends; the harness stops the run when it has seen the event.
    let result = run(&machine, &mut state, &Schedule::RoundRobin, &mut Silent, 10_000, &mut observe);
    assert_eq!(result.unwrap_err(), "stop");
    assert_eq!(seen.as_ref(), Some(expected));
}
