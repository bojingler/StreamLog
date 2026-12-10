//! The behavioural controls (specification §5.3) and the spawn suite (§5.2) on the
//! reference machine, under every interleaving.

use std::fs;
use std::path::PathBuf;
use streamlog_check::elaborate;
use streamlog_core::{Label, Program};
use streamlog_harness::{Item, parse_script, run_uncontrolled};
use streamlog_psi::{Coverage, End, Machine, Schedule, Silent, UncontrolledRun, check_script, run, validate};
use streamlog_syntax::load_formal;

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

fn explore(name: &str, src: &str, script: &str) -> Coverage {
    let prog = load(src);
    let script = parse_script(&prog, script).unwrap_or_else(|e| panic!("{name}: {e}"));
    let machine = Machine::new(&prog).unwrap();
    check_script(&machine, machine.initial(), &script, 2_000_000, true)
        .unwrap_or_else(|e| panic!("{name}: {e}"))
}

#[test]
fn behavioural_controls_b1_to_b27() {
    let fixture = conformance("fixtures/controls.sl");
    let table = cases(&conformance("controls/cases.txt"));
    assert_eq!(table.len(), 28, "B1–B27 and the `once` variant of B7");
    for (name, p0, trace) in table {
        let coverage = explore(&name, &format!("{fixture}\nmain = {p0}\n"), &trace);
        assert!(coverage.ends >= 1, "{name}");
        println!("{name}: {coverage:?}");
    }
}

#[test]
fn spawn_suite_s1_to_s5_under_every_interleaving() {
    let fixture = conformance("fixtures/spawn.sl");
    for (name, p0, script) in cases(&conformance("spawn/cases.txt")) {
        if name.starts_with("S6") {
            continue;
        }
        let coverage = explore(&name, &format!("{fixture}\nmain = {p0}\n"), &script);
        println!("{name}: {coverage:?}");
    }
}

#[test]
fn spawn_suite_s6_under_the_fair_scheduler() {
    let fixture = conformance("fixtures/spawn.sl");
    for (name, p0, script) in cases(&conformance("spawn/cases.txt")) {
        if !name.starts_with("S6") {
            continue;
        }
        let prog = load(&format!("{fixture}\nmain = {p0}\n"));
        let script = parse_script(&prog, &script).unwrap();
        let [Item::Event(expected), Item::Stop] = script.as_slice() else {
            panic!("{name}: unexpected script")
        };
        let machine = Machine::new(&prog).unwrap();
        let mut state = machine.initial();
        let mut seen: Option<Label> = None;
        // The harness stops the run when it has seen the event.
        let mut observe = |s: &streamlog_psi::State, f: &streamlog_psi::Fired| {
            validate(&machine, s)?;
            if f.label.is_visible() {
                seen = Some(f.label.clone());
                return Err("stop".to_string());
            }
            Ok(())
        };
        let result = run(&machine, &mut state, &Schedule::RoundRobin, &mut Silent, 10_000, &mut observe);
        match result {
            Err(stop) if stop == "stop" => assert_eq!(seen.as_ref(), Some(expected), "{name}"),
            Err(why) => panic!("{name}: {why}"),
            Ok((_, End::Budget)) => {
                panic!("{name}: `{expected}` did not occur within the step budget under round-robin")
            }
            Ok((trace, end)) => panic!("{name}: the run ended ({end:?}) with {trace:?}"),
        }
    }
}

/// The contract cases (`conformance/contract`) are not cases of the specification: they
/// were written for the parallel runtime. Their required events are established here, on
/// the reference machine: under every interleaving, or, for the ones that never end, under
/// the round-robin scheduler.
#[test]
fn contract_cases_c1_to_c12() {
    let fixture = conformance("fixtures/contract.sl");
    let mut table: Vec<(String, String, String)> = cases(&conformance("contract/cases.txt"))
        .into_iter()
        .map(|(name, p0, script)| (name, format!("{fixture}\nmain = {p0}\n"), script))
        .collect();
    // C7 and C8 are parallel compositions, in files of their own.
    for name in ["C7", "C8"] {
        let case = conformance(&format!("contract/{name}.sl"));
        let script = case.lines().find_map(|l| l.strip_prefix("% script:")).unwrap().trim().to_string();
        table.push((name.to_string(), format!("{fixture}\n{case}"), script));
    }
    assert_eq!(table.len(), 12);
    for (name, src, script) in table {
        if !script.ends_with("stop") {
            let coverage = explore(&name, &src, &script);
            println!("{name}: {coverage:?}");
            continue;
        }
        let prog = load(&src);
        let script = parse_script(&prog, &script).unwrap();
        let [Item::Event(expected), Item::Stop] = script.as_slice() else {
            panic!("{name}: unexpected script")
        };
        let machine = Machine::new(&prog).unwrap();
        let mut state = machine.initial();
        let mut seen: Option<Label> = None;
        let mut observe = |s: &streamlog_psi::State, f: &streamlog_psi::Fired| {
            validate(&machine, s)?;
            if f.label.is_visible() {
                seen = Some(f.label.clone());
                return Err("stop".to_string());
            }
            Ok(())
        };
        let result = run(&machine, &mut state, &Schedule::RoundRobin, &mut Silent, 10_000, &mut observe);
        match result {
            Err(stop) if stop == "stop" => assert_eq!(seen.as_ref(), Some(expected), "{name}"),
            Err(why) => panic!("{name}: {why}"),
            Ok((_, End::Budget)) => {
                panic!("{name}: `{expected}` did not occur within the step budget under round-robin")
            }
            Ok((trace, end)) => panic!("{name}: the run ended ({end:?}) with {trace:?}"),
        }
    }
}

/// The same cases as single runs through the uncontrolled harness (§5.2), the form in
/// which every machine runs them: here under forty seeded random schedules each.
///
/// S6a and S6b are left to the round-robin test above. They require a fair scheduler in
/// the sense of §5 (bounded bypass), and uniform random choice is not one: in S6b the
/// task set grows with every step, so the wait for `emit` has no bound.
#[test]
fn controls_and_spawn_suite_as_single_runs_through_the_harness() {
    let mut programs: Vec<(String, String, String)> = Vec::new();
    let controls = conformance("fixtures/controls.sl");
    for (name, p0, trace) in cases(&conformance("controls/cases.txt")) {
        programs.push((name, format!("{controls}\nmain = {p0}\n"), trace));
    }
    let spawn = conformance("fixtures/spawn.sl");
    for (name, p0, script) in cases(&conformance("spawn/cases.txt")) {
        if !name.starts_with("S6") {
            programs.push((name, format!("{spawn}\nmain = {p0}\n"), script));
        }
    }
    let bulk = conformance("fixtures/bulk.sl");
    let s7 = conformance("spawn/S7.sl");
    let s7_script = s7.lines().find_map(|l| l.strip_prefix("% script:")).unwrap().trim().to_string();
    for op in ["all", "tabled all", "@gpu all"] {
        programs.push((
            format!("S7 with {op}"),
            format!("{bulk}\n{}", s7.replace("OP", op)),
            s7_script.clone(),
        ));
    }
    assert_eq!(programs.len(), 28 + 5 + 3);
    for (name, src, script) in programs {
        let prog = load(&src);
        let script = parse_script(&prog, &script).unwrap();
        let machine = Machine::new(&prog).unwrap();
        for seed in 0..40 {
            let mut test_mode = UncontrolledRun::new(&machine, seed);
            // The watchdog: every one of these programs halts or waits long before this.
            test_mode.budget = 100_000;
            run_uncontrolled(&mut test_mode, &script).unwrap_or_else(|e| panic!("{name}, seed {seed}: {e}"));
        }
    }
}

#[test]
fn spawn_suite_s7_for_each_operator() {
    let fixture = conformance("fixtures/bulk.sl");
    let case = conformance("spawn/S7.sl");
    let script = case.lines().find_map(|l| l.strip_prefix("% script:")).unwrap().trim().to_string();
    for op in ["all", "tabled all", "@gpu all"] {
        let src = format!("{fixture}\n{}", case.replace("OP", op));
        let coverage = explore(&format!("S7 with {op}"), &src, &script);
        println!("S7 with {op}: {coverage:?}");
    }
}
