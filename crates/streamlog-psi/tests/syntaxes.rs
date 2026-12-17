//! Every program of the conformance suite, printed in each concrete syntax and read back,
//! is the same program: it is well-typed, it passes the same script under every
//! interleaving, and the exploration covers a state space of the same size.
//!
//! The KL1-flavoured front-end and the three printers are otherwise tested on the examples
//! only; here they meet every construct the suites use.

use std::fs;
use std::path::PathBuf;
use streamlog_check::check_program;
use streamlog_core::{Program, Style, program_to_string};
use streamlog_harness::parse_script;
use streamlog_psi::{Coverage, Machine, check_script};
use streamlog_syntax::{load_formal, load_kl1, program_to_kl1};

const OPERATORS: [&str; 3] = ["all", "tabled all", "@gpu all"];
const BULK_PREFIX: &str = "(∃s:set(node)) (∃sb:set(boxed)) (∃bset:set(node)) (∃sp:set(pair(node, node))) (∃ss:set(string)) (∃w:string) (∃x:node) (∃y:node) (∃z:node)";

fn conformance(name: &str) -> String {
    let path = PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("../../conformance").join(name);
    fs::read_to_string(&path).unwrap_or_else(|e| panic!("{}: {e}", path.display()))
}

fn directive(src: &str, key: &str) -> Option<String> {
    src.lines().find_map(|l| l.strip_prefix(&format!("% {key}:")).map(|v| v.trim().to_string()))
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

/// Every program of the suites that has a script for the uncontrolled harness and a finite
/// state space: name, source in the formal syntax, script.
fn programs() -> Vec<(String, String, String)> {
    let mut out = Vec::new();
    for name in ["ex1.sl", "ex2.sl", "ex3.sl"] {
        let src = conformance(&format!("examples/{name}"));
        let events = directive(&src, "events").unwrap();
        out.push((name.to_string(), src, events));
    }
    let controls = conformance("fixtures/controls.sl");
    for (name, p0, trace) in cases(&conformance("controls/cases.txt")) {
        out.push((name, format!("{controls}\nmain = {p0}\n"), trace));
    }
    let spawn = conformance("fixtures/spawn.sl");
    for (name, p0, script) in cases(&conformance("spawn/cases.txt")) {
        if !name.starts_with("S6") {
            out.push((name, format!("{spawn}\nmain = {p0}\n"), script));
        }
    }
    let contract = conformance("fixtures/contract.sl");
    for (name, p0, script) in cases(&conformance("contract/cases.txt")) {
        // C10 to C12 never end.
        if !script.ends_with("stop") {
            out.push((name, format!("{contract}\nmain = {p0}\n"), script));
        }
    }
    for name in ["C7", "C8"] {
        let case = conformance(&format!("contract/{name}.sl"));
        out.push((name.to_string(), format!("{contract}\n{case}"), directive(&case, "script").unwrap()));
    }
    let bulk = conformance("fixtures/bulk.sl");
    let s7 = conformance("spawn/S7.sl");
    let g10 = conformance("bulk/G10.sl");
    for op in OPERATORS {
        out.push((
            format!("S7 with {op}"),
            format!("{bulk}\n{}", s7.replace("OP", op)),
            directive(&s7, "script").unwrap(),
        ));
        let events = format!("{} inspect(φ) = Err(fail)", directive(&g10, "events").unwrap());
        out.push((format!("G10 with {op}"), format!("{bulk}\n{}", g10.replace("OP", op)), events));
    }
    for (name, p0, events) in cases(&conformance("bulk/cases.txt")) {
        let operators: Vec<&str> = if !p0.contains("OP") {
            vec![""]
        } else if name == "G11" {
            vec!["tabled all", "@gpu all"]
        } else {
            OPERATORS.to_vec()
        };
        for op in operators {
            let src = format!("{bulk}\nmain = {BULK_PREFIX} {}\n", p0.replace("OP", op));
            out.push((format!("{name} with {op}"), src, events.clone()));
        }
    }
    out
}

fn well_typed(what: &str, prog: &Program) {
    check_program(prog).unwrap_or_else(|es| {
        panic!("{what}: {}", es.iter().map(|e| e.to_string()).collect::<Vec<_>>().join("\n"))
    });
}

fn explore(what: &str, prog: &Program, script: &str) -> Coverage {
    let script = parse_script(prog, script).unwrap_or_else(|e| panic!("{what}: {e}"));
    let machine = Machine::new(prog).unwrap();
    check_script(&machine, machine.initial(), &script, 2_000_000, true)
        .unwrap_or_else(|e| panic!("{what}: {e}"))
}

/// The program printed in each syntax and read back, with the script as it is written for
/// that reading: the KL1-flavoured syntax capitalises the names the `ν` prefix binds.
fn readings(what: &str, prog: &Program, script: &str) -> Vec<(String, Program, String)> {
    let mut out = Vec::new();
    for (syntax, style) in [("formal", Style::Unicode), ("ASCII", Style::Ascii)] {
        let printed = program_to_string(prog, style);
        let again = load_formal(&printed).unwrap_or_else(|d| panic!("{what}, {syntax}: {d:?}\n{printed}"));
        out.push((format!("{what}, printed as {syntax}"), again, script.to_string()));
    }
    let printed = program_to_kl1(prog).unwrap_or_else(|e| panic!("{what}: {e}"));
    let again = load_kl1(&printed).unwrap_or_else(|d| panic!("{what}, KL1: {d:?}\n{printed}"));
    // Printing is stable: the program read back prints as the same text.
    assert_eq!(program_to_kl1(&again).unwrap(), printed, "{what}");
    let script = script.replace("inspect(φ)", "inspect(Φ)").replace("inspect(ψ)", "inspect(Ψ)");
    out.push((format!("{what}, printed as KL1"), again, script));
    out
}

#[test]
fn every_suite_program_is_the_same_program_in_each_syntax() {
    let programs = programs();
    // 3 examples, 28 controls, S1–S5, C1–C9 and C13, S7 and G10 for three operators, 51
    // single-component runs.
    assert_eq!(programs.len(), 3 + 28 + 5 + 10 + 3 + 3 + 51);
    for (name, src, script) in programs {
        let prog = load_formal(&src).unwrap_or_else(|d| panic!("{name}: {d:?}"));
        well_typed(&name, &prog);
        let expected = explore(&name, &prog, &script);
        for (what, again, script) in readings(&name, &prog, &script) {
            well_typed(&what, &again);
            assert_eq!(explore(&what, &again, &script), expected, "{what}");
        }
    }
}

/// The cases that never end (S6a, S6b, G19) have no state space to compare; they read back
/// well-typed, and print stably. G12 and G17 run under the controlled harness in both
/// syntaxes in `bulk.rs`.
#[test]
fn the_cases_that_never_end_read_back_well_typed() {
    let bulk = conformance("fixtures/bulk.sl");
    let g19 = conformance("bulk/G19.sl");
    let prog = load_formal(&format!("{bulk}\n{g19}")).unwrap();
    well_typed("G19", &prog);
    for (what, again, _) in readings("G19", &prog, "") {
        well_typed(&what, &again);
    }
    let spawn = conformance("fixtures/spawn.sl");
    for (name, p0, _) in cases(&conformance("spawn/cases.txt")) {
        if name.starts_with("S6") {
            let prog = load_formal(&format!("{spawn}\nmain = {p0}\n")).unwrap();
            for (what, again, _) in readings(&name, &prog, "") {
                well_typed(&what, &again);
            }
        }
    }
}
