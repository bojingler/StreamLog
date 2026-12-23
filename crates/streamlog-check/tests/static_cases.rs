//! The type-checking regression cases of specification §2.6 (N1–N70), and acceptance of
//! every example and fixture of the specification.

use std::fs;
use std::path::PathBuf;
use streamlog_check::check_program;
use streamlog_syntax::{load_formal, load_kl1, program_to_kl1};

fn conformance() -> PathBuf {
    PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("../../conformance")
}

/// Loads and checks a program; `Err` carries every diagnostic as text.
fn verdict(src: &str) -> Result<(), Vec<String>> {
    let prog = load_formal(src).map_err(|ds| ds.iter().map(ToString::to_string).collect::<Vec<_>>())?;
    check_program(&prog).map_err(|es| es.iter().map(ToString::to_string).collect())
}

fn directive<'a>(src: &'a str, key: &str) -> Option<&'a str> {
    src.lines().find_map(|l| l.strip_prefix(&format!("% {key}:")).map(str::trim))
}

#[test]
fn n_cases_have_the_verdicts_of_section_2_6() {
    let mut names: Vec<_> =
        fs::read_dir(conformance().join("static")).unwrap().map(|e| e.unwrap().path()).collect();
    names.sort();
    assert_eq!(
        names.len(),
        107,
        "N1–N70, the controls of N12, N16, N18 (two), N20, N22, N29, N38, N39, N44, N52, N59, N63, N65, N67, N70, the second programs of N30, N31 (two), N34 (two), N41 (two), N45, N50 (two), N55, N66 (two), N68 (five), N70 (two), and N40 beside `len`"
    );
    for path in names {
        let src = fs::read_to_string(&path).unwrap();
        let expect = directive(&src, "expect").unwrap();
        let got = verdict(&src);
        match (expect, &got) {
            ("accept", Ok(())) => {}
            ("reject", Err(msgs)) => {
                // Rejected for the reason the specification gives, not for another one.
                let reason = directive(&src, "reason").unwrap();
                assert!(
                    msgs.iter().any(|m| m.contains(reason)),
                    "{}: rejected, but not because of `{reason}`: {msgs:?}",
                    path.display()
                );
            }
            _ => panic!("{}: expected {expect}, got {got:?}", path.display()),
        }
    }
}

/// The verdicts do not depend on the concrete syntax: each case that the front-end reads
/// is printed in the KL1-flavoured syntax, read back and judged again.
#[test]
fn n_cases_have_the_same_verdicts_in_the_kl1_flavoured_syntax() {
    let mut names: Vec<_> =
        fs::read_dir(conformance().join("static")).unwrap().map(|e| e.unwrap().path()).collect();
    names.sort();
    let mut judged = 0;
    for path in names {
        let src = fs::read_to_string(&path).unwrap();
        // Some cases are rejected before the checker sees them (N4: a non-linear head).
        let Ok(prog) = load_formal(&src) else { continue };
        let printed = program_to_kl1(&prog).unwrap_or_else(|e| panic!("{}: {e}", path.display()));
        let again = load_kl1(&printed).unwrap_or_else(|d| panic!("{}: {d:?}\n{printed}", path.display()));
        let expect = directive(&src, "expect").unwrap();
        let got = check_program(&again).map_err(|es| es.iter().map(ToString::to_string).collect::<Vec<_>>());
        match (expect, &got) {
            ("accept", Ok(())) => {}
            ("reject", Err(msgs)) => {
                // Variables are capitalised in this syntax, so the comparison ignores case.
                let reason = directive(&src, "reason").unwrap().to_lowercase();
                assert!(
                    msgs.iter().any(|m| m.to_lowercase().contains(&reason)),
                    "{}: rejected, but not because of `{reason}`: {msgs:?}\n{printed}",
                    path.display()
                );
            }
            _ => panic!("{}: expected {expect}, got {got:?}\n{printed}", path.display()),
        }
        judged += 1;
    }
    assert!(judged >= 8, "only {judged} cases reached the checker");
}

#[test]
fn examples_and_fixtures_are_well_typed() {
    for name in ["examples/ex1.sl", "examples/ex2.sl", "examples/ex3.sl"] {
        let src = fs::read_to_string(conformance().join(name)).unwrap();
        verdict(&src).unwrap_or_else(|e| panic!("{name}: {e:?}"));
    }
    for name in ["fixtures/bulk.sl", "fixtures/spawn.sl", "fixtures/controls.sl"] {
        let src = fs::read_to_string(conformance().join(name)).unwrap() + "\nmain = 0\n";
        verdict(&src).unwrap_or_else(|e| panic!("{name}: {e:?}"));
    }
}

#[test]
fn rejections_beyond_the_table() {
    // B1 of §5.3 is well-typed although it deadlocks: a checker that rejects it is wrong.
    verdict("main = (νφ:int) wait φ(x) . (φ! := 0) . 0").unwrap();
    // A promise that is never used: no weakening.
    let e = verdict("main = (νφ:int) 0").unwrap_err();
    assert!(e[0].contains("never used"), "{e:?}");
    // Both branches of `if` must use the same capabilities.
    let e =
        verdict("table t : -int rows (1)\nmain = (νφ:int) (exists x:int) if t(x) then (φ! := x) . 0 else 0")
            .unwrap_err();
    assert!(e[0].contains("branches"), "{e:?}");
    // The else-branch does not see the bindings of the query.
    let e = verdict(
        "ext out : ch(int)\ntable t : -int rows (1)\nmain = (exists x:int) if t(x) then 0 else out<x> . 0",
    )
    .unwrap_err();
    assert!(e[0].contains("ground"), "{e:?}");
    // Variables of the query are not ground after `all` unless they occur in the destination.
    let e = verdict(
        "ext out : ch(int)\ntable t : -int rows (1)\nmain = (exists s:set(int)) (exists y:int) (s = all(y : t(y))) . out<y> . 0",
    )
    .unwrap_err();
    assert!(e[0].contains("ground"), "{e:?}");
    // Local variables of a pure clause must be grounded (§2.4).
    let e = verdict("pred p : -int\np(x) :- (exists z:int) (x = 1) . 0\nmain = 0").unwrap_err();
    assert!(e[0].contains("must be ground"), "{e:?}");
    // `tabled all` needs a GPU-eligible predicate; `copy` has an input.
    let e = verdict(
        "pred copy : +int * -int\ncopy(i, o) :- (o = i) . 0\nmain = (exists s:set(int)) (exists y:int) (s = tabled all(y : copy(1, y))) . 0",
    )
    .unwrap_err();
    assert!(e[0].contains("GPU-eligible"), "{e:?}");
    // Environment payloads must be external (§1.6).
    let e = verdict("ext out : ch(ch(int))\nmain = 0").unwrap_err();
    assert!(e[0].contains("external"), "{e:?}");
    // Sets of channels are not expressible (§1.2).
    let e = verdict("main = (exists s:set(ch(int))) 0").unwrap_err();
    assert!(e[0].contains("name-free"), "{e:?}");
    // A write capability cannot be sent (§2.5 remarks): it is not a term.
    assert!(verdict("main = (νφ:int) (νc:int, 1) c<φ!> . 0").is_err());
}
