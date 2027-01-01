//! The type-checking regression cases of specification §2.6 (N1–N71), and acceptance of
//! every example and fixture of the specification.

use std::fs;
use std::path::PathBuf;
use streamlog_check::check_program;
use streamlog_core::{Column, Program, Symbol, Table, Term, Ty};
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
        109,
        "N1–N71, the controls of N12, N16, N18 (two), N20, N22, N29, N38, N39, N44, N52, N59, N63, N65, N67, N70, N71, the second programs of N30, N31 (two), N34 (two), N41 (two), N45, N50 (two), N55, N66 (two), N68 (five), N70 (two), and N40 beside `len`"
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

/// The rows of a table that hold constants of its types are taken without the inference (a
/// table may have millions). Whatever the cell, that has to agree with the inference, which
/// looks at every row as soon as one of them is wrong: so each row is checked alone and beside
/// one that no table may have.
#[test]
fn rows_taken_without_the_inference_are_those_it_accepts() {
    let types = ["int", "rat", "string", "c", "d", "set(int)", "list(int)", "option(c)"];
    let datas = "data c = red | green\ndata d = dark | with(int)\n";
    let constant = |name: &str| Term::constant(name, 0);
    let with = |name: &str, args: Vec<Term>| {
        let Term::Ctor(c, _) = &constant(name) else { unreachable!() };
        Term::Ctor(c.clone(), args.into())
    };
    let ascribed = |t: Term, ty: Ty| Term::Asc(Box::new((t, ty)));
    let half =
        loaded("table t : -rat rows (1/2)\nmain = 0").tables[&Symbol::new("t")].cell(0, 0).into_owned();
    let cells = [
        Term::int(1),
        half.clone(),
        Term::Str("red".into()),
        constant("red"),
        constant("dark"),
        constant("nil"),
        constant("none"),
        constant("cons"),
        constant("with"),
        constant("nowhere"),
        with("with", vec![Term::int(1)]),
        with("red", vec![Term::int(1)]),
        Term::set(vec![Term::int(1)]),
        Term::Tup(vec![Term::int(1)].into()),
        ascribed(Term::int(1), Ty::Rat),
        ascribed(Term::int(1), Ty::Int),
        ascribed(half, Ty::Rat),
        ascribed(constant("red"), Ty::Rat),
    ];
    let no_row = vec![Term::Tup(vec![].into())];
    for ty in types {
        let mut prog = loaded(&format!("{datas}table t : -{ty}\nmain = 0"));
        // No program declares a name twice, but a host may make one: the first counts.
        prog.datas.last_mut().unwrap().alts.push((Symbol::new("red"), Vec::new()));
        // The messages about the rows alone, without those about the declarations.
        let of_table = |table: Table| -> Vec<String> {
            let mut prog = prog.clone();
            prog.tables.insert(Symbol::new("t"), table.into());
            let errors = check_program(&prog).err().unwrap_or_default();
            errors.iter().map(ToString::to_string).filter(|e| e.contains("table t")).collect()
        };
        let messages = |rows: Vec<Vec<Term>>| of_table(rows.into());
        // By columns, as the table of a file is kept: every constant of a column counts, wherever it stands in its list.
        // (A file holds no terms with their types.)
        let of_file =
            |cell: &&Term| matches!(cell, Term::Int(_) | Term::Rat(_) | Term::Str(_) | Term::Ctor(..));
        for (i, a) in cells.iter().enumerate().filter(|(_, cell)| of_file(cell)) {
            for b in cells[i..].iter().filter(of_file) {
                let rows = Table::of_rows(vec![vec![a.clone()], vec![b.clone()]]);
                let columns = Table::of_pieces(vec![vec![Column::of(vec![a.clone(), b.clone()])]]);
                assert!(columns.as_columns().is_some());
                assert_eq!(of_table(columns), of_table(rows), "{a} and {b} in a column of {ty}");
            }
        }
        let beside = messages(vec![no_row.clone()]).len();
        assert_eq!(beside, 1, "{ty}");
        let one = cells.iter().map(|cell| vec![cell.clone()]);
        let others = cells.iter().map(|cell| vec![cell.clone(), Term::int(1)]);
        for row in one.chain(others).chain([vec![]]) {
            let mut slowly = messages(vec![row.clone(), no_row.clone()]);
            slowly.truncate(slowly.len() - beside);
            assert_eq!(messages(vec![row.clone()]), slowly, "{row:?} in a column of {ty}");
        }
    }
    let accepted = |ty: &str, cell: &str| verdict(&format!("{datas}table t : -{ty} rows ({cell})\nmain = 0"));
    assert!(
        accepted("c", "green").is_ok() && accepted("rat", "1").is_ok() && accepted("d", "green").is_err()
    );
}

/// A program as loaded, without the verdict of the checker.
fn loaded(src: &str) -> Program {
    load_formal(src).unwrap_or_else(|ds| panic!("{src}: {}", ds[0]))
}
