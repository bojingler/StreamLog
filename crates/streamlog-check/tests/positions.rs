//! Where the messages of the checker stand (docs/reference/diagnostics.md, *Diagnostics*): the lowering
//! records the position of every node of every body (`Sources::spans`), and the checker
//! counts the same nodes in the same order to say which one a message is about.

use std::fs;
use std::path::{Path, PathBuf};
use streamlog_check::elaborate;
use streamlog_core::{Goal, Proc, Program};
use streamlog_syntax::load_file;

fn repo() -> PathBuf {
    PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("../..")
}

fn programs(dir: &Path, found: &mut Vec<PathBuf>) {
    for entry in fs::read_dir(dir).unwrap() {
        let path = entry.unwrap().path();
        if path.is_dir() {
            programs(&path, found);
        } else if path.extension().is_some_and(|e| e == "sl" || e == "kl1") {
            found.push(path);
        }
    }
}

fn proc_nodes(p: &Proc) -> usize {
    let mut count = 0;
    let mut stack = vec![p];
    while let Some(p) = stack.pop() {
        count += 1;
        match p {
            Proc::Nil => {}
            Proc::Act(_, rest)
            | Proc::NewChan(_, _, _, rest)
            | Proc::NewFut(_, _, rest)
            | Proc::Exists(_, _, rest) => stack.push(rest),
            Proc::If(_, a, b) | Proc::Par(a, b) | Proc::On(_, _, _, a, b) => {
                stack.push(a);
                stack.push(b);
            }
        }
    }
    count
}

fn goal_nodes(mut g: &Goal) -> usize {
    let mut count = 1;
    loop {
        match g {
            Goal::True => return count,
            Goal::Unify(_, _, rest)
            | Goal::Call(_, rest)
            | Goal::Exists(_, _, rest)
            | Goal::Not(_, rest)
            | Goal::Agg(_, rest) => {
                count += 1;
                g = rest;
            }
        }
    }
}

/// Every body has one position per node, as the checker counts them.
fn spans_cover_the_bodies(prog: &Program, name: &str) {
    let prog = prog.as_written();
    let spans = &prog.sources.spans;
    let mut bodies = 0;
    for (p, clauses) in &prog.clauses {
        for (i, c) in clauses.iter().enumerate() {
            let key = format!("clause {} of {p}", i + 1);
            let Some(s) = spans.get(&key) else { continue };
            assert_eq!(s.len(), goal_nodes(&c.body), "{name}: {key}");
            bodies += 1;
        }
    }
    for (q, clauses) in &prog.proc_clauses {
        if let ([c], Some(s)) = (clauses.as_slice(), spans.get(&format!("clause of {q}"))) {
            assert_eq!(s.len(), proc_nodes(&c.body), "{name}: clause of {q}");
            bodies += 1;
        }
    }
    assert_eq!(spans["main"].len(), proc_nodes(&prog.main), "{name}: main");
    // Every body the lowering recorded is one of the program's.
    assert_eq!(bodies + 1, spans.len(), "{name}");
}

#[test]
fn every_program_of_the_repository_has_a_position_for_every_node() {
    let mut files = Vec::new();
    for dir in ["conformance", "examples", "lib", "crates/streamlog-syntax/lib", "docs"] {
        if repo().join(dir).is_dir() {
            programs(&repo().join(dir), &mut files);
        }
    }
    let mut checked = 0;
    for path in &files {
        // Fixtures have no initial process, and some cases are refused by the reader.
        let Ok((prog, _)) = load_file(path) else { continue };
        spans_cover_the_bodies(&prog, &path.display().to_string());
        checked += 1;
    }
    assert!(checked >= 130, "only {checked} programs loaded");
}

/// The line and column where the first message of the checker stands.
fn first_message_at(src: &str, ext: &str) -> (u32, u32, String) {
    let dir = PathBuf::from(env!("CARGO_TARGET_TMPDIR")).join("positions");
    fs::create_dir_all(&dir).unwrap();
    let path = dir.join(format!("case.{ext}"));
    fs::write(&path, src).unwrap();
    let (mut prog, _) = load_file(&path).expect("the reader accepts the case");
    let sources = prog.sources.clone();
    let errors = elaborate(&mut prog).expect_err("the checker refuses the case");
    let e = &errors[0];
    let spot = sources.spot_at(&e.place, e.at.as_ref()).expect("a spot");
    (spot.line, spot.col, e.to_string())
}

#[test]
fn a_message_of_the_checker_stands_at_the_action_or_atom_it_is_about() {
    // An action of a procedure clause.
    let (l, c, m) = first_message_at(
        ":- ext out : ch(int).\n:- proc p(+int).\np(N) :- out ! N, X = N + 1, out ! Y, out ! X.\nmain :- p(1).\n",
        "kl1",
    );
    assert_eq!((l, c), (3, 29), "{m}");
    // A call in a pure clause.
    let (l, c, m) = first_message_at(
        "ext out : ch(int)\npred q : +int × −int\nq(a, b) :- (b = a) . 0\nq(a, b) :- (∃c:int) q(c, b) . 0\nmain = out⟨1⟩ . 0\n",
        "sl",
    );
    assert_eq!((l, c), (4, 21), "{m}");
    // The initial process.
    let (l, c, m) =
        first_message_at("ext out : ch(int)\nmain = out⟨1⟩ . (∃z:int) out⟨2⟩ . out⟨z⟩ . 0\n", "sl");
    assert_eq!((l, c), (2, 35), "{m}");
    // The third clause of a clause set, checked as a branch of the chain of `if`s.
    let (l, c, m) = first_message_at(
        ":- ext out : ch(int).\n:- proc p(+int).\np(0) :- out ! 0.\np(N) :- N > 5 | out ! N.\np(N) :- out ! 1, out ! M.\nmain :- p(1).\n",
        "kl1",
    );
    assert_eq!((l, c, m.starts_with("clause 3 of p")), (5, 18, true), "{m}");
    // A capability used twice is found after the continuation: at the action that moves it.
    let (l, c, m) = first_message_at(
        "proc w : prom(int)\nw(u) :- (u := 1) . 0\nmain = (νf:int) spawn w(f!) . spawn w(f!) . 0\n",
        "sl",
    );
    assert_eq!((l, c), (3, 17), "{m}");
    // A message about the end of a body stands where the clause begins.
    let (l, c, m) = first_message_at(
        "ext out : ch(int)\npred q : +int × −int\nq(a, b) :- (∃c:int) (c = a) . 0\nmain = out⟨1⟩ . 0\n",
        "sl",
    );
    assert_eq!((l, c), (3, 1), "{m}");
}
