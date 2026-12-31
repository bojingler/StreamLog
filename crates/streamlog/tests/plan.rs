//! `streamlog plan` and `run --bulk-report` (docs/reference/queries.md, *Plans*): the components in
//! the order of evaluation, the steps of each rule, the rows of each round, the same on
//! every device but for the times; and the statuses; negated calls of specification v0.12.

use std::path::{Path, PathBuf};
use std::process::Command;

const BIN: &str = env!("CARGO_BIN_EXE_streamlog");

fn dir(name: &str) -> PathBuf {
    let dir = std::env::temp_dir().join(format!("streamlog-plan-{name}-{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&dir);
    std::fs::create_dir_all(&dir).unwrap();
    dir
}

fn run(dir: &Path, args: &[&str]) -> (Option<i32>, String, String) {
    let out = Command::new(BIN).current_dir(dir).args(args).output().unwrap();
    (
        out.status.code(),
        String::from_utf8_lossy(&out.stdout).to_string(),
        String::from_utf8_lossy(&out.stderr).to_string(),
    )
}

/// The report with its times taken out: the last part of each round line and of the
/// summary.
fn untimed(report: &str) -> String {
    report
        .lines()
        .map(|l| {
            if l.trim_start().starts_with("round ") {
                l.rsplit_once("; ").map_or(l, |(head, _)| head).to_string()
            } else if l.contains(" component") && l.contains(" rounds, ") {
                l.rsplit_once(", ").map_or(l, |(head, _)| head).to_string()
            } else {
                l.to_string()
            }
        })
        .collect::<Vec<_>>()
        .join("\n")
}

const REACH: &str = "data node = a | b | c | d
Ext: out : ch(set(node))
table edge : −node × −node rows (a,b), (b,c), (c,d), (d,d)
pred path : −node × −node
path(x, y) :- edge(x, y) . 0
path(x, y) :- (∃z:node) edge(x, z) . path(z, y) . 0
pred loop : −node
loop(x) :- edge(x, x) . 0
pred up : −node × −node
up(x, y) :- path(x, y) . x < y . 0
P₀ = (∃s:set(node)) (∃y:node) (s = @gpu all(y : path(a, y))) . out⟨s⟩ . 0
";

#[test]
fn the_plan_and_the_rounds_of_a_query() {
    let d = dir("query");
    std::fs::write(d.join("reach.sl"), REACH).unwrap();
    let (status, out, err) = run(&d, &["plan", "reach.sl", "up(a, Y) . loop(Y)"]);
    assert_eq!((status, err.as_str()), (Some(0), ""));
    assert_eq!(
        untimed(&out),
        "component 1 of 4: loop
  clause 1 of loop, reach.sl:8: loop(x1) :- edge(x1, x1)
    1. edge(x1, x1)  scan; select column 2 = column 1; a table
  round 1: loop +1 (1); 1 inference
  round 2: loop +0 (1); 0 inferences
component 2 of 4, recursive: path
  clause 1 of path, reach.sl:5: path(x1, x2) :- edge(x1, x2) (round 1 only: it reads no predicate of its component)
    1. edge(x1, x2)  scan; a table
  clause 2 of path, reach.sl:6: path(x1, x3) :- edge(x1, x2), path(x2, x3)
    1. edge(x1, x2)  scan; a table
    2. path(x2, x3)  join on x2; of this component: from round 2, the rows the last round added
  round 1: path +4 (4); 4 inferences
  round 2: path +2 (6); 4 inferences
  round 3: path +1 (7); 1 inference
  round 4: path +0 (7); 0 inferences
component 3 of 4: up
  clause 1 of up, reach.sl:10: up(x1, x2) :- path(x1, x2), ord::lt(x1, x2)
    1. path(x1, x2)     scan; complete, from an earlier component
    2. ord::lt(x1, x2)  test, applied once x1 and x2 are bound
  round 1: up +6 (6); 6 inferences
  round 2: up +0 (6); 0 inferences
component 4 of 4: the query (query)
  the query: query(x1) :- up(a, x1), loop(x1)
    1. up(a, x1)  scan; select column 1 = a; complete, from an earlier component
    2. loop(x1)   join on x1; complete, from an earlier component
  round 1: query +1 (1); 1 inference
  round 2: query +0 (1); 0 inferences
cores: 4 components, 10 rounds, 15 rows derived, 17 inferences"
    );
    // The same plan and the same rows on every device but `rows`, which counts no rounds.
    for device in ["cpu", "host"] {
        let (status, other, _) = run(&d, &["plan", "reach.sl", "up(a, Y) . loop(Y)", "--device", device]);
        assert_eq!(status, Some(0));
        assert_eq!(untimed(&other).replace(&format!("{device}: "), "cores: "), untimed(&out), "{device}");
    }
    let (_, rows, _) = run(&d, &["plan", "reach.sl", "up(a, Y) . loop(Y)", "--device", "rows"]);
    assert_eq!(
        rows,
        "rows: 15 rows derived by the definition, the iteration of T_p, which counts no rounds\n"
    );
}

/// A recursion that keeps an argument and reaches few of all pairs: 400 rings of ten nodes.
#[test]
fn the_plan_says_that_a_recursion_is_evaluated_for_each_value() {
    let d = dir("values");
    let edges: String = (0..4000).map(|i| format!("{i}\t{}\n", i / 10 * 10 + (i + 1) % 10)).collect();
    std::fs::write(d.join("edges.tsv"), edges).unwrap();
    for (rule, which) in [("p(X, Y), e(Y, Z)", "first"), ("e(X, Y), p(Y, Z)", "second")] {
        let src = format!(
            ":- table e(-int, -int) from \"edges.tsv\".\n:- pred p(-int, -int).\np(X, Y) :- e(X, Y).\n\
             p(X, Z) :- {rule}.\n:- ext n : ch(int).\n\
             main :- S = @gpu all(Y : p(7, Y)), once set::card(S, N), n ! N.\n"
        );
        std::fs::write(d.join("rings.kl1"), src).unwrap();
        let (status, out, err) = run(&d, &["plan", "rings.kl1", "p(X, Y)"]);
        assert_eq!((status, err.as_str()), (Some(0), ""));
        let said = format!(
            "\n  for each value: after the first round, all others for one value of the {which} argument after the \
             other, on the host; 4000 values have rows;"
        );
        assert!(out.contains(&said), "{out}");
        assert!(untimed(&out).contains("\n  round 10: p +4000 (40000); 4000 inferences\n"), "{out}");
        assert!(untimed(&out).contains("\n  round 11: p +0 (40000); 4000 inferences\n"), "{out}");
        assert_eq!(run(&d, &["run", "rings.kl1"]).1, "n!10\n");
    }
}

#[test]
fn a_run_reports_the_evaluation_at_load_on_standard_error() {
    let d = dir("run");
    std::fs::write(d.join("reach.sl"), REACH).unwrap();
    let (status, out, err) = run(&d, &["run", "reach.sl", "--bulk-report"]);
    assert_eq!((status, out.as_str()), (Some(0), "out!{b,c,d}\n"));
    assert!(
        err.starts_with(
            "bulk report: ext(p) of the GPU-eligible predicates, computed at load\ncomponent 1 of 3: loop\n"
        ),
        "{err}"
    );
    assert!(err.contains("\ncores: 3 components, 8 rounds, 14 rows derived, 16 inferences, "), "{err}");
    let (_, _, on_cpu) = run(&d, &["run", "reach.sl", "--bulk-report", "--device", "cpu"]);
    assert!(on_cpu.contains("\ncpu: 3 components, 8 rounds, 14 rows derived, 16 inferences, "), "{on_cpu}");
}

/// A program whose rules all read sets that tasks hold: nothing is computed at load, and the
/// report says where to look instead.
#[test]
fn a_report_with_nothing_to_compute_at_load_points_to_the_counters() {
    let d = dir("held");
    std::fs::write(
        d.join("held.kl1"),
        ":- data node = a | b.\n:- ext out : ch(set(node)).\n:- pred has(+set(node), -node).\n\
         has(S, X) :- member(X, S).\nmain :- R = @gpu all(X : has({a, b}, X)), out ! R.\n",
    )
    .unwrap();
    let (status, out, err) = run(&d, &["run", "held.kl1", "--bulk-report"]);
    assert_eq!((status, out.as_str()), (Some(0), "out!{a,b}\n"), "{err}");
    assert!(err.contains("\ncores: nothing to compute at load; "), "{err}");
}

#[test]
fn queries_outside_ext_and_unknown_devices_are_refused() {
    let d = dir("refused");
    std::fs::write(d.join("reach.sl"), REACH).unwrap();
    std::fs::write(d.join("len.kl1"), ":- ext out : ch(int).\n:- pred len(+list(int), -int).\nlen([], 0).\nlen([_ | T], N) :- len(T, M), N = M + 1.\nmain :- out ! 1.\n").unwrap();
    let (status, _, err) = run(&d, &["plan", "len.kl1", "len([1], N)"]);
    assert_eq!(status, Some(64), "{err}");
    assert!(err.contains("not over GPU-eligible predicates"), "{err}");
    let (status, _, err) = run(&d, &["plan", "reach.sl", "path(a, Y)", "--device", "abacus"]);
    assert_eq!(status, Some(64), "{err}");
    assert!(err.contains("there is no device `abacus`"), "{err}");
}

/// Specification v0.12: `far` negates a recursive predicate of a component below, `low` a
/// test (the inverse test, its arguments swapped); `many` counts, which is computed on the
/// CPU at load and read by `busy` as a table; `hop` has a relation position, which a query
/// cannot pass.
const FAR: &str = "data node = a | b | c | d
Ext: out : ch(set(node))
table edge : −node × −node rows (a,b), (b,c), (c,d), (d,d)
table node : −node rows (a), (b), (c), (d)
pred path : −node × −node
path(x, y) :- edge(x, y) . 0
path(x, y) :- (∃z:node) edge(x, z) . path(z, y) . 0
pred far : −node
far(x) :- node(x) . ¬path(a, x) . 0
pred low : −node
low(x) :- node(x) . ¬ord::lt(b, x) . 0
pred many : −node × −int
many(x, n) :- node(x) . (n = count{y:node | edge(x, y)}) . 0
pred busy : −node
busy(x) :- many(x, 1) . 0
pred hop : +set(pair(node, node)) × −node × −node
hop(e, x, y) :- member(pair(x, y), e) . 0
P₀ = (∃s:set(node)) (∃y:node) (s = @gpu all(y : far(y))) . out⟨s⟩ . 0
";

#[test]
fn negated_calls_are_anti_joins_and_aggregates_are_reductions() {
    let d = dir("far");
    std::fs::write(d.join("far.sl"), FAR).unwrap();
    let (status, out, err) = run(&d, &["plan", "far.sl", "far(Y)"]);
    assert_eq!((status, err.as_str()), (Some(0), ""));
    assert_eq!(untimed(&out), "component 1 of 3, recursive: path
  clause 1 of path, far.sl:6: path(x1, x2) :- edge(x1, x2) (round 1 only: it reads no predicate of its component)
    1. edge(x1, x2)  scan; a table
  clause 2 of path, far.sl:7: path(x1, x3) :- edge(x1, x2), path(x2, x3)
    1. edge(x1, x2)  scan; a table
    2. path(x2, x3)  join on x2; of this component: from round 2, the rows the last round added
  round 1: path +4 (4); 4 inferences
  round 2: path +2 (6); 4 inferences
  round 3: path +1 (7); 1 inference
  round 4: path +0 (7); 0 inferences
component 2 of 3: far
  clause 1 of far, far.sl:9: far(x1) :- node(x1), ¬path(a, x1)
    1. node(x1)      scan; a table
    2. ¬path(a, x1)  anti-join on x1: keeps the rows that match no row; complete, from an earlier component
  round 1: far +1 (1); 1 inference
  round 2: far +0 (1); 0 inferences
component 3 of 3: the query (query)
  the query: query(x1) :- far(x1)
    1. far(x1)  scan; complete, from an earlier component
  round 1: query +1 (1); 1 inference
  round 2: query +0 (1); 0 inferences
cores: 3 components, 8 rounds, 9 rows derived, 11 inferences");
    let (status, out, err) = run(&d, &["plan", "far.sl", "low(Y)"]);
    assert_eq!((status, err.as_str()), (Some(0), ""));
    assert!(out.contains("low(x1) :- node(x1), ord::le(x1, b)\n"), "{out}");
    assert!(out.contains("\n  round 1: low +2 (2); "), "{out}");
    let (status, out, _) = run(&d, &["run", "far.sl", "--device", "cores"]);
    assert_eq!((status, out.as_str()), (Some(0), "out!{a}\n"));
    let (status, out, err) = run(&d, &["plan", "far.sl", "busy(X)"]);
    assert_eq!((status, err.as_str()), (Some(0), ""));
    // The aggregate is a reduction on the device (`reduce`), with 0 for the nodes without
    // an edge; `busy` reads `many` as an earlier component.
    assert!(
        out.contains("    2. x3 = count{x2 | edge(x1, x2)}  reduce per x1 over distinct tuples, 0 where no row matches, then join; a table\n"),
        "{out}"
    );
    assert!(
        out.contains("    1. many(x1, 1)  scan; select column 2 = 1; complete, from an earlier component\n"),
        "{out}"
    );
    assert!(out.contains("\n  round 1: busy +4 (4); "), "{out}");
    let (status, _, err) = run(&d, &["plan", "far.sl", "hop({pair(a,b)}, a, Y)"]);
    assert_eq!(status, Some(64), "{err}");
    assert!(err.contains("is not a relation parameter of the clause"), "{err}");
}

/// What a device cannot compute, a run computes on the CPU. A report asked for with it must not change that.
#[test]
fn numbers_beyond_a_device_fail_neither_the_report_nor_the_plan() {
    let d = dir("beyond");
    let program = ":- ext out : ch(set(int)).\n:- table t(-int) = {(1), (2), (2000000000)}.\n:- pred q(-int).\n\
                   q(N) :- t(X), N = X * 2.\nmain :- T = @gpu all(X : q(X)), out ! T.\n";
    std::fs::write(d.join("beyond.kl1"), program).unwrap();
    let why = "arith: a result does not fit in 32 bits";
    for device in [&[][..], &["--device", "cpu"]] {
        let (status, out, err) = run(&d, &[&["run", "beyond.kl1", "--bulk-report"], device].concat());
        assert_eq!((status, out.as_str()), (Some(0), "out!{2,4,4000000000}\n"), "{err}");
        assert!(err.contains(why) && err.contains("computed on the CPU"), "{err}");
        assert_eq!(err.matches("did not compute the extensions").count(), 1, "{err}");
        let (status, out, err) = run(&d, &[&["plan", "beyond.kl1", "q(X)"], device].concat());
        assert_eq!(status, Some(0), "{err}");
        assert!(out.contains(why) && out.contains("a run computes it on the CPU"), "{out}");
    }
}
