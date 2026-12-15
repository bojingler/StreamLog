//! `streamlog plan` and `run --bulk-report` (docs/syntax.md, *Plans*): the components in
//! the order of evaluation, the steps of each rule, the rows of each round, the same on
//! every device but for the times; and the statuses.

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
