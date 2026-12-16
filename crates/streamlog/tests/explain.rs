//! `streamlog explain` (docs/syntax.md, *Explanations*): one derivation per answer, of least
//! stage, then the first clause, then the least premises; tables written and read from
//! files located by their lines; repeated subtrees; tests of built-ins; JSON; statuses;
//! negated calls and aggregates of specification v0.12.

use std::path::{Path, PathBuf};
use std::process::Command;

const BIN: &str = env!("CARGO_BIN_EXE_streamlog");

fn dir(name: &str) -> PathBuf {
    let dir = std::env::temp_dir().join(format!("streamlog-explain-{name}-{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&dir);
    std::fs::create_dir_all(dir.join("data")).unwrap();
    dir
}

/// `streamlog explain` run in `dir`, so that the files it names are relative to it.
fn explain(dir: &Path, args: &[&str]) -> (Option<i32>, String, String) {
    let out = Command::new(BIN).current_dir(dir).arg("explain").args(args).output().unwrap();
    (
        out.status.code(),
        String::from_utf8_lossy(&out.stdout).to_string(),
        String::from_utf8_lossy(&out.stderr).to_string(),
    )
}

/// `edge` has a written row and rows from a file; `path` has the clause that goes one edge
/// first, so a path of three edges is derived at stage 4 and never by a longer route; `up`
/// tests the order of its two nodes.
const REACH: &str = "data node = a | b | c | d
Ext: out : ch(int)
table edge : −node × −node rows (a,b) from \"data/edges.tsv\"
pred path : −node × −node
path(x, y) :- edge(x, y) . 0
path(x, y) :- (∃z:node) edge(x, z) . path(z, y) . 0
pred up : −node × −node
up(x, y) :- path(x, y) . x < y . 0
P₀ = out⟨1⟩ . 0
";

fn setup(name: &str) -> PathBuf {
    let d = dir(name);
    std::fs::write(d.join("reach.sl"), REACH).unwrap();
    std::fs::write(d.join("data/edges.tsv"), "# after a\nb\tc\nc\td\nd\ta\n").unwrap();
    d
}

#[test]
fn an_answer_is_explained_by_one_derivation_with_its_places() {
    let d = setup("tree");
    let (status, out, err) = explain(&d, &["reach.sl", "path(a, d)"]);
    assert_eq!((status, err.as_str()), (Some(0), ""));
    assert_eq!(
        out,
        "path(a, d)            clause 2 of path, reach.sl:6
├─ edge(a, b)         table edge, reach.sl:3
└─ path(b, d)         clause 2 of path, reach.sl:6
   ├─ edge(b, c)      table edge, data/edges.tsv:2
   └─ path(c, d)      clause 1 of path, reach.sl:5
      └─ edge(c, d)   table edge, data/edges.tsv:3
"
    );
    // The same on every run.
    assert_eq!(explain(&d, &["reach.sl", "path(a, d)"]).1, out);
}

#[test]
fn every_answer_in_order_with_tests_and_repeated_subtrees() {
    let d = setup("answers");
    let (status, out, _) = explain(&d, &["reach.sl", "up(a, Y)", "--answers", "2"]);
    assert_eq!(status, Some(0));
    assert_eq!(
        out,
        "Y = b
up(a, b)           clause 1 of up, reach.sl:8
├─ path(a, b)      clause 1 of path, reach.sl:5
│  └─ edge(a, b)   table edge, reach.sl:3
└─ ord::lt(a, b)   built-in

Y = c
up(a, c)              clause 1 of up, reach.sl:8
├─ path(a, c)         clause 2 of path, reach.sl:6
│  ├─ edge(a, b)      table edge, reach.sl:3
│  └─ path(b, c)      clause 1 of path, reach.sl:5
│     └─ edge(b, c)   table edge, data/edges.tsv:2
└─ ord::lt(a, c)      built-in
"
    );
    // An atom whose derivation was shown is shown again without it.
    let (_, out, _) = explain(&d, &["reach.sl", "path(b, d) . path(b, d)"]);
    assert!(
        out.lines()
            .any(|l| l.starts_with("path(b, d) ") && l.ends_with(" clause 2 of path, reach.sl:6 (as above)")),
        "{out}"
    );
    assert_eq!(out.matches("edge(c, d)").count(), 1, "{out}");
}

#[test]
fn json_lines_no_answer_and_queries_outside_ext() {
    let d = setup("json");
    let (status, out, _) = explain(&d, &["reach.sl", "path(c, Y)", "--json"]);
    assert_eq!(status, Some(0));
    let lines: Vec<&str> = out.lines().collect();
    assert_eq!(lines.len(), 4, "{out}");
    assert!(lines[0].starts_with("{\"answer\": {\"Y\": \"a\"}, \"derivation\": [{\"atom\": \"path(c, a)\", \"by\": \"clause 2 of path\", \"at\": \"reach.sl:6\", \"premises\": ["), "{}", lines[0]);
    for line in lines {
        assert!(streamlog_syntax::data::parse_json(line, 0).is_ok(), "{line}");
    }
    // No answer, and why: an atom without a row, or atoms that do not agree.
    assert_eq!(
        explain(&d, &["reach.sl", "path(a, a) . edge(d, d)"]),
        (Some(1), "no\n".into(), "streamlog: edge(d, d) matches no row of edge\n".into())
    );
    assert_eq!(
        explain(&d, &["reach.sl", "edge(a, Y) . edge(Y, a)"]).2,
        "streamlog: each atom matches rows (edge(a, Y): 1 row, edge(Y, a): 1 row), but no values satisfy them all together\n"
    );
    std::fs::write(d.join("lists.kl1"), ":- ext out : ch(int).\n:- pred len(+list(int), -int).\nlen([], 0).\nlen([_ | T], N) :- len(T, M), N = M + 1.\nmain :- out ! 1.\n").unwrap();
    let (status, _, err) = explain(&d, &["lists.kl1", "len([1, 2], N)"]);
    assert_eq!(status, Some(64), "{err}");
    assert!(err.contains("not over GPU-eligible predicates"), "{err}");
}

/// Specification v0.12: `root` negates a call, `fan` counts and `last` takes the greatest
/// of the rows of a recursive predicate, which is complete before they read it.
const V012: &str = "data node = a | b | c | d
Ext: out : ch(int)
table edge : −node × −node rows (a,b), (b,c), (c,d), (a,c)
pred path : −node × −node
path(x, y) :- edge(x, y) . 0
path(x, y) :- (∃z:node) edge(x, z) . path(z, y) . 0
pred src : −node
src(x) :- (∃y:node) edge(x, y) . 0
pred dst : −node
dst(y) :- (∃x:node) edge(x, y) . 0
pred root : −node
root(x) :- src(x) . ¬dst(x) . 0
pred fan : −node × −int
fan(x, n) :- src(x) . (n = count{y:node | path(x, y)}) . 0
pred last : −node × −node
last(x, m) :- src(x) . (m = max{y:node | path(x, y)}) . 0
P₀ = out⟨1⟩ . 0
";

#[test]
fn negated_calls_and_aggregates_are_explained_by_what_they_read() {
    let d = dir("v012");
    std::fs::write(d.join("v012.sl"), V012).unwrap();
    let (status, out, err) = explain(&d, &["v012.sl", "root(x)"]);
    assert_eq!((status, err.as_str()), (Some(0), ""));
    assert_eq!(
        out,
        "x = a
root(a)            clause 1 of root, v012.sl:12
├─ src(a)          clause 1 of src, v012.sl:8
│  └─ edge(a, b)   table edge, v012.sl:3
└─ ¬dst(a)         no row of dst
"
    );
    let (status, out, _) = explain(&d, &["v012.sl", "fan(a, n)"]);
    assert_eq!(status, Some(0));
    assert_eq!(
        out,
        "n = 3
fan(a, 3)                      clause 1 of fan, v012.sl:14
├─ src(a)                      clause 1 of src, v012.sl:8
│  └─ edge(a, b)               table edge, v012.sl:3
└─ count{y | path(a, y)} = 3   aggregate over 3 rows of path
   ├─ path(a, b)               clause 1 of path, v012.sl:5
   │  └─ edge(a, b)            table edge, v012.sl:3
   ├─ path(a, c)               clause 1 of path, v012.sl:5
   │  └─ edge(a, c)            table edge, v012.sl:3
   └─ path(a, d)               clause 2 of path, v012.sl:6
      ├─ edge(a, c)            table edge, v012.sl:3
      └─ path(c, d)            clause 1 of path, v012.sl:5
         └─ edge(c, d)         table edge, v012.sl:3
"
    );
    let (status, out, _) = explain(&d, &["v012.sl", "last(x, m)", "--answers", "2"]);
    assert_eq!(status, Some(0));
    assert_eq!(
        out,
        "x = a, m = d
last(a, d)                   clause 1 of last, v012.sl:16
├─ src(a)                    clause 1 of src, v012.sl:8
│  └─ edge(a, b)             table edge, v012.sl:3
└─ max{y | path(a, y)} = d   aggregate over 3 rows of path
   ├─ path(a, b)             clause 1 of path, v012.sl:5
   │  └─ edge(a, b)          table edge, v012.sl:3
   ├─ path(a, c)             clause 1 of path, v012.sl:5
   │  └─ edge(a, c)          table edge, v012.sl:3
   └─ path(a, d)             clause 2 of path, v012.sl:6
      ├─ edge(a, c)          table edge, v012.sl:3
      └─ path(c, d)          clause 1 of path, v012.sl:5
         └─ edge(c, d)       table edge, v012.sl:3

x = b, m = d
last(b, d)                   clause 1 of last, v012.sl:16
├─ src(b)                    clause 1 of src, v012.sl:8
│  └─ edge(b, c)             table edge, v012.sl:3
└─ max{y | path(b, y)} = d   aggregate over 2 rows of path
   ├─ path(b, c)             clause 1 of path, v012.sl:5
   │  └─ edge(b, c)          table edge, v012.sl:3
   └─ path(b, d)             clause 2 of path, v012.sl:6
      ├─ edge(b, c)          table edge, v012.sl:3
      └─ path(c, d)          clause 1 of path, v012.sl:5
         └─ edge(c, d)       table edge, v012.sl:3
"
    );
    let (status, out, _) = explain(&d, &["v012.sl", "fan(x, n)", "--json"]);
    assert_eq!(status, Some(0));
    assert_eq!(out.lines().count(), 3, "{out}");
    for line in out.lines() {
        assert!(streamlog_syntax::data::parse_json(line, 0).is_ok(), "{line}");
    }
    assert!(
        out.contains(
            r#"{"atom": "count{y | path(a, y)} = 3", "by": "aggregate over 3 rows of path", "premises": ["#
        ),
        "{out}"
    );
    // No answer: `d` is a destination.
    assert_eq!(
        explain(&d, &["v012.sl", "root(d)"]),
        (Some(1), "no\n".into(), "streamlog: root(d) matches no row of root\n".into())
    );
}
