//! `--write` of `run` and `ref run` (docs/reference/files.md, *Sets written to files*): the formats
//! and encodings, a written file read back as a table, `--append`, standard output,
//! `--decimals`, `--crlf`, and the statuses of wrong usage and of a file that cannot be
//! written, through the command line.

use std::path::{Path, PathBuf};
use std::process::Command;
use streamlog_syntax::data::{Encoding, decode};

const BIN: &str = env!("CARGO_BIN_EXE_streamlog");

fn dir(name: &str) -> PathBuf {
    let dir = std::env::temp_dir().join(format!("streamlog-write-{name}-{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&dir);
    std::fs::create_dir_all(&dir).unwrap();
    dir
}

fn run(args: &[&str]) -> (Option<i32>, String, String) {
    let out = Command::new(BIN).args(args).output().unwrap();
    (
        out.status.code(),
        String::from_utf8_lossy(&out.stdout).to_string(),
        String::from_utf8_lossy(&out.stderr).to_string(),
    )
}

fn file(dir: &Path, name: &str, src: &str) -> String {
    let path = dir.join(name);
    std::fs::write(&path, src).unwrap();
    path.to_str().unwrap().to_string()
}

/// Sends a closure of rows on `report`, prices on `prices` twice, and a list on `tree`.
const PROGRAM: &str = "data node = a | b | c | d
Ext: report : ch(set(pair(node,node))), prices : ch(set(pair(string,rat))), tree : ch(list(option(rat))), n : ch(int)
table edge : −node × −node rows (a,b), (b,c), (c,d)
pred path : −node × −node
path(x, y) :- edge(x, y) . 0
path(x, y) :- (∃z:node) edge(x, z) . path(z, y) . 0
pred tagged : −pair(node,node)
tagged(p) :- (∃x:node) (∃y:node) path(x, y) . p = pair(x, y) . 0
P₀ = (∃s:set(pair(node,node))) (∃p:pair(node,node)) (s = all(p : tagged(p))) . report⟨s⟩ .
  prices⟨{pair(\"tab\\there\", 1/3), pair(\"x\", 25/2)}⟩ . prices⟨{pair(\"y\", 3), pair(\"z\", -1/8)}⟩ .
  tree⟨[some(1/8), none]⟩ . n⟨1⟩ . 0
";

const REPORT: &str = "report!{pair(a,b),pair(a,c),pair(a,d),pair(b,c),pair(b,d),pair(c,d)}\n";

#[test]
fn rows_written_in_every_format_read_back_as_the_same_table() {
    let d = dir("formats");
    let p = file(&d, "p.sl", PROGRAM);
    for (name, extra) in [
        ("r.tsv", &[][..]),
        ("r.tab", &[][..]),
        ("r.json", &[][..]),
        ("r.jsonl", &[][..]),
        ("r.ndjson", &["--encoding", "report=utf-32be"][..]),
        ("r16.tsv", &["--encoding", "report=utf-16le", "--crlf"][..]),
        ("r.txt", &["--format", "report=jsonl", "--encoding", "report=utf-16be"][..]),
    ] {
        let target = d.join(name);
        let write = format!("report={}", target.display());
        for machine in [&["run"][..], &["ref", "run"][..]] {
            let _ = std::fs::remove_file(&target);
            let args: Vec<&str> = machine
                .iter()
                .copied()
                .chain([p.as_str(), "--write", &write])
                .chain(extra.iter().copied())
                .collect();
            let (status, out, err) = run(&args);
            assert_eq!((status, err.as_str()), (Some(0), ""), "{name}");
            assert!(!out.contains("report!"), "{name}: {out}");
            assert!(out.contains("prices!") && out.contains("n!1"), "{name}: {out}");
            // Read back as the table of another program, the same set.
            let format = if name == "r.txt" { " format \"jsonl\"" } else { "" };
            let back = file(
                &d,
                "back.sl",
                &format!(
                    "data node = a | b | c | d\nExt: report : ch(set(pair(node,node)))\n\
                     table r : −node × −node from \"{name}\"{format}\n\
                     pred t : −pair(node,node)\nt(p) :- (∃x:node) (∃y:node) r(x, y) . p = pair(x, y) . 0\n\
                     P₀ = (∃s:set(pair(node,node))) (∃p:pair(node,node)) (s = all(p : t(p))) . report⟨s⟩ . 0\n"
                ),
            );
            assert_eq!(run(&["run", &back]), (Some(0), REPORT.into(), String::new()), "{name} {machine:?}");
        }
        let bytes = std::fs::read(&target).unwrap();
        let (text, encoding) = decode(&bytes, None).unwrap();
        let expected = match extra.iter().position(|o| *o == "--encoding") {
            Some(i) => Encoding::parse(extra[i + 1].split_once('=').unwrap().1).unwrap(),
            None => Encoding::Utf8,
        };
        assert_eq!(encoding, expected, "{name}");
        assert!(!bytes.starts_with(&[0xEF, 0xBB, 0xBF]), "{name}: UTF-8 is written without a mark");
        assert_eq!(text.contains("\r\n"), extra.contains(&"--crlf"), "{name}");
    }
    assert_eq!(std::fs::read_to_string(d.join("r.tsv")).unwrap(), "a\tb\na\tc\na\td\nb\tc\nb\td\nc\td\n");
    assert_eq!(
        std::fs::read_to_string(d.join("r.json")).unwrap(),
        "[\n  [\"a\", \"b\"],\n  [\"a\", \"c\"],\n  [\"a\", \"d\"],\n  [\"b\", \"c\"],\n  [\"b\", \"d\"],\n  [\"c\", \"d\"]\n]\n"
    );
}

#[test]
fn rationals_are_written_exactly_or_with_the_places_asked_for() {
    let d = dir("decimals");
    let p = file(&d, "p.sl", PROGRAM);
    let target = d.join("prices.tsv");
    let write = format!("prices={}", target.display());
    // The last set replaces the file; --append keeps both.
    assert_eq!(run(&["run", &p, "--write", &write]).0, Some(0));
    assert_eq!(std::fs::read_to_string(&target).unwrap(), "y\t3\nz\t-0.125\n");
    let _ = std::fs::remove_file(&target);
    assert_eq!(run(&["run", &p, "--write", &write, "--append"]).0, Some(0));
    assert_eq!(std::fs::read_to_string(&target).unwrap(), "tab\\there\t1/3\nx\t12.5\ny\t3\nz\t-0.125\n");
    // Fixed places, rounded half to even: 1/3, 25/2, 3 and -1/8 at two places.
    let (status, out, _) = run(&["ref", "run", &p, "--write", "prices=-", "--decimals", "prices=2"]);
    assert_eq!(status, Some(0));
    assert!(out.contains("tab\\there\t0.33\nx\t12.50\n\ny\t3.00\nz\t-0.12\n"), "{out}");
    // JSON Lines: a decimal is a number, a rational without one a string.
    let (_, out, _) = run(&["run", &p, "--write", "prices=-", "--format", "prices=jsonl"]);
    assert!(
        out.contains("[\"tab\\there\", {\"rat\": \"1/3\"}]\n[\"x\", 12.5]\n\n[\"y\", 3]\n[\"z\", -0.125]\n"),
        "{out}"
    );
    // Any value, as JSON.
    let tree = d.join("tree.json");
    assert_eq!(
        run(&["run", &p, "--write", &format!("tree={}", tree.display()), "--decimals", "tree=1"]).0,
        Some(0)
    );
    assert_eq!(std::fs::read_to_string(&tree).unwrap(), "[{\"some\": [0.1]}, \"none\"]\n");
}

#[test]
fn wrong_usage_and_a_file_that_cannot_be_written_have_their_statuses() {
    let d = dir("errors");
    let p = file(&d, "p.sl", PROGRAM);
    for (args, expected) in [
        (vec!["--write", "nope=x.tsv"], "`nope`, which is no environment channel"),
        (vec!["--write", "n=x.tsv"], "a tab-separated file holds a set of rows"),
        (vec!["--write", "tree=x.jsonl"], "a JSON Lines file holds a set of rows"),
        (vec!["--write", "report=x.csv"], "names no format"),
        (vec!["--write", "report=x.json", "--append"], "a JSON file holds one value"),
        (vec!["--write", "report=x.tsv", "--encoding", "report=latin1"], "`latin1` is no encoding"),
        (vec!["--write", "report=x.tsv", "--decimals", "report=two"], "the places are a number"),
        (vec!["--format", "report=tsv"], "which no --write names"),
        (vec!["--write", "report"], "--write takes channel=…"),
        (vec!["--write", "report=a.tsv", "--write", "report=b.tsv"], "names the channel `report` twice"),
    ] {
        for machine in [&["run"][..], &["ref", "run"][..]] {
            let all: Vec<&str> =
                machine.iter().copied().chain([p.as_str()]).chain(args.iter().copied()).collect();
            let (status, out, err) = run(&all);
            assert_eq!((status, out.as_str()), (Some(64), ""), "{args:?}: {err}");
            assert!(err.contains(expected), "{args:?}: {err}");
        }
    }
    let missing = d.join("no/such/dir/r.tsv");
    let (status, _, err) = run(&["run", &p, "--write", &format!("report={}", missing.display())]);
    assert_eq!(status, Some(73), "{err}");
    assert!(err.contains("cannot write") && err.contains("report"), "{err}");
}
