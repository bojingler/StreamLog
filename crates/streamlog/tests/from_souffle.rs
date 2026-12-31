//! `tools/from-souffle.py`: programs for Soufflé, translated, give the rows that Soufflé's rules define, and what cannot be translated is
//! refused with its line. The expected rows are written by hand here; the page `docs/integrations/souffle.md` says how the translator does on
//! Soufflé's own test programs.

use std::fs;
use std::path::{Path, PathBuf};
use std::process::Command;

fn python() -> Option<&'static str> {
    let found = ["python3", "python"].into_iter().find(|p| {
        Command::new(p)
            .args(["-I", "-c", "import sys; sys.exit(sys.version_info < (3, 8))"])
            .status()
            .is_ok_and(|s| s.success())
    });
    assert!(found.is_some() || std::env::var_os("GITHUB_ACTIONS").is_none(), "GitHub's machines have Python");
    found
}

fn folder(name: &str) -> PathBuf {
    let dir = Path::new(env!("CARGO_TARGET_TMPDIR")).join("from-souffle").join(name);
    let _ = fs::remove_dir_all(&dir);
    fs::create_dir_all(&dir).unwrap();
    dir
}

/// Translates `program` with the fact files; the words of the command that the translator prints, or its message.
fn translate(
    name: &str,
    program: &str,
    facts: &[(&str, &str)],
    options: &[&str],
) -> Option<(PathBuf, Result<Vec<String>, String>)> {
    let dir = folder(name);
    fs::write(dir.join("p.dl"), program).unwrap();
    for (file, text) in facts {
        fs::write(dir.join(file), text).unwrap();
    }
    let tool = Path::new(env!("CARGO_MANIFEST_DIR")).join("../../tools/from-souffle.py");
    let out = Command::new(python()?)
        .arg("-I")
        .arg(tool)
        .args(["p.dl", "--out", "out"])
        .args(options)
        .current_dir(&dir)
        .output()
        .unwrap();
    let text = |b: Vec<u8>| String::from_utf8(b).unwrap();
    let result = if out.status.success() {
        Ok(text(out.stdout).split_whitespace().skip(1).map(str::to_string).collect())
    } else {
        Err(text(out.stderr))
    };
    Some((dir, result))
}

/// The rows of each relation that the program puts out, and what it prints.
fn rows(
    name: &str,
    program: &str,
    facts: &[(&str, &str)],
    options: &[&str],
    want: &[(&str, &[&str])],
    printed: &str,
) {
    let Some((dir, words)) = translate(name, program, facts, options) else { return };
    let words = words.unwrap_or_else(|e| panic!("{name}: {e}"));
    let run = Command::new(env!("CARGO_BIN_EXE_streamlog")).args(&words).current_dir(&dir).output().unwrap();
    let kl1 = fs::read_to_string(dir.join("out").join("p.kl1")).unwrap();
    assert!(run.status.success(), "{name}: {}\n{kl1}", String::from_utf8_lossy(&run.stderr));
    assert_eq!(String::from_utf8_lossy(&run.stdout).replace("\r\n", "\n"), printed, "{name}\n{kl1}");
    for (relation, lines) in want {
        let text = fs::read_to_string(dir.join("out").join(format!("{relation}.csv"))).unwrap();
        let mut have: Vec<&str> = text.lines().collect();
        have.sort_unstable();
        assert_eq!(have, *lines, "{name}: {relation}\n{kl1}");
    }
}

#[test]
fn rules_facts_and_files_give_the_rows_of_souffle() {
    let program = r#"
// a comment, /* and */ another
.type Node <: symbol
.type Weight = number
.decl edge(x: Node, y: Node, w: Weight)
.input edge(delimiter=",", filename="edges.csv")
.decl path(x: Node, y: Node)
.output path
path(x, y) :- edge(x, y, _) ; (path(x, z), edge(z, y, _)).
.decl both, other(x: Node, y: Node)
.output both, other(IO=file)
both(x, y), other(y, x) :- path(x, y), path(y, x), x != y.
.decl sink(x: Node)
.output sink
sink(y) :- edge(_, y, _), !edge(y, _, _).
.decl any()
.output any
any() :- sink(_).
"#;
    let edges = "a,b,3\nb,a,4\nb,c,9\n#d,c\\d,1\n";
    let want: &[(&str, &[&str])] = &[
        ("path", &["\\#d\tc\\\\d", "a\ta", "a\tb", "a\tc", "b\ta", "b\tb", "b\tc"]),
        ("both", &["a\tb", "b\ta"]),
        ("other", &["a\tb", "b\ta"]),
        ("sink", &["c", "c\\\\d"]),
        ("any", &["0"]),
    ];
    rows("files", program, &[("edges.csv", edges)], &[], want, "");
}

#[test]
fn values_and_aggregates_are_those_of_souffle() {
    let program = r#"
.decl sold(shop: symbol, item: symbol, n: number)
sold("x", "pen", 3). sold("x", "ink", 3). sold("y", "pen", 0x10). sold("z", "pen", -4).
.decl shop(name: symbol)
shop(s) :- sold(s, _, _).
shop("w").
.decl total(shop: symbol, kinds: number, n: number)
.output total
total(s, k, n) :- shop(s), k = count : { sold(s, _, _) }, n = sum x : { sold(s, _, x) }.
.decl most(shop: symbol, n: number)
.output most
most(s, m + 1) :- shop(s), m = max x * 2 : { sold(s, _, x) }.
.decl above(shop: symbol, n: number)
.output above
above(s, c) :- sold(s, _, n), c = count : { sold(_, _, m), m > n }.
.decl word(w: symbol, n: number)
.output word
word(cat(s, "-", i), strlen(i)) :- sold(s, i, n), n >= 3, to_string(n) != "16".
.decl near(a: number, b: number)
.output near
near(min(n, 5), max(n, 5)) :- sold(_, _, n).
"#;
    let want: &[(&str, &[&str])] = &[
        ("total", &["w\t0\t0", "x\t2\t6", "y\t1\t16", "z\t1\t-4"]),
        ("most", &["x\t7", "y\t33", "z\t-7"]),
        ("above", &["x\t1", "y\t0", "z\t3"]),
        ("word", &["x-ink\t3", "x-pen\t3"]),
        ("near", &["-4\t5", "3\t5", "5\t16"]),
    ];
    rows("values", program, &[], &[], want, "");
}

#[test]
fn names_that_streamlog_reserves_and_sizes() {
    let program = ".decl main(all: number, ?x: number)\nmain(1, 2). main(2, 3).\n.decl Set(x: number)\n.printsize Set\nSet(x) :- main(x, ?x), ?x > 2.\n.decl set(x: number)\n.output set\nset(X) :- main(x, X), x = 1.\n.decl none(x: number)\n.printsize none\n";
    rows(
        "names",
        program,
        &[],
        &["--sizes"],
        &[],
        "sizes!counted(\"Set\",1)\nsizes!counted(\"none\",0)\nsizes!counted(\"set\",1)\n",
    );
}

#[test]
fn what_cannot_be_translated_is_refused_with_its_line() {
    for (what, program, message) in [
        (
            "counter",
            ".decl n(x: number)\nn(0).\nn(x + 1) :- n(x), x < 9.\n",
            "line 3: a value computed inside a recursion",
        ),
        (
            "record",
            ".type P = [x: number, y: number]\n.decl p(x: P)\n",
            "line 1: records and algebraic types",
        ),
        ("component", ".comp C { }\n", "line 1: the directive .comp"),
        ("float", "\n.decl p(x: float)\n", "line 2: the type float"),
        ("equivalence", ".decl p(x: number, y: number) eqrel\n", "line 1: relations declared eqrel"),
        (
            "unknown",
            ".decl p(x: number)\np(x) :- q(x).\n",
            "line 2: q, which is neither a relation declared before nor a function",
        ),
        (
            "unbound",
            ".decl p(x: number)\n.decl q(x: number)\np(x) :- !q(x).\n",
            "line 3: a rule with a variable that no atom binds",
        ),
        ("macro", "#define A 1\n", "run the C preprocessor first"),
        ("syntax", ".decl p(x: number)\np(1) : p(2).\n", "line 2: expected `.` and found `:`"),
    ] {
        let Some((dir, result)) = translate(&format!("refused-{what}"), program, &[], &[]) else { return };
        let told = result.expect_err(what);
        assert!(told.contains("p.dl: not translated: ") && told.contains(message), "{what}: {told}");
        assert!(!dir.join("out").exists(), "{what}: nothing is written");
    }
}
