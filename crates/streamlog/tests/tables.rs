//! Tables read from files (docs/reference/files.md, *Tables read from files*): the formats chosen by
//! the extension or a declared `format`, the encodings by the byte order mark, a declared
//! `encoding` or UTF-8, the rows at the types of their columns, and the messages for a file
//! that cannot be read, all through the command line.

use std::path::{Path, PathBuf};
use std::process::Command;

const BIN: &str = env!("CARGO_BIN_EXE_streamlog");

/// A fresh directory of its own for one test.
fn dir(name: &str) -> PathBuf {
    let dir = std::env::temp_dir().join(format!("streamlog-tables-{name}-{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&dir);
    std::fs::create_dir_all(dir.join("data")).unwrap();
    dir
}

/// The status, standard output and standard error of a command of `streamlog`.
fn run(args: &[&str]) -> (Option<i32>, String, String) {
    let out = Command::new(BIN).args(args).output().unwrap();
    (
        out.status.code(),
        String::from_utf8_lossy(&out.stdout).to_string(),
        String::from_utf8_lossy(&out.stderr).to_string(),
    )
}

/// A program in the formal syntax whose table `edge` reads `source` (the text after `from`)
/// besides its written row `(a,b)`, with a `string` and a `rat` column on `label`.
fn program(dir: &Path, name: &str, source: &str) -> PathBuf {
    let src = format!(
        "data node = a | b | c | d\n\
         data color = red | green\n\
         Ext: report : ch(set(node))\n\
         table edge : −node × −node rows (a,b) from {source}\n\
         pred path : −node × −node\n\
         path(x, y) :- edge(x, y) . 0\n\
         path(x, y) :- (∃z:node) edge(x, z) . path(z, y) . 0\n\
         P₀ = (∃s:set(node)) (∃y:node) (s = @gpu all(y : path(a, y))) . report⟨s⟩ . 0\n"
    );
    let path = dir.join(name);
    std::fs::write(&path, src).unwrap();
    path
}

fn utf16(text: &str, little: bool) -> Vec<u8> {
    let mut out = if little { vec![0xFF, 0xFE] } else { vec![0xFE, 0xFF] };
    for u in text.encode_utf16() {
        out.extend_from_slice(&if little { u.to_le_bytes() } else { u.to_be_bytes() });
    }
    out
}

fn utf32(text: &str, little: bool) -> Vec<u8> {
    let mut out = if little { vec![0xFF, 0xFE, 0, 0] } else { vec![0, 0, 0xFE, 0xFF] };
    for c in text.chars() {
        out.extend_from_slice(&if little { (c as u32).to_le_bytes() } else { (c as u32).to_be_bytes() });
    }
    out
}

#[test]
fn every_format_and_encoding_gives_the_same_table_on_both_machines() {
    let d = dir("formats");
    let tsv = "# the edges after a\nb\tc\r\nc\td\n\nb\tc\n";
    let json = "[[\"b\", \"c\"],\n [\"c\", \"d\"]]\n";
    let jsonl = "[\"b\", \"c\"]\n\n[\"c\", \"d\"]\n";
    let files: Vec<(&str, Vec<u8>, &str)> = vec![
        ("e.tsv", tsv.as_bytes().to_vec(), ""),
        ("e.tab", [&[0xEF, 0xBB, 0xBF][..], tsv.as_bytes()].concat(), ""),
        ("e16le.tsv", utf16(tsv, true), ""),
        ("e16be.tsv", utf16(tsv, false), ""),
        ("e32le.tsv", utf32(tsv, true), ""),
        ("e32be.tsv", utf32(tsv, false), ""),
        ("plain16.tsv", utf16(tsv, true)[2..].to_vec(), " encoding \"utf-16le\""),
        ("e.json", json.as_bytes().to_vec(), ""),
        ("e16.json", utf16(json, false), ""),
        ("e.jsonl", jsonl.as_bytes().to_vec(), ""),
        ("e.ndjson", utf32(jsonl, true), ""),
        ("e.txt", jsonl.as_bytes().to_vec(), " format \"jsonl\""),
    ];
    for (name, bytes, extra) in files {
        std::fs::write(d.join("data").join(name), bytes).unwrap();
        let prog = program(&d, &format!("{name}.sl"), &format!("\"data/{name}\"{extra}"));
        let p = prog.to_str().unwrap();
        for machine in [&["run"][..], &["ref", "run"][..]] {
            let args: Vec<&str> = machine.iter().copied().chain([p]).collect();
            assert_eq!(run(&args), (Some(0), "report!{b,c,d}\n".into(), String::new()), "{name} {machine:?}");
        }
    }
}

#[test]
fn cells_are_read_at_the_types_of_their_columns() {
    let d = dir("cells");
    std::fs::write(
        d.join("data/items.tsv"),
        "1\t-7/2\ttab\\there\tred\n123456789012345678901234567890\t3\t\tgreen\n",
    )
    .unwrap();
    std::fs::write(d.join("data/items.jsonl"), "[1, -4, \"tab\\there\", \"red\"]\n").unwrap();
    for file in ["items.tsv", "items.jsonl"] {
        let src = format!(
            "data color = red | green\n\
             Ext: out : ch(set(string))\n\
             table item : −int × −rat × −string × −color from \"data/{file}\"\n\
             pred red_label : −string\n\
             red_label(x) :- (∃n:int) (∃q:rat) item(n, q, x, red) . 0\n\
             P₀ = (∃s:set(string)) (∃x:string) (s = all(x : red_label(x))) . out⟨s⟩ . 0\n"
        );
        let prog = d.join(format!("{file}.sl"));
        std::fs::write(&prog, src).unwrap();
        let (status, out, err) = run(&["run", prog.to_str().unwrap()]);
        assert_eq!((status, out.as_str(), err.as_str()), (Some(0), "out!{\"tab\\there\"}\n", ""), "{file}");
    }
}

#[test]
fn a_file_that_cannot_be_read_is_an_error_with_its_place() {
    let d = dir("errors");
    let cases: Vec<(&str, Vec<u8>, &str, &str)> = vec![
        (
            "bad8.tsv",
            b"b\tc\nc\td\xff\n".to_vec(),
            "",
            "bad8.tsv:2:4: the byte 0xFF begins no UTF-8 character",
        ),
        (
            "surrogate.tsv",
            [utf16("b\tc\n", true), vec![0x00, 0xD8]].concat(),
            "",
            "surrogate.tsv:2:1: the UTF-16 unit 0xD800 is a surrogate",
        ),
        (
            "mark.tsv",
            utf16("b\tc\n", true),
            " encoding \"utf-8\"",
            "the byte order mark of utf-16le, and its declaration says utf-8",
        ),
        ("short.tsv", b"b\tc\nc\n".to_vec(), "", "short.tsv:2:1: this row has 1 cell(s)"),
        (
            "color.tsv",
            b"b\tc\nc\tred\n".to_vec(),
            "",
            "color.tsv:2:3: `red` is not a constant of the data type node",
        ),
        (
            "number.json",
            b"[[\"b\", \"c\"], [\"c\", 4]]".to_vec(),
            "",
            "number.json:1:20: this cell is the number `4`",
        ),
        ("e.csv", b"b,c\n".to_vec(), "", "names no format of a table file"),
        ("latin.tsv", b"b\tc\n".to_vec(), " encoding \"latin1\"", "`latin1` is no encoding of a table file"),
    ];
    for (name, bytes, extra, expected) in cases {
        std::fs::write(d.join("data").join(name), bytes).unwrap();
        let prog = program(&d, &format!("{name}.sl"), &format!("\"data/{name}\"{extra}"));
        let (status, out, err) = run(&["check", prog.to_str().unwrap()]);
        assert_eq!((status, out.as_str()), (Some(65), ""), "{name}: {err}");
        assert!(err.contains(expected), "{name}: {err}");
    }
    let sets = d.join("sets.sl");
    std::fs::write(&sets, "Ext: out : ch(int)\ntable t : −set(int) from \"data/e.tsv\"\nP₀ = out⟨1⟩ . 0\n")
        .unwrap();
    let (status, _, err) = run(&["check", sets.to_str().unwrap()]);
    assert_eq!(status, Some(65));
    assert!(err.contains("column 1 of `t` has a type that a file does not hold"), "{err}");
    let prog = program(&d, "missing.sl", "\"data/none.tsv\"");
    let (status, _, err) = run(&["check", prog.to_str().unwrap()]);
    assert_eq!(status, Some(65));
    assert!(err.contains("missing.sl:4:") && err.contains("cannot read the table file"), "{err}");
}

#[test]
fn a_table_read_from_a_file_is_printed_as_declared_in_both_syntaxes() {
    let d = dir("fmt");
    std::fs::write(d.join("data/e.tsv"), "b\tc\nc\td\n").unwrap();
    let prog = program(&d, "e.sl", "\"data/e.tsv\" encoding \"utf-8\"");
    let p = prog.to_str().unwrap();
    let (status, formal, _) = run(&["fmt", p]);
    assert_eq!(status, Some(0));
    assert!(
        formal.contains("table edge : −node × −node rows (a,b) from \"data/e.tsv\" encoding \"utf-8\"\n"),
        "{formal}"
    );
    let (status, kl1, _) = run(&["fmt", p, "--kl1"]);
    assert_eq!(status, Some(0));
    assert!(
        kl1.contains(":- table edge(-node, -node) = {(a, b)} from \"data/e.tsv\" encoding \"utf-8\".\n"),
        "{kl1}"
    );
    // Printed, the program reads the same file again and means the same.
    let back = d.join("back.kl1");
    std::fs::write(&back, kl1).unwrap();
    assert_eq!(run(&["run", back.to_str().unwrap()]), (Some(0), "report!{b,c,d}\n".into(), String::new()));
}

#[test]
fn decimals_are_read_exactly_in_every_format() {
    let d = dir("decimals");
    std::fs::write(d.join("data/prices.tsv"), "a\t0.1\t1\nb\t2e-1\t2.0\nc\t0.30\t3e0\n").unwrap();
    std::fs::write(d.join("data/prices.jsonl"), "[\"a\", 0.1, 1]\n[\"b\", 2e-1, 2.0]\n[\"c\", 0.30, 3e0]\n")
        .unwrap();
    std::fs::write(
        d.join("data/prices.json"),
        "[[\"a\", \"1/10\", 1], [\"b\", 0.2, 2], [\"c\", \"3/10\", 3]]",
    )
    .unwrap();
    for file in ["prices.tsv", "prices.jsonl", "prices.json"] {
        let src = format!(
            "Ext: out : ch(set(rat)), sum : ch(int)\n\
             table price : −string × −rat × −int from \"data/{file}\"\n\
             pred amount : −rat\n\
             amount(q) :- (∃n:string) (∃k:int) price(n, q, k) . 0\n\
             pred exact : −int\n\
             exact(k) :- (∃x:rat) (∃y:rat) (∃z:rat) (∃w:rat) price(\"a\", x, 1) . price(\"b\", y, 2) . price(\"c\", z, k) . rat::add(x, y, w) . w = z . 0\n\
             P₀ = (∃s:set(rat)) (∃q:rat) (s = all(q : amount(q))) . out⟨s⟩ . (∃k:int) once exact(k) . sum⟨k⟩ . 0\n"
        );
        let prog = d.join(format!("{file}.sl"));
        std::fs::write(&prog, src).unwrap();
        for machine in [&["run"][..], &["ref", "run"][..]] {
            let args: Vec<&str> = machine.iter().copied().chain([prog.to_str().unwrap()]).collect();
            assert_eq!(
                run(&args),
                (Some(0), "out!{1/10,1/5,3/10}\nsum!3\n".into(), String::new()),
                "{file} {machine:?}"
            );
        }
    }
    // A decimal that is not whole at an `int` column, and an exponent beyond the limit.
    for (cells, expected) in
        [("a\t0.1\t1.5\n", "`1.5` is not an integer"), ("a\t1e10001\t1\n", "reaches beyond ±10000")]
    {
        std::fs::write(d.join("data/bad.tsv"), cells).unwrap();
        let prog = d.join("bad.sl");
        std::fs::write(&prog, "Ext: out : ch(int)\ntable price : −string × −rat × −int from \"data/bad.tsv\"\nP₀ = out⟨1⟩ . 0\n").unwrap();
        let (status, _, err) = run(&["check", prog.to_str().unwrap()]);
        assert_eq!(status, Some(65));
        assert!(err.contains(expected), "{err}");
    }
}

/// A rule whose join has 67 million rows, more than are made without a look at the memory that is
/// left, and whose relation has 8,200. Under a limit that has no room for them the relation is
/// evaluated without the device, slowly; the limit is not reached, wherever in the evaluation the
/// memory would have ended. A GPU that shares the machine's memory keeps to the limit as well; one
/// with memory of its own makes the tables whatever the limit is.
#[test]
#[ignore = "takes some minutes with an optimized build"]
fn a_join_without_room_is_evaluated_without_the_device() {
    let d = dir("room");
    let n = 8_200;
    let rows = (1..=n).map(|i| format!("{i}\t0\n0\t{}\n", n + i));
    std::fs::write(d.join("e.tsv"), rows.collect::<String>()).unwrap();
    let program = d.join("room.kl1");
    // Whether `device` evaluated the relation itself under the limit; its result is right either way.
    let evaluates = |device: &str, limit: &str| {
        let args = ["run", program.to_str().unwrap(), "--device", device, "--max-memory", limit];
        let (status, out, told) = run(&args);
        assert_eq!((status, out), (Some(0), format!("n!{n}\n")), "{device}, {limit} MiB: {told}");
        let refused = "did not compute the extensions (a table of 67240000 rows and";
        assert!(told.is_empty() || told.contains(refused), "{device}, {limit} MiB: {told}");
        told.is_empty()
    };
    let (_, devices, _) = run(&["devices"]);
    let there =
        |name: &str| devices.lines().any(|line| line.split_whitespace().take(2).eq([name, "available"]));
    for body in ["e(X, Y), e(Y, Z), 0 < Z", "e(X, Y), e(Y, _)"] {
        let src = format!(
            ":- table e(-int, -int) from \"e.tsv\".\n:- pred p(-int).\np(X) :- {body}.\n:- ext n : ch(int).\n\
             main :- S = @gpu all(X : p(X)), once set::card(S, N), n ! N.\n"
        );
        std::fs::write(&program, src).unwrap();
        for (limit, room) in [
            ("500", false),
            ("1000", false),
            ("1500", false),
            ("2000", false),
            ("3000", true),
            ("8192", true),
        ] {
            assert_eq!(evaluates("cores", limit), room, "{body}, {limit} MiB");
        }
        for device in ["metal", "opencl"].into_iter().filter(|name| there(name)) {
            let shares = cfg!(all(target_os = "macos", target_arch = "aarch64"));
            assert_eq!(evaluates(device, "1000"), !shares, "{device}: {body}");
            assert!(evaluates(device, "8192"), "{device}: {body}");
        }
    }
}
