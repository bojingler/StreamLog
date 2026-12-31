//! Values that cross the boundary of a program (docs/language/syntax.md, *Lexical rules*, *Host
//! interface*, *Formats*): every string is written so that it is read back, no reply of the host
//! is lost, long lists come in, and a line of input that is none ends nothing. Each case here lost
//! something before 0.4.15.

use std::io::Write;
use std::path::{Path, PathBuf};
use std::process::{Command, Stdio};

const MACHINES: [&[&str]; 2] = [&["run"], &["ref", "run"]];

/// Strings with every character that is written as an escape, and with some that look as if they
/// needed one and stand for themselves.
const STRINGS: [&str; 6] = [
    "eins\r\nzwei\r\n",
    "\0\u{1}\u{1b}\u{7f}\u{85}\u{9f}",
    "a\u{301} \u{a0}\u{200b}\u{e000}\u{10ffff}",
    "\u{2028}\u{2029}\u{feff}",
    "\\r \\u{41} \\ \" ' % ?",
    "",
];

fn dir(name: &str) -> PathBuf {
    let dir = PathBuf::from(env!("CARGO_TARGET_TMPDIR")).join(format!("boundary-{name}"));
    let _ = std::fs::remove_dir_all(&dir);
    std::fs::create_dir_all(&dir).unwrap();
    // A grant covers a file by its real name. The target directory may lie below a link, as `/tmp` is one on macOS. (Under Windows the real name
    // is a form that no program is given.)
    if cfg!(windows) { dir } else { dir.canonicalize().unwrap() }
}

fn file(dir: &Path, name: &str, text: &str) -> String {
    let path = dir.join(name);
    std::fs::write(&path, text).unwrap();
    path.to_str().expect("a UTF-8 path").to_string()
}

/// The status, the output and the messages of the tool.
fn streamlog(args: &[&str], input: &[u8]) -> (i32, String, String) {
    let mut child = Command::new(env!("CARGO_BIN_EXE_streamlog"))
        .args(args)
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .expect("the streamlog binary");
    // A program that takes no input may have ended before it is written.
    let _ = child.stdin.take().expect("a pipe").write_all(input);
    let out = child.wait_with_output().unwrap();
    (
        out.status.code().expect("an exit status"),
        String::from_utf8(out.stdout).unwrap(),
        String::from_utf8(out.stderr).unwrap(),
    )
}

fn run(machine: &[&str], file: &str, options: &[&str], input: &[u8]) -> (i32, String, String) {
    let args: Vec<&str> = machine.iter().copied().chain([file]).chain(options.iter().copied()).collect();
    streamlog(&args, input)
}

#[test]
fn a_string_a_run_writes_is_an_input_of_the_next() {
    let d = dir("strings");
    let echo = file(&d, "echo.kl1", ":- ext s : ch(string), out : ch(string).\nmain :- s ? X, out ! X.\n");
    for s in STRINGS {
        let first = format!("s?{}\n", streamlog_core::quoted(s));
        for machine in MACHINES {
            let (status, out, err) = run(machine, &echo, &[], first.as_bytes());
            assert_eq!((status, err.as_str()), (0, ""), "{s:?}");
            assert_eq!(out, format!("out!{}\n", streamlog_core::quoted(s)));
            // The same string as JSON, there and back.
            let mut json = String::from("{\"channel\": \"s\", \"value\": ");
            streamlog_syntax::data::json_quote(s, &mut json);
            json.push_str("}\n");
            let (status, out, err) = run(machine, &echo, &["--io", "json"], json.as_bytes());
            assert_eq!((status, err.as_str()), (0, ""), "{s:?}");
            assert_eq!(out, json.replace("\"s\"", "\"out\""));
        }
    }
}

#[test]
fn a_printed_program_with_any_string_is_the_same_program() {
    let d = dir("printed");
    for s in STRINGS {
        let q = streamlog_core::quoted(s);
        let src = format!(":- ext out : ch(string).\nmain :- out ! {q}.\n");
        let p = file(&d, "p.kl1", &src);
        for (style, name) in [("--kl1", "again.kl1"), ("--formal", "again.sl"), ("--ascii", "again.sl")] {
            let (status, text, err) = streamlog(&["fmt", &p, style], b"");
            assert_eq!(status, 0, "{err}");
            let again = file(&d, name, &text);
            let (status, out, err) = run(&["run"], &again, &[], b"");
            assert_eq!((status, out.as_str()), (0, format!("out!{q}\n").as_str()), "{style}: {err}");
        }
    }
}

#[test]
fn a_run_with_any_string_is_recorded_and_replayed() {
    let d = dir("recorded");
    let echo = file(&d, "echo.kl1", ":- ext s : ch(string), out : ch(string).\nmain :- s ? X, out ! X.\n");
    let record = d.join("record").to_str().unwrap().to_string();
    for s in STRINGS {
        let input = format!("s?{}\n", streamlog_core::quoted(s));
        let (status, _, err) = run(&["run"], &echo, &["--record", &record], input.as_bytes());
        assert_eq!(status, 0, "{err}");
        let (status, _, err) = streamlog(&["replay", &echo, &record], b"");
        assert_eq!(status, 0, "{s:?}: {err}");
    }
}

/// Before 0.4.15 a reply whose string was written with an escape that the reader refused was
/// lost, and the program waited for it for ever.
#[test]
fn the_host_replies_with_any_text() {
    let d = dir("replies");
    std::fs::create_dir(d.join("files")).unwrap();
    std::fs::write(d.join("files/crlf.txt"), "eins\r\nzwei\0\u{2028}\u{301}\r\n").unwrap();
    let files = d.join("files").to_str().unwrap().replace('\\', "/");
    let src = format!(
        ":- include(host).\n:- ext out : ch(host::reply), words : ch(list(string)).\n\
         main :- host::start(K), host::read_file(K, \"{files}/crlf.txt\", R), out ! R,\n\
         \x20   host::write_file(K, \"{files}/a\u{301}.txt\", \"x\\r\\n\\u{{0}}\", W), out ! W,\n\
         \x20   host::list_dir(K, \"{files}\", L), out ! L,\n\
         \x20   host::args(K, A), words ! A.\n"
    );
    let p = file(&d, "p.kl1", &src);
    let folder = d.join("files").to_str().unwrap().to_string();
    for machine in MACHINES {
        let options = ["--allow-read", &folder, "--allow-write", &folder, "--", "a\r\n", "b\u{301}"];
        let (status, out, err) = run(machine, &p, &options, b"");
        assert_eq!((status, err.as_str()), (0, ""), "{machine:?}: {out}");
        assert_eq!(
            out,
            "out!host::text(\"eins\\r\\nzwei\\u{0}\\u{2028}\u{301}\\r\\n\")\nout!host::done\n\
             out!host::strings(cons(\"a\u{301}.txt\",cons(\"crlf.txt\",nil)))\n\
             words!cons(\"a\\r\\n\",cons(\"b\u{301}\",nil))\n"
        );
        assert_eq!(std::fs::read(d.join("files/a\u{301}.txt")).unwrap(), b"x\r\n\0");
    }
}

/// A grant that names a file covers that file and nothing beside, above or below it; one to write
/// may create it (since 1.0.0-beta.2).
#[test]
fn a_grant_of_a_single_file() {
    let d = dir("single");
    std::fs::create_dir_all(d.join("sub")).unwrap();
    file(&d, "notes.txt", "yes");
    file(&d, "notes.txt.bak", "no");
    file(&d, "other.txt", "no");
    let at = |name: &str| d.join(name).to_str().unwrap().to_string();
    let read = |names: &[&str]| {
        let asks = names.iter().enumerate().map(|(i, name)| {
            format!(", host::read_file(K, {:?}, X{i}), out ! X{i}", at(name).replace('\\', "/"))
        });
        let src = ":- include(host).\n:- ext out : ch(host::reply).\nmain :- host::start(K)".to_string();
        src + &asks.collect::<String>() + ".\n"
    };
    let refused = "out!host::failed(\"not allowed\")\n";
    let p = file(
        &d,
        "read.kl1",
        &read(&["notes.txt", "sub/../notes.txt", "notes.txt.bak", "other.txt", "notes.txt/x", "."]),
    );
    for machine in MACHINES {
        let (status, out, err) = run(machine, &p, &["--allow-read", &at("notes.txt")], b"");
        assert_eq!((status, err.as_str()), (0, ""), "{machine:?}: {out}");
        assert_eq!(out, "out!host::text(\"yes\")\n".repeat(2) + &refused.repeat(4), "{machine:?}");
    }

    // To write: a file that is not there yet, and none beside it. Reading it is another grant.
    let src = format!(
        ":- include(host).\n:- ext out : ch(host::reply).\nmain :- host::start(K),\n\
         host::write_file(K, {0:?}, \"a\", A), out ! A, host::append_file(K, {0:?}, \"b\", B), out ! B,\n\
         host::write_file(K, {1:?}, \"a\", C), out ! C, host::read_file(K, {0:?}, D), out ! D.\n",
        at("new.txt").replace('\\', "/"),
        at("sub/new.txt").replace('\\', "/"),
    );
    let p = file(&d, "write.kl1", &src);
    for machine in MACHINES {
        let _ = std::fs::remove_file(d.join("new.txt"));
        let (status, out, err) = run(machine, &p, &["--allow-write", &at("new.txt")], b"");
        assert_eq!((status, err.as_str()), (0, ""), "{machine:?}: {out}");
        assert_eq!(out, "out!host::done\n".repeat(2) + &refused.repeat(2), "{machine:?}");
        assert_eq!(std::fs::read(d.join("new.txt")).unwrap(), b"ab");
        assert!(!d.join("sub/new.txt").exists());
    }

    // What is not there is granted to write only, and only if its directory is there.
    let missing = [
        ("--allow-read", "none.txt"),
        ("--allow-write", "none/new.txt"),
        ("--allow-write", "none/"),
        ("--allow-write", ""),
    ];
    for (option, name) in missing {
        let path = if name.is_empty() { String::new() } else { at(name) };
        let (status, _, err) = run(&["run"], &p, &[option, &path], b"");
        assert_eq!(status, 64, "{option} {path}: {err}");
    }

    #[cfg(unix)]
    {
        use std::os::unix::fs::symlink;
        // The grant of a link is one of the file it leads to; if the file granted is replaced by a
        // link to another, that one is not granted.
        symlink(d.join("notes.txt"), d.join("link.txt")).unwrap();
        symlink(d.join("nowhere.txt"), d.join("dangling.txt")).unwrap();
        let p = file(&d, "link.kl1", &read(&["link.txt", "notes.txt", "other.txt"]));
        let (_, out, _) = run(&["run"], &p, &["--allow-read", &at("link.txt")], b"");
        assert_eq!(out, "out!host::text(\"yes\")\n".repeat(2) + refused);
        assert_eq!(run(&["run"], &p, &["--allow-write", &at("dangling.txt")], b"").0, 64);
        // `sub/loop.txt` leads out of what is granted.
        symlink(d.join("other.txt"), d.join("sub/out.txt")).unwrap();
        let p = file(&d, "out.kl1", &read(&["sub/out.txt"]));
        let (_, out, _) = run(&["run"], &p, &["--allow-read", &at("sub")], b"");
        assert_eq!(out, refused);
    }
}

/// A list of more elements than a program may have levels.
#[test]
fn long_lists_come_in() {
    const N: usize = 10_500;
    let d = dir("lists");
    let length = ":- pred len(+list(string), +int, -int).\nlen([], N, N).\n\
                  len([_ | Xs], N, M) :- len(Xs, N + 1, M).\n";
    let taken = format!(
        ":- ext l : ch(list(string)), out : ch(int).\n{length}main :- l ? Xs, once len(Xs, 0, N), out ! N.\n"
    );
    let given = format!(
        ":- include(host).\n:- ext out : ch(int).\n{length}\
         main :- host::start(K), host::args(K, Xs), once len(Xs, 0, N), out ! N.\n"
    );
    let (taken, given) = (file(&d, "taken.kl1", &taken), file(&d, "given.kl1", &given));
    let items = vec!["\"a\""; N].join(", ");
    let json = format!("{{\"channel\": \"l\", \"value\": [{items}]}}\n");
    let text = format!("l?[{items}]\n");
    let arguments: Vec<&str> = ["--"].into_iter().chain(std::iter::repeat_n("a", N)).collect();
    // The reference machine looks at the whole state after every step, at every element each time:
    // a minute for this list, and not what is tested here.
    for (machine, quick) in [(&["run"][..], &[][..]), (&["ref", "run"][..], &["--no-validate"][..])] {
        let lines = [(&["--io", "json"][..], &json, format!("{{\"channel\": \"out\", \"value\": {N}}}\n"))];
        for (options, input, expected) in lines.iter().chain(&[(&[][..], &text, format!("out!{N}\n"))]) {
            let options = [quick, options].concat();
            let (status, out, err) = run(machine, &taken, &options, input.as_bytes());
            assert_eq!((status, &out), (0, expected), "{machine:?}: {}", &err[..err.len().min(400)]);
        }
        let options = [quick, &arguments].concat();
        let (status, out, err) = run(machine, &given, &options, b"");
        assert_eq!((status, out), (0, format!("out!{N}\n")), "{machine:?}: {err}");
    }
}

#[test]
fn a_line_that_is_no_input_is_reported_and_the_next_one_is_read() {
    let d = dir("lines");
    let echo = file(
        &d,
        "echo.kl1",
        ":- ext s : ch(string), out : ch(string).\nmain :- s ? X, out ! X, s ? Y, out ! Y, s ? Z, out ! Z.\n",
    );
    // A byte order mark, a `?` inside a value, a line that is not UTF-8, CR LF.
    let input = b"\xEF\xBB\xBFs?\"one\"\ns \"what?\"\r\ns?\"\xFF\"\ns ? \"three\"";
    for machine in MACHINES {
        for eager in [&[][..], &["--inputs", "eager"][..]] {
            let (status, out, err) = run(machine, &echo, eager, input);
            assert_eq!((status, out.as_str()), (0, "out!\"one\"\nout!\"what?\"\nout!\"three\"\n"), "{err}");
            assert_eq!(err, "streamlog: input ignored: `s?\"\u{FFFD}\"` is not UTF-8\n");
        }
    }
    let (status, out, err) = streamlog(&["ref", "explore", &echo], input);
    assert_eq!(status, 0, "{err}");
    assert!(out.contains("out!\"one\"") && out.contains("out!\"three\""), "{out}");
    assert!(err.contains("is not UTF-8"), "{err}");
}

#[test]
fn the_arguments_after_two_dashes_are_the_programs() {
    let d = dir("dashes");
    let p = file(
        &d,
        "p.kl1",
        ":- include(host).\n:- ext out : ch(list(string)).\nmain :- host::start(K), host::args(K, A), out ! A.\n",
    );
    for (given, expected) in [
        (&["-h"][..], "cons(\"-h\",nil)"),
        (&["--help", "--"][..], "cons(\"--help\",cons(\"--\",nil))"),
        (&["--max-memory", "none"][..], "cons(\"--max-memory\",cons(\"none\",nil))"),
        (&[][..], "nil"),
    ] {
        for machine in MACHINES {
            let options: Vec<&str> = ["--"].into_iter().chain(given.iter().copied()).collect();
            let (status, out, err) = run(machine, &p, &options, b"");
            assert_eq!((status, out), (0, format!("out!{expected}\n")), "{err}");
        }
    }
    // The tool's own option needs its value before them.
    let (status, _, err) = run(&["run"], &p, &["--max-memory", "--", "100"], b"");
    assert_eq!(status, 64, "{err}");
}

/// A tab-separated file reads back as the set that was written, whatever its first cell starts
/// with; the one row it cannot hold is refused and not lost.
#[test]
fn a_row_that_starts_with_a_number_sign_is_no_comment() {
    let d = dir("rows");
    let target = d.join("r.tsv").to_str().unwrap().replace('\\', "/");
    let written = |set: &str| {
        file(&d, "w.kl1", &format!(":- ext r : ch(set(string)).\nmain :- r ! {set}.\n"));
        d.join("w.kl1").to_str().unwrap().to_string()
    };
    let write = format!("r={target}");
    let p = written("{\"#a\", \"\\\\#b\", \"c#\"}");
    let (status, _, err) = run(&["run"], &p, &["--write", &write], b"");
    assert_eq!((status, err.as_str()), (0, ""));
    assert_eq!(std::fs::read_to_string(&target).unwrap(), "\\#a\n\\\\#b\nc#\n");
    let back = file(
        &d,
        "back.kl1",
        ":- ext out : ch(set(string)).\n:- table t(-string) from \"r.tsv\".\n\
         :- pred t2(-string).\nt2(X) :- t(X).\nmain :- S = all(X : t2(X)), out ! S.\n",
    );
    let (status, out, err) = run(&["run"], &back, &[], b"");
    assert_eq!((status, out.as_str()), (0, "out!{\"#a\",\"\\\\#b\",\"c#\"}\n"), "{err}");

    let p = written("{\"\", \"a\"}");
    let (status, _, err) = run(&["run"], &p, &["--write", &write], b"");
    assert_eq!(status, 73, "{err}");
    assert!(err.contains("the empty string cannot be written tab-separated"), "{err}");
    // The file is as it was.
    assert_eq!(std::fs::read_to_string(&target).unwrap(), "\\#a\n\\\\#b\nc#\n");
}

/// A constructor on the left of an equation or a comparison is a term in KL1 too, and not a call.
#[test]
fn a_constructor_may_stand_on_the_left() {
    let d = dir("left");
    let p = file(
        &d,
        "p.kl1",
        ":- ext out : ch(int).\n:- pred first(+list(int), -int).\nfirst(L, X) :- cons(X, _) = L.\n\
         :- pred small(+int).\nsmall(N) :- some(N) < some(3).\n\
         main :- cons(X, _) = [1, 2], out ! X, once first([4, 5], Y), out ! Y, once small(2),\n\
         \x20   if cons(1, nil) == [1] then out ! 6 else out ! 7.\n",
    );
    for machine in MACHINES {
        let (status, out, err) = run(machine, &p, &[], b"");
        assert_eq!((status, out.as_str()), (0, "out!1\nout!4\nout!6\n"), "{err}");
    }
}
