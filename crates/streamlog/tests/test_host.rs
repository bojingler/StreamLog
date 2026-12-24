//! The host that the lines `% host-…:` describe answers as a real one does: a program is run by
//! `streamlog run` with real files and a real client, and what it shows is what `streamlog test`
//! must then allow for the same program with the host described.

use std::fs;
use std::io::{BufRead, BufReader, Read, Write};
use std::net::{Shutdown, TcpStream};
use std::path::PathBuf;
use std::process::{Command, Stdio};

const BIN: &str = env!("CARGO_BIN_EXE_streamlog");

/// A directory of its own for the test, empty.
fn scratch(name: &str) -> PathBuf {
    let dir = PathBuf::from(env!("CARGO_TARGET_TMPDIR")).join("test-host").join(name);
    let _ = fs::remove_dir_all(&dir);
    fs::create_dir_all(&dir).unwrap();
    dir
}

/// Holds the program to these events with the host that the lines describe.
fn holds(dir: &std::path::Path, host: &str, events: &str, program: &str) {
    let file = dir.join("described.kl1");
    fs::write(&file, format!("{host}% events: {events}\n{program}")).unwrap();
    let options = ["--runs", "1", "--explore", "300"];
    let out = Command::new(BIN).arg("test").arg(&file).args(options).output().unwrap();
    assert!(out.status.success(), "{}", String::from_utf8_lossy(&out.stdout));
}

const FILES: &str = r#":- include(host).
:- ext r : ch(host::reply).
:- data ask = read(string) | write(string, string) | append(string, string) | names(string) | env(string).
:- proc all_of(+snd(host::message), +list(ask)).
all_of(_, []).
all_of(K, [A | L]) :- one(K, A), all_of(K, L).
:- proc one(+snd(host::message), +ask).
one(K, read(P)) :- host::read_file(K, P, Y), r ! Y.
one(K, write(P, T)) :- host::write_file(K, P, T, Y), r ! Y.
one(K, append(P, T)) :- host::append_file(K, P, T, Y), r ! Y.
one(K, names(P)) :- host::list_dir(K, P, Y), r ! Y.
one(K, env(N)) :- host::env(K, N, Y), r ! Y.
main :- host::start(K), host::args(K, L), all_of(K, [
    read("one.txt"), read("./in/../one.txt"), read("in/bad.txt"), read("none"), read("in"), read("none/x"),
    names("."), names("in"), names("none"), names("one.txt"),
    read("one.txt/x"), names("one.txt/x"), write("one.txt/x", "x"), append("in", "x"),
    write("new.txt", "a"), append("new.txt", "b\n"), read("new.txt"), append("fresh.txt", "c"), read("fresh.txt"),
    write("one.txt", ""), read("one.txt"), write("in", "x"), names("in/"), names("."), env("NOT_GIVEN"),
    env("STREAMLOG_TEST_VARIABLE")]),
    host::random(K, 1000, X), host::random(K, 7, Z), r ! host::number(X), r ! host::number(Z),
    r ! host::strings(L).
"#;

#[test]
fn files_arguments_and_random_numbers_are_as_on_a_machine() {
    let dir = scratch("files");
    fs::create_dir(dir.join("in")).unwrap();
    fs::write(dir.join("one.txt"), "one\ntwo \"quoted\" \\ ü\n").unwrap();
    fs::write(dir.join("in/bad.txt"), [0xff, 0xfe, 0x41]).unwrap();
    fs::write(dir.join("real.kl1"), FILES).unwrap();
    let out = Command::new(BIN)
        .current_dir(&dir)
        .env("STREAMLOG_TEST_VARIABLE", "a value")
        .env_remove("NOT_GIVEN")
        .args(["run", "real.kl1", "--allow-read", ".", "--allow-write", ".", "--allow-env", "--seed", "7"])
        .args(["--", "x y", "\"z\""])
        .output()
        .unwrap();
    let shown = String::from_utf8(out.stdout).unwrap();
    assert!(out.status.success(), "{}", String::from_utf8_lossy(&out.stderr));
    // The program is a file of the directory too, and the description has it, with another text.
    let host = r#"% host-args: "x y" "\"z\""
% host-env: "STREAMLOG_TEST_VARIABLE" "a value"
% host-seed: 7
% host-file: "one.txt" "one\ntwo \"quoted\" \\ ü\n"
% host-file: "in/bad.txt" failed "not UTF-8"
% host-file: "real.kl1" ""
% host-file-after: "new.txt" "ab\n"
% host-file-after: "one.txt" ""
"#;
    assert_eq!(fs::read_to_string(dir.join("new.txt")).unwrap(), "ab\n");
    assert_eq!(shown.lines().count(), 29, "{shown}");
    holds(&dir, host, &format!("{} ✓", shown.lines().collect::<Vec<_>>().join(" ")), FILES);
}

const LINKS: &str = r#":- include(host).
:- ext at : ch(string), r : ch(host::reply), no : ch(string).
:- proc begin(+host::link).
begin(host::no_link(Y)) :- r ! Y.
begin(host::link(L, A)) :-
    at ! A, host::receive(L, 0, Y), r ! Y, host::accept(L, 60000, X), with(X),
    host::accept(L, 1, X1), without(X1).
:- proc without(+host::link).
without(host::no_link(Y)) :- r ! Y.
without(host::link(_, _)) :- no ! "a second client".
:- proc with(+host::link).
with(host::no_link(Y)) :- r ! Y.
with(host::link(C, _)) :-
    host::accept(C, 0, X), without(X),
    host::receive_line(C, 60000, Y1), r ! Y1, host::receive_line(C, 60000, Y2), r ! Y2,
    host::send(C, "to you: ", 60000, S1), r ! S1, host::send_line(C, "ü", 60000, S2), r ! S2,
    host::receive_line(C, 60000, Y3), r ! Y3, host::receive_line(C, 60000, Y4), r ! Y4,
    host::receive(C, 60000, Y5), r ! Y5,
    host::finish(C, F1), r ! F1, host::finish(C, F2), r ! F2, host::send(C, "more", 60000, S3), r ! S3,
    host::finish(C, F3), r ! F3.
main :- host::start(K), host::listen(K, "127.0.0.1:0", X), begin(X).
"#;

#[test]
fn connections_are_as_on_a_machine() {
    let dir = scratch("links");
    let file = dir.join("real.kl1");
    fs::write(&file, LINKS).unwrap();
    let mut server = Command::new(BIN)
        .arg("run")
        .arg(&file)
        .args(["--allow-listen", "127.0.0.1:0"])
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .spawn()
        .unwrap();
    let mut shown = BufReader::new(server.stdout.take().unwrap()).lines().map(Result::unwrap);
    let first = shown.next().expect("the address");
    let address = first.strip_prefix("at!\"").and_then(|a| a.strip_suffix('"')).expect("an address");
    let mut client = TcpStream::connect(address).unwrap();
    client.write_all("first\r\n\nlast".as_bytes()).unwrap();
    client.shutdown(Shutdown::Write).unwrap();
    let mut received = String::new();
    client.read_to_string(&mut received).unwrap();
    assert_eq!(received, "to you: ü\n");
    let rest: Vec<String> = shown.collect();
    assert!(server.wait().unwrap().success(), "{rest:?}");
    assert_eq!(rest.len(), 14, "{rest:?}");
    let host = r#"% host-client: "127.0.0.1:0" "first\r\n\nlast" "to you: ü\n"
"#;
    holds(&dir, host, &format!("at!\"127.0.0.1:49152\" {} ✓", rest.join(" ")), LINKS);
}
