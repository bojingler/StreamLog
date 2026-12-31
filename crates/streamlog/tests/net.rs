//! TCP through the module `host` (`docs/reference/host-protocol.md`, *TCP*), on real sockets of this machine's
//! loopback interface: programs that listen, with clients of the test, and one that is both
//! sides. The parts that need no socket (lines, characters, addresses) have their tests in
//! `src/net.rs`.

mod sockets;

use sockets::{Server, WAYS, command, program};
use std::io::{Read, Write};
use std::net::{Shutdown, TcpStream};
use std::path::PathBuf;
use std::time::{Duration, Instant};

/// Serves so many connections, each by a worker in a group of its own, and says how each
/// ended.
const ECHO: &str = ":- include(host).
:- ext at : ch(string), said : ch(host::reply).
:- proc worker(+snd(host::order)).
worker(C) :- host::receive_line(C, 1500, Y), answer(Y, C).
:- proc answer(+host::reply, +snd(host::order)).
answer(Y, C) :- if host::text(T) = Y then heard(T, C) else said ! Y.
% \"crash\" fails while another task of the worker waits for the next line.
:- proc heard(+string, +snd(host::order)).
heard(T, C) :-
    if T = \"crash\" then spawn worker(C), 1 = 2
    else host::send_line(C, T, 0, _), worker(C).
:- proc serve(+snd(host::order), +int).
serve(L, N) :- if N = 0 then true else host::accept(L, 0, X), take(X, L, N).
:- proc take(+host::link, +snd(host::order), +int).
take(host::link(C, _), L, N) :- new W : fut(std::outcome), group W! worker(C), serve(L, N - 1).
take(host::no_link(Y), _, _) :- said ! Y.
:- proc begin(+host::link, +int).
begin(host::link(L, A), N) :- at ! A, serve(L, N).
begin(host::no_link(Y), _) :- said ! Y.
:- pred count(+list(string), -int).
count([A], N) :- string::to_int(A, N).
main :- host::start(K), host::args(K, As), once count(As, N),
    host::listen(K, \"127.0.0.1:0\", X), begin(X, N).
";

/// An echo server: whole lines in whatever pieces they come; a worker that crashes, with a
/// receive outstanding, closes its own connection and no other; and the replies of a receive
/// at the end, at text that is not UTF-8, and at its time limit. When the program has let go
/// of its listener, nobody can connect any more.
#[test]
fn an_echo_server_outlives_its_workers() {
    let file = program("net-echo.kl1", ECHO);
    for way in WAYS {
        let server = Server::start(way, &file, &["--", "4"]);
        let (mut a, mut b) = (server.client(), server.client());
        assert_eq!(a.ask("h\u{e4}llo \u{20ac}\n"), "h\u{e4}llo \u{20ac}\n", "{way:?}");
        assert_eq!(b.ask("one\r\n"), "one\n", "{way:?}");
        // One line in pieces that split a character, and two lines in one piece.
        for piece in [&b"\xe2"[..], b"\x82", b"\xac!\nnext\nla"] {
            b.0.get_mut().write_all(piece).unwrap();
            std::thread::sleep(Duration::from_millis(20));
        }
        assert_eq!((b.hear(), b.hear()), ("\u{20ac}!\n".into(), "next\n".into()), "{way:?}");
        assert_eq!(a.ask("crash\n"), "", "{way:?}: the end of the crashed worker's connection");
        assert_eq!(b.ask("st\n"), "last\n", "{way:?}");
        // The other side finishes with a line that has no end; then its worker sees the end.
        b.say("rest");
        b.0.get_ref().shutdown(Shutdown::Write).unwrap();
        assert_eq!((b.hear(), b.hear()), ("rest\n".into(), String::new()), "{way:?}");
        let mut c = server.client();
        c.0.get_mut().write_all(b"\xff\xfe\n").unwrap();
        assert_eq!(c.hear(), "", "{way:?}");
        let mut d = server.client();
        let began = Instant::now();
        assert_eq!(d.hear(), "", "{way:?}");
        assert!(began.elapsed() >= Duration::from_millis(1400), "{way:?}: {:?}", began.elapsed());
        drop((a, b, c, d));
        let port = server.port;
        let (status, said, told) = server.end();
        assert_eq!(status, Some(0), "{way:?}: {told}");
        assert_eq!(
            said, "said!host::ended\nsaid!host::failed(\"not UTF-8\")\nsaid!host::late\n",
            "{way:?}: {told}"
        );
        assert!(told.contains("caught(fail)"), "{way:?}: {told}");
        assert!(TcpStream::connect(("127.0.0.1", port)).is_err(), "{way:?}: still listening");
    }
}

/// The run of a server, recorded and replayed: what came over the network is in the record,
/// and the replay needs no network.
#[test]
fn a_recorded_server_replays_without_a_network() {
    let file = program("net-recorded.kl1", ECHO);
    let record = PathBuf::from(env!("CARGO_TARGET_TMPDIR")).join("net-recorded.txt");
    let record = record.to_str().unwrap();
    for workers in ["1", "4"] {
        let server = Server::start(&["run"], &file, &["--record", record, "--workers", workers, "--", "2"]);
        let (mut a, mut b) = (server.client(), server.client());
        assert_eq!((a.ask("one\n"), b.ask("two\n")), ("one\n".into(), "two\n".into()));
        assert_eq!(a.ask("crash\n"), "");
        b.0.get_ref().shutdown(Shutdown::Write).unwrap();
        assert_eq!(b.hear(), "");
        let (status, _, told) = server.end();
        assert_eq!(status, Some(0), "{told}");
        let out = command(&["replay"], &file, &[record]).output().unwrap();
        let said = String::from_utf8_lossy(&out.stdout).into_owned();
        assert_eq!(out.status.code(), Some(0), "{said}{}", String::from_utf8_lossy(&out.stderr));
        assert!(said.starts_with("the run is an execution of the reference machine"), "{said}");
    }
}

/// One program that is both sides: it listens, connects to itself, and talks. Then what is
/// refused: an address that is not granted, in either direction, one that is none, and a port
/// where nobody listens any more. The listener closes on its own once no task holds it, and nothing
/// orders that before the next request, so the program asks again until it has. The grants are of the command line alone, and a grant that
/// is no address is a usage error.
#[test]
fn a_program_connects_where_the_run_allows() {
    let file = program(
        "net-both.kl1",
        ":- include(host).
:- ext out : ch(string), said : ch(host::reply).
:- proc client(+snd(host::message), +string).
client(K, A) :- host::connect(K, A, 5000, X), talk(X).
:- proc talk(+host::link).
talk(host::no_link(Y)) :- said ! Y.
talk(host::link(C, _)) :-
    host::send_line(C, \"2 + 3\", 0, Y1), said ! Y1, host::finish(C, Y2), said ! Y2,
    host::receive_line(C, 5000, Y3), said ! Y3, host::receive(C, 5000, Y4), said ! Y4.
:- proc server(+host::link).
server(host::no_link(Y)) :- said ! Y.
server(host::link(C, _)) :-
    host::receive_line(C, 5000, _), host::receive_line(C, 5000, Y), said ! Y, host::send(C, \"5\", 0, _).
:- proc refused(+host::link).
refused(host::no_link(Y)) :- said ! Y.
refused(host::link(_, _)) :- out ! \"open\".
:- proc closed(+snd(host::message), +string, +host::link, +int).
closed(_, _, host::no_link(Y), _) :- said ! Y.
closed(K, A, host::link(_, _), N) :-
    if N > 0 then new D : fut(int), host::after(K, 20, D!), wait(D, _), host::connect(K, A, 0, Z), closed(K, A, Z, N - 1)
    else out ! \"open\".
:- proc both(+snd(host::message), +host::link).
both(_, host::no_link(Y)) :- said ! Y.
both(K, host::link(L, A)) :-
    spawn client(K, A), host::accept(L, 1500, X), server(X), host::connect(K, A, 0, Z), closed(K, A, Z, 250), once local(A, B),
    out ! B.
:- pred local(+string, -string).
local(A, B) :- string::slice(A, 0, 9, B).
main :- host::start(K), new W : fut(std::outcome), group W! first(K), wait(W, _),
    host::listen(K, \"127.0.0.1:1\", X1), refused(X1), host::connect(K, \"localhost:80\", 0, X2), refused(X2),
    host::connect(K, \"nowhere\", 0, X3), refused(X3).
:- proc first(+snd(host::message)).
first(K) :- host::listen(K, \"127.0.0.1:0\", X), both(K, X).
",
    );
    for way in WAYS {
        let ran = |options: &[&str]| {
            let out = command(way, &file, options).output().unwrap();
            let text = |b: Vec<u8>| String::from_utf8(b).unwrap();
            (out.status.code(), text(out.stdout), text(out.stderr))
        };
        let refused = "said!host::failed(\"not allowed\")\nsaid!host::failed(\"not allowed\")\n\
                       said!host::failed(\"`nowhere` is not an address `host:port`\")\n";
        let (status, out, told) = ran(&["--allow-listen", "127.0.0.1:0", "--allow-connect", "127.0.0.1:*"]);
        assert_eq!(status, Some(0), "{way:?}: {out}{told}");
        let mut lines: Vec<&str> = out.lines().collect();
        lines.sort_unstable();
        let mut expected: Vec<&str> =
            "said!host::done\nsaid!host::done\nsaid!host::ended\nout!\"127.0.0.1\"\n\
             said!host::text(\"5\")\nsaid!host::ended\nsaid!host::failed(\"refused\")"
                .lines()
                .chain(refused.lines())
                .collect();
        expected.sort_unstable();
        assert_eq!(lines, expected, "{way:?}: {told}");
        // Nothing granted.
        let (status, out, told) = ran(&[]);
        assert_eq!(
            (status, out),
            (Some(0), format!("said!host::failed(\"not allowed\")\n{refused}")),
            "{told}"
        );
        // Listening does not grant connecting.
        let (_, out, told) = ran(&["--allow-listen", "127.0.0.1:0", "--max-connections", "3"]);
        assert!(
            out.starts_with("said!host::failed(\"not allowed\")\nsaid!host::late\n"),
            "{way:?}: {out}{told}"
        );
        for wrong in [&["--allow-listen", "7000"][..], &["--allow-connect"], &["--max-connections", "0"]] {
            assert_eq!(ran(wrong).0, Some(64), "{way:?}: {wrong:?}");
        }
    }
}

/// A server that answers `serve(n)` connections in turn, each by the task `turn`.
fn in_turn(file: &str, turn: &str) -> String {
    let src = format!(
        ":- include(host).
:- ext at : ch(string), said : ch(host::reply), size : ch(int).
:- proc serve(+snd(host::order), +int).
serve(L, N) :- if N = 0 then true else host::accept(L, 0, X), take(X, L, N).
:- proc take(+host::link, +snd(host::order), +int).
take(host::link(C, _), L, N) :- turn(C), serve(L, N - 1).
take(host::no_link(Y), _, _) :- said ! Y.
:- proc begin(+host::link, +int).
begin(host::link(L, A), N) :- at ! A, serve(L, N).
begin(host::no_link(Y), _) :- said ! Y.
:- pred count(+list(string), -int).
count([A], N) :- string::to_int(A, N).
:- pred doubled(+string, +int, -string).
doubled(S, N, T) :- N =< 0, T = S.
doubled(S, N, T) :- N > 0, string::concat(S, S, S2), doubled(S2, N - 1, T).
main :- host::start(K), host::args(K, As), once count(As, N),
    host::listen(K, \"127.0.0.1:0\", X), begin(X, N).
:- proc turn(+snd(host::order)).
{turn}"
    );
    program(file, &src)
}

/// Much text in both directions. A program that does not receive holds its sender back: of
/// 32 MiB the test cannot send all before the program begins to receive. Everything arrives,
/// and what the program sends arrives as well, though the test begins to read late and takes
/// its time: the program has let go of the connection by then and has ended.
#[test]
fn much_text_is_held_back_and_arrives_whole() {
    let file = in_turn(
        "net-much.kl1",
        "turn(C) :- host::receive_line(C, 0, Y), said ! Y, host::receive_line(C, 0, _), whole(C, 0),
    once doubled(\"0123456789abcde\\n\", 21, T), host::send(C, T, 100, Y1), said ! Y1.
:- proc whole(+snd(host::order), +int).
whole(C, N) :- host::receive(C, 0, Y), more(Y, C, N).
:- proc more(+host::reply, +snd(host::order), +int).
more(Y, C, N) :- if host::text(T) = Y, string::length(T, M) then whole(C, N + M) else size ! N, said ! Y.
",
    );
    const MUCH: usize = 32 << 20;
    let mut server = Server::start(&["run"], &file, &["--", "1"]);
    let mut client = server.client();
    client.say("begin\n");
    assert_eq!(server.line(), "said!host::text(\"begin\")");
    let mut to = client.0.get_ref().try_clone().unwrap();
    let sent = std::sync::Arc::new(std::sync::atomic::AtomicUsize::new(0));
    let count = sent.clone();
    let sender = std::thread::spawn(move || {
        let piece = "x".repeat(1 << 16);
        to.write_all(b"\n").unwrap();
        for _ in 0..MUCH / piece.len() {
            to.write_all(piece.as_bytes()).unwrap();
            count.fetch_add(piece.len(), std::sync::atomic::Ordering::SeqCst);
        }
        to.shutdown(Shutdown::Write).unwrap();
    });
    assert_eq!(server.line(), format!("size!{MUCH}"));
    assert_eq!(server.line(), "said!host::ended");
    sender.join().unwrap();
    assert_eq!(sent.load(std::sync::atomic::Ordering::SeqCst), MUCH);
    // Nobody reads: the system does not take 32 MiB in time, but they are on their way,
    // also when the program lets go of the connection.
    assert_eq!(server.line(), "said!host::late");
    let began = Instant::now();
    let mut all = String::new();
    while Read::by_ref(&mut client.0).take(MUCH as u64 / 16).read_to_string(&mut all).unwrap() > 0 {
        std::thread::sleep(Duration::from_millis(200));
    }
    assert_eq!(all.len(), MUCH);
    assert!(began.elapsed() > Duration::from_secs(3));
    assert!(all.lines().all(|l| l == "0123456789abcde"));
    let (status, _, told) = server.end();
    assert_eq!(status, Some(0), "{told}");
}

/// The last lines of a run are shown when it ends, not when its connections are empty: here the other side
/// reads what it was sent only after it has seen them, and would wait until the text is given up.
#[test]
fn the_last_lines_are_shown_before_the_connections_are_empty() {
    let file = in_turn(
        "net-last-lines.kl1",
        "turn(C) :- host::receive_line(C, 0, _), once doubled(\"0123456789abcde\\n\", 20, T),
    host::send(C, T, 50, _), down(1).
:- proc down(+int).
down(N) :- size ! N, if N = 0 then true else down(N - 1).
",
    );
    const MUCH: usize = 16 << 20;
    for way in WAYS {
        let mut server = Server::start(way, &file, &["--", "1"]);
        let mut client = server.client();
        client.say("begin\n");
        assert_eq!((server.line(), server.line()), ("size!1".into(), "size!0".into()), "{way:?}");
        let mut all = String::new();
        client.0.read_to_string(&mut all).unwrap();
        assert_eq!(all.len(), MUCH, "{way:?}");
        let (status, _, told) = server.end();
        assert_eq!(status, Some(0), "{way:?}: {told}");
    }
}

/// A run that is told to end does not wait for a side that takes nothing of what was sent to it,
/// neither for the five seconds after which that is given up nor for ever.
#[cfg(unix)]
#[test]
fn a_run_that_is_told_to_end_does_not_wait_for_a_side_that_does_not_read() {
    let file = in_turn(
        "net-told.kl1",
        "turn(C) :- host::receive_line(C, 0, Y), said ! Y, once doubled(\"0123456789abcdef\", 21, T),
    host::send(C, T, 50, Y1), said ! Y1.
",
    );
    for way in &WAYS[..2] {
        let mut server = Server::start(way, &file, &["--", "2"]);
        let mut deaf = server.client();
        deaf.say("much\n");
        assert_eq!(server.line(), "said!host::text(\"much\")");
        assert_eq!(server.line(), "said!host::late");
        let began = Instant::now();
        let id = server.child.id().to_string();
        assert!(std::process::Command::new("kill").args(["-TERM", &id]).status().unwrap().success());
        // The end of the process, not of its output: on macOS a process that another test starts at
        // the same moment as this one may hold the output open for as long as it lives.
        server.child.wait().unwrap();
        let took = began.elapsed();
        let (status, _, told) = server.end();
        assert_eq!(status, Some(4), "{way:?}: {told}");
        assert!(took < Duration::from_secs(4), "{way:?}: {took:?}: {told}");
        drop(deaf);
    }
}

/// Other sides that never close: when the program has let go of a connection, its place is
/// free again within a few seconds, whether the other side only waits or does not even read
/// what it is sent. With one place, the next in the queue is served then.
#[test]
fn a_place_is_free_again_although_the_other_side_never_closes() {
    let file = in_turn(
        "net-places.kl1",
        "turn(C) :- host::receive_line(C, 0, Y), said ! Y, reply(Y, C).
:- proc reply(+host::reply, +snd(host::order)).
reply(Y, C) :- if host::text(\"much\") = Y then once doubled(\"0123456789abcdef\", 21, T),
    host::send(C, T, 50, Y1), said ! Y1 else host::send_line(C, \"yes\", 0, _).
",
    );
    for way in &WAYS[..2] {
        let mut server = Server::start(way, &file, &["--max-connections", "1", "--", "3"]);
        let began = Instant::now();
        let mut quiet = server.client();
        assert_eq!(quiet.ask("a\n"), "yes\n");
        assert_eq!(server.line(), "said!host::text(\"a\")");
        let mut deaf = server.client();
        deaf.say("much\n");
        assert_eq!(server.line(), "said!host::text(\"much\")");
        assert_eq!(server.line(), "said!host::late");
        let mut last = server.client();
        assert_eq!(last.ask("b\n"), "yes\n");
        // About one second for the first and six for the second. Its five begin again with every piece that the system takes, and
        // macOS asks a full buffer again after five seconds as well, now and then just before they are over: then it is eleven.
        let took = began.elapsed();
        assert!(took < Duration::from_secs(20), "{way:?}: {took:?}");
        let (status, out, told) = server.end();
        assert_eq!((status, out.as_str()), (Some(0), "said!host::text(\"b\")\n"), "{told}");
        // Until here both were open on this side.
        drop((quiet, deaf));
    }
}

/// A time limit loses nothing: a connection that comes after an accept was late is there for
/// the next one, and so is text for the next receive.
#[test]
fn what_comes_after_the_time_limit_is_there_for_the_next_request() {
    let file = program(
        "net-late.kl1",
        ":- include(host).
:- ext at : ch(string), said : ch(host::reply).
:- proc begin(+host::link).
begin(host::no_link(Y)) :- said ! Y.
begin(host::link(L, A)) :- at ! A, host::accept(L, 200, X), again(X, L).
:- proc again(+host::link, +snd(host::order)).
again(host::link(_, _), _) :- said ! host::unset.
again(host::no_link(Y), L) :- said ! Y, host::accept(L, 10000, X), talk(X).
:- proc talk(+host::link).
talk(host::no_link(Y)) :- said ! Y.
talk(host::link(C, _)) :-
    host::receive(C, 200, Y1), said ! Y1, host::send_line(C, \"now\", 0, _),
    host::receive_line(C, 10000, Y2), said ! Y2.
main :- host::start(K), host::listen(K, \"127.0.0.1:0\", X), begin(X).
",
    );
    for way in WAYS {
        let mut server = Server::start(way, &file, &[]);
        assert_eq!(server.line(), "said!host::late", "{way:?}: the accept");
        let mut client = server.client();
        assert_eq!(client.hear(), "now\n", "{way:?}");
        client.say("here\n");
        drop(client);
        let (status, out, told) = server.end();
        assert_eq!(status, Some(0), "{way:?}: {told}");
        assert_eq!(out, "said!host::late\nsaid!host::text(\"here\")\n", "{way:?}");
    }
}

/// A server that waits for connections goes on when standard input has ended, and SIGTERM
/// ends it as it ends every run: with status 4 and its reports.
#[cfg(unix)]
#[test]
fn a_signal_ends_a_server_that_waits() {
    let file = program("net-signal.kl1", ECHO);
    for way in &WAYS[..2] {
        let server = Server::start(way, &file, &["--counters", "--", "9"]);
        let mut client = server.client();
        assert_eq!(client.ask("on\n"), "on\n");
        let pid = server.child.id().to_string();
        assert!(std::process::Command::new("kill").args(["-TERM", &pid]).status().unwrap().success());
        assert_eq!(client.hear(), "", "{way:?}");
        let (status, _, told) = server.end();
        assert_eq!(status, Some(4), "{way:?}: {told}");
        assert!(told.contains("counters:"), "{way:?}: {told}");
    }
}
