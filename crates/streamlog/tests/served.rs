//! Standard input and the module `host` at the same time: either may move a run on, and neither may hold up the
//! other or be forgotten (`docs/reference/host-protocol.md`, *Host interface* and *Services of the host*).

mod sockets;

use sockets::{Server, WAYS, command, program};
use std::io::{BufRead, BufReader, Write};
use std::process::{Output, Stdio};
use std::time::{Duration, Instant};

fn run(way: &[&str], file: &str, options: &[&str], input: &str) -> Output {
    let mut child = command(way, file, options).stdin(Stdio::piped()).spawn().unwrap();
    child.stdin.take().unwrap().write_all(input.as_bytes()).unwrap();
    child.wait_with_output().unwrap()
}

const LATE: &str = ":- include(host).
:- ext a : ch(int), b : ch(int), out : ch(string).
:- proc late(+snd(host::message)).
late(K) :- new F : fut(int), host::after(K, 80, F!), wait(F, _), {then}out ! \"late\".
:- proc always(+int).
always(N) :- a ? _, out ! \"a\", always(N).
main :- host::start(K), (late(K) | always(0)).
";

/// While a timer runs, an input for a task that only the timer brings to its receive waits, and so do those
/// after it, although a task could take them; and the end of the input does not end the run before the timer
/// has fired.
#[test]
fn what_a_timer_may_still_bring_is_waited_for() {
    let then = program("served-then.kl1", &LATE.replace("{then}", "b ? _, "));
    let none = program("served-none.kl1", &LATE.replace("{then}", ""));
    for way in WAYS {
        for (file, input, expected) in
            [(&then, "b?1\na?2\n", "out!\"late\"\nout!\"a\"\n"), (&none, "", "out!\"late\"\n")]
        {
            let ran = run(way, file, &[], input);
            let told = String::from_utf8_lossy(&ran.stderr);
            assert_eq!(String::from_utf8_lossy(&ran.stdout), expected, "{way:?}: {told}");
            assert_eq!(ran.status.code(), Some(4), "{way:?}: {told}");
            assert!(!told.contains("ignored"), "{way:?}: {told}");
        }
    }
}

/// Tasks that receive are removed with their groups all the time. An input is taken by one of them, or it is kept
/// for the next that receives: none is lost between the look at who receives and the offer.
#[test]
fn an_input_whose_task_was_removed_is_kept() {
    const INPUTS: usize = 3000;
    let src = ":- ext i : ch(int).
:- proc takes(+int).
takes(N) :- i ? _, takes(N).
:- proc fails(+int).
fails(N) :- N = 1.
:- proc duo(+int).
duo(N) :- spawn takes(N), spawn takes(N), fails(N).
:- proc rounds(+int).
rounds(N) :- if N = 0 then takes(0)
    else new W : fut(std::outcome), group W! duo(0), wait(W, _), rounds(N - 1).
main :- rounds(3000).
";
    let file = program("served-removed.kl1", src);
    let input: String = (0..INPUTS).map(|n| format!("i?{n}\n")).collect();
    // It takes a moment that is rare: several runs.
    for _ in 0..5 {
        let ran = run(&["run"], &file, &["--inputs", "eager", "--trace"], &input);
        let out = String::from_utf8_lossy(&ran.stdout);
        let taken: Vec<usize> =
            out.lines().filter_map(|l| l.strip_prefix("i?")).map(|n| n.parse().unwrap()).collect();
        assert_eq!(taken, (0..INPUTS).collect::<Vec<_>>(), "{}", String::from_utf8_lossy(&ran.stderr));
    }
}

/// A server that also receives from standard input answers at once while nobody types: what the network brings ends
/// the wait for a line.
#[test]
fn a_silent_standard_input_holds_up_no_connection() {
    let src = ":- include(host).
:- ext at : ch(string), line : ch(string).
:- proc typed(+int).
typed(N) :- line ? _, typed(N).
:- proc serve(+host::link).
serve(host::link(L, A)) :- at ! A, host::accept(L, 0, X), take(X).
serve(host::no_link(_)) :- true.
:- proc take(+host::link).
take(host::link(C, _)) :- echo(C).
take(host::no_link(_)) :- true.
:- proc echo(+snd(host::order)).
echo(C) :- host::receive_line(C, 0, Y),
    if Y = host::text(T) then host::send_line(C, T, 0, _), echo(C) else true.
main :- host::start(K), host::listen(K, \"127.0.0.1:0\", X), (serve(X) | typed(0)).
";
    let file = program("served-silent.kl1", src);
    let server = Server::start_with(&["run"], &file, &[], Stdio::piped());
    let mut client = server.client();
    let began = Instant::now();
    for n in 0..100 {
        assert_eq!(client.ask(&format!("{n}\n")), format!("{n}\n"));
    }
    let took = began.elapsed();
    // With a wait of a tenth of a second for each it would be ten.
    assert!(took < Duration::from_secs(4), "{took:?}");
}

/// In a program that never rests, timers fire with `--inputs eager`.
#[test]
fn a_timer_fires_in_a_program_that_never_rests() {
    let src = ":- include(host).
:- ext out : ch(string).
:- proc spin(+int).
spin(N) :- spin(N + 1).
:- proc timed(+snd(host::message)).
timed(K) :- new F : fut(int), host::after(K, 50, F!), wait(F, _), out ! \"fired\".
main :- host::start(K), (spin(0) | timed(K)).
";
    let file = program("served-restless.kl1", src);
    let mut child = command(&["run"], &file, &["--inputs", "eager", "--workers", "2"]).spawn().unwrap();
    let mut out = BufReader::new(child.stdout.take().unwrap());
    let (tell, told) = std::sync::mpsc::channel();
    std::thread::spawn(move || {
        let mut line = String::new();
        let _ = out.read_line(&mut line);
        let _ = tell.send(line);
    });
    let line = told.recv_timeout(Duration::from_secs(20));
    child.kill().unwrap();
    child.wait().unwrap();
    assert_eq!(line.as_deref(), Ok("out!\"fired\"\n"));
}
