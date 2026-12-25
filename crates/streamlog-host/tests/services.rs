//! The library module `host` in a program that a host in Rust runs: what is granted works, what is not is
//! answered, and timers and connections move the run on however the host waits.

use std::io::{BufRead, BufReader, Write};
use std::net::TcpStream;
use std::path::{Path, PathBuf};
use std::sync::mpsc::channel;
use std::time::{Duration, Instant};
use streamlog_host::{Error, Event, Options, Outcome, Program, Run, Services, Stop, Syntax};

const SOON: Duration = Duration::from_secs(20);

fn start(text: &str, options: Options) -> Run {
    let program = Program::from_text(&format!(":- include(host).\n{text}"), Syntax::Kl1);
    program.unwrap_or_else(|e| panic!("{e}")).start(options).unwrap_or_else(|e| panic!("{e}"))
}

fn outputs(run: &Run) -> Vec<String> {
    let mut out = Vec::new();
    for event in run.events() {
        match event {
            Event::Output(_, value) => out.push(value.to_string()),
            Event::Error(e) => out.push(format!("err({e})")),
            Event::Note(note) => out.push(note),
            Event::Halted(Outcome::Completed) => {}
            other => panic!("{other:?}: {}", run.report()),
        }
    }
    out
}

fn dir(name: &str) -> PathBuf {
    let dir = Path::new(env!("CARGO_TARGET_TMPDIR")).join(name);
    let _ = std::fs::remove_dir_all(&dir);
    std::fs::create_dir_all(&dir).unwrap();
    dir
}

const TIMER: &str = ":- ext out : ch(string).
    main :- host::start(K), new F : fut(int), host::after(K, 60, F!), wait(F, _), out ! \"fired\".";

#[test]
fn a_timer_fires_while_the_host_waits() {
    let began = Instant::now();
    let run = start(TIMER, Options::new().serve(Services::none().clock()));
    // Nobody can do anything but wait: no `Waiting` is told.
    assert_eq!(run.next(SOON), Some(Event::Output(first(&run), "fired".into())));
    assert!(began.elapsed() >= Duration::from_millis(60) && began.elapsed() < Duration::from_secs(10));
    assert_eq!(run.next(SOON), Some(Event::Halted(Outcome::Completed)));
}

/// The channel `out`, by an event that has it.
fn first(_: &Run) -> streamlog_host::Channel {
    let text = ":- ext out : ch(int). main :- out ! 1.";
    let run = Program::from_text(text, Syntax::Kl1).unwrap().start(Options::new()).unwrap();
    let Some(Event::Output(channel, _)) = run.events().next() else { panic!() };
    channel
}

#[test]
fn a_timer_calls_a_host_that_waits_elsewhere() {
    for eager in [false, true] {
        let (tell, called) = channel();
        let options = Options::new().eager(eager).serve(Services::none().clock()).on_event(move || {
            let _ = tell.send(());
        });
        let run = start(TIMER, options);
        let mut out = Vec::new();
        while !run.is_over() {
            called.recv_timeout(SOON).unwrap_or_else(|_| panic!("not called: {}", run.report()));
            while let Some(event) = run.next(Duration::ZERO) {
                out.push(event);
            }
        }
        assert!(matches!(&out[..], [Event::Output(..), Event::Halted(Outcome::Completed)]), "{out:?}");
    }
}

/// With an input still possible, the host is told that the run waits, and that it may move on by itself.
#[test]
fn a_run_that_is_served_says_so() {
    let text = ":- ext line : ch(int), out : ch(string).
        :- proc late(+snd(host::message)).
        late(K) :- new F : fut(int), host::after(K, 100, F!), wait(F, _), out ! \"late\".
        main :- host::start(K), (late(K) | line ? _, out ! \"line\").";
    let run = start(text, Options::new().serve(Services::none().clock()));
    assert_eq!(run.next(SOON), Some(Event::Waiting));
    assert!(run.is_served());
    assert_eq!(run.receiving().len(), 1, "{:?}", run.receiving());
    let Some(Event::Output(_, value)) = run.next(SOON) else { panic!("{}", run.report()) };
    assert_eq!(value, "late".into());
    assert_eq!(run.next(SOON), Some(Event::Waiting));
    assert!(!run.is_served());
    // The channels of the module are not the host's.
    assert_eq!(run.offer("host_in", 1), Err(Error::NoChannel("host_in".into())));
    run.offer("line", 1).unwrap();
    assert_eq!(outputs(&run), ["\"line\""]);
}

#[test]
fn what_is_not_granted_is_answered() {
    let text = ":- ext out : ch(host::reply).
        :- proc told(+host::link).
        told(X) :- if X = host::no_link(Y) then out ! Y else true.
        main :- host::start(K), host::env(K, \"HOME\", A), out ! A, host::read_file(K, \"Cargo.toml\", B), out ! B,
            host::listen(K, \"127.0.0.1:0\", C), told(C), host::random(K, 6, _).";
    let run = start(text, Options::new());
    let no = "host::failed(\"not allowed\")";
    assert_eq!(outputs(&run), [no, no, no, "err(std::fail)"]);
    let run = start(TIMER, Options::new());
    assert_eq!(outputs(&run)[0], "err(std::fail)");
}

#[test]
fn files_arguments_and_random_numbers() {
    let dir = dir("services");
    std::fs::write(dir.join("in.txt"), "text").unwrap();
    let text = ":- ext line : ch(string), out : ch(host::reply), n : ch(list(int)), a : ch(list(string)).
        main :- line ? D, host::start(K), once string::concat(D, \"/in.txt\", I), once string::concat(D, \"/out.txt\", O),
            host::read_file(K, I, T), out ! T, host::write_file(K, O, \"done\", W), out ! W,
            host::random(K, 1000, X), host::random(K, 1000, Y), n ! [X, Y], host::args(K, As), a ! As.";
    let path = dir.to_str().unwrap().replace('\\', "/");
    let go = |seed| {
        let services = Services::none().read(&*path).write(&*path).seed(seed).arguments(["one", "two"]);
        let run = start(text, Options::new().serve(services));
        assert_eq!(run.next(SOON), Some(Event::Waiting));
        run.offer("line", path.as_str()).unwrap();
        outputs(&run)
    };
    let one = go(1);
    // The seed is told once, when the first number is drawn.
    assert_eq!(one[..3], ["host::text(\"text\")", "host::done", "random numbers from the seed 1"]);
    assert_eq!(one[4], "cons(\"one\",cons(\"two\",nil))");
    assert_eq!(std::fs::read_to_string(dir.join("out.txt")).unwrap(), "done");
    assert_eq!(go(1), one);
    assert_ne!(go(2)[3], one[3]);
    // A grant that is none is refused at the start.
    let program = Program::from_text("main :- true.", Syntax::Kl1).unwrap();
    for services in [Services::none().read("no/such/place"), Services::none().listen("nowhere")] {
        let refused = program.start(Options::new().serve(services));
        assert!(matches!(refused, Err(Error::NoGrant(_))), "{refused:?}");
    }
}

const ECHO: &str = ":- ext at : ch(string).
    :- proc serve(+snd(host::order)).
    serve(L) :- host::accept(L, 0, X), take(X, L).
    :- proc take(+host::link, +snd(host::order)).
    take(host::link(C, _), L) :- spawn echo(C), serve(L).
    take(host::no_link(_), _) :- true.
    :- proc echo(+snd(host::order)).
    echo(C) :- host::receive_line(C, 0, Y), if Y = host::text(T) then host::send_line(C, T, 0, _), echo(C) else true.
    :- proc begin(+host::link).
    begin(host::link(L, A)) :- at ! A, serve(L).
    begin(host::no_link(_)) :- true.
    main :- host::start(K), host::listen(K, \"127.0.0.1:0\", X), begin(X).";

/// A server, with clients on threads, however its host waits.
#[test]
fn a_server_answers_its_clients() {
    let run = start(ECHO, Options::new().serve(Services::none().listen("127.0.0.1:*")));
    let Some(Event::Output(_, at)) = run.next(SOON) else { panic!("{}", run.report()) };
    let at = String::try_from(at).unwrap();
    std::thread::scope(|s| {
        let clients: Vec<_> = (0..4)
            .map(|k| {
                let at = &at;
                s.spawn(move || {
                    let mut client = BufReader::new(TcpStream::connect(at).unwrap());
                    for i in 0..50 {
                        writeln!(client.get_mut(), "{k} {i}").unwrap();
                        let mut line = String::new();
                        client.read_line(&mut line).unwrap();
                        assert_eq!(line, format!("{k} {i}\n"));
                    }
                })
            })
            .collect();
        s.spawn(|| {
            clients.into_iter().for_each(|c| c.join().unwrap());
            run.stop();
        });
        let events: Vec<Event> = run.events().collect();
        assert_eq!(events, [Event::Stopped(Stop::Asked)]);
    });
}

/// A program that never rests gets its replies only with `eager`.
#[test]
fn a_program_that_never_rests_needs_eager_replies() {
    let text = ":- ext out : ch(string).
        :- proc spin(+int).
        spin(N) :- spin(N + 1).
        main :- host::start(K), (spin(0) | new F : fut(int), host::after(K, 20, F!), wait(F, _), out ! \"fired\").";
    let services = Services::none().clock();
    let run = start(text, Options::new().workers(2).eager(true).serve(services.clone()));
    let Some(Event::Output(_, value)) = run.next(SOON) else { panic!("{}", run.report()) };
    assert_eq!(value, "fired".into());
    let run = start(text, Options::new().workers(2).serve(services));
    assert_eq!(run.next(Duration::from_millis(300)), None);
}

/// The reply to a question about the time is there before the task that asked receives: it is offered again.
#[test]
fn a_reply_that_comes_too_early_is_offered_again() {
    let text = ":- ext out : ch(string).
        :- proc spin(+int).
        spin(N) :- spin(N + 1).
        :- proc ask(+snd(host::message), +int).
        ask(K, N) :- if N = 0 then out ! \"done\" else host::now(K, _), ask(K, N - 1).
        main :- host::start(K), (spin(0) | ask(K, 500)).";
    let options = Options::new().workers(2).eager(true).serve(Services::none().clock());
    let run = start(text, options);
    let Some(Event::Output(_, value)) = run.next(SOON) else { panic!("{}", run.report()) };
    assert_eq!(value, "done".into());
}

#[test]
fn the_talk_with_the_module_is_shown_with_trace() {
    let run = start(TIMER, Options::new().trace(true).serve(Services::none().clock()));
    let mut seen = Vec::new();
    for event in run.events() {
        match event {
            Event::Output(c, v) if c == "host_out" => seen.push(format!("{c}!{v}")),
            Event::Input(c, _) => seen.push(format!("{c}?")),
            _ => {}
        }
    }
    assert_eq!(seen, ["host_out!host::req(0,host::timer(60))", "host_in?"]);
}

/// The task that takes the replies went with its group: the timer it leaves behind helps nobody.
#[test]
fn a_timer_that_nobody_can_hear_keeps_no_host_waiting() {
    let text = ":- ext line : ch(int).
        :- proc late(+snd(host::message)).
        late(K) :- new F : fut(int), host::after(K, 600000, F!), wait(F, _).
        :- proc timed(+int).
        timed(N) :- host::start(K), spawn late(K), line ? M, M = N.
        main :- new W : fut(std::outcome), group W! timed(1), wait(W, _), line ? _.";
    let run = start(text, Options::new().serve(Services::none().clock()));
    assert_eq!(run.next(SOON), Some(Event::Waiting));
    assert!(run.is_served());
    run.offer("line", 2).unwrap();
    assert!(matches!(run.next(SOON), Some(Event::Caught(_))));
    let mut event = run.next(SOON);
    while matches!(event, Some(Event::Caught(_))) {
        event = run.next(SOON);
    }
    assert_eq!(event, Some(Event::Waiting), "{}", run.report());
    assert!(!run.is_served(), "{}", run.report());
}
