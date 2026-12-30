//! A run that is stopped from outside (specification §5, X4; since 0.3.40): SIGTERM and
//! Ctrl-C end the run, not the process, so it still says where it stood and gives its
//! counters and its record. On Unix, where a test can send a signal to one process.
#![cfg(unix)]

use std::io::{BufRead, BufReader, Read, Write};
use std::process::{Child, Command, Stdio};
use std::time::{Duration, Instant};

const BIN: &str = env!("CARGO_BIN_EXE_streamlog");

fn path(name: &str) -> String {
    std::path::Path::new(env!("CARGO_TARGET_TMPDIR")).join(name).to_str().unwrap().to_string()
}

fn program(name: &str, src: &str) -> String {
    let path = path(name);
    std::fs::write(&path, src).unwrap();
    path
}

fn start(file: &str, options: &[&str]) -> Child {
    let mut command = Command::new(BIN);
    command.args(["run", file]).args(options);
    limited(command)
}

/// Starts it with pipes, and kills it after half a minute if it is still there, so that a
/// run that does not end fails its test rather than holding it.
fn limited(mut command: Command) -> Child {
    let child = command.stdin(Stdio::piped()).stdout(Stdio::piped()).stderr(Stdio::piped()).spawn().unwrap();
    let id = child.id().to_string();
    std::thread::spawn(move || {
        std::thread::sleep(Duration::from_secs(30));
        // The test program has ended long before, unless something hangs.
        let _ = Command::new("kill").args(["-KILL", &id]).stderr(Stdio::null()).status();
    });
    child
}

/// Few steps suffice for these records; without the limit a replay that is lost goes on long.
fn replay(file: &str, record: &str) -> std::io::Result<std::process::Output> {
    Command::new(BIN).args(["replay", file, record, "--max-steps", "20000"]).output()
}

fn send(signal: &str, child: &Child) {
    let sent = Command::new("kill").args([signal, &child.id().to_string()]).status().unwrap();
    assert!(sent.success());
}

/// Reads the first line of the output, and leaves the rest where it is.
fn first_line(child: &mut Child) -> (String, BufReader<std::process::ChildStdout>) {
    let mut out = BufReader::new(child.stdout.take().unwrap());
    let mut line = String::new();
    out.read_line(&mut line).unwrap();
    (line, out)
}

fn rest(mut from: impl Read) -> String {
    let mut text = String::new();
    from.read_to_string(&mut text).unwrap();
    text
}

/// Two tasks: one says three things and waits, the other goes on for ever without a visible
/// step, so the state is never quiescent.
const SPINNING: &str = ":- ext out : ch(int).\n:- ext in : ch(int).\n\
    :- proc spin(+int).\nspin(N) :- spin(N + 1).\n\
    :- proc say(+snd(int)).\nsay(C) :- C ! 1, C ! 2, C ! 3.\n\
    main :- new C : ch(int, 1), spawn spin(0), spawn say(C⁺),\n\
        C⁻ ? X, C⁻ ? Y, C⁻ ? Z, out ! X, out ! Y, out ! Z, in ? _.\n";

#[test]
fn a_running_program_that_is_told_to_end_still_reports() {
    let file = program("spinning.kl1", SPINNING);
    let record = path("spinning.rec");
    let mut child = start(&file, &["--counters", "--record", &record]);
    let _open = child.stdin.take();
    let (line, out) = first_line(&mut child);
    std::thread::sleep(Duration::from_millis(100));
    send("-TERM", &child);
    let output = line + &rest(out);
    let said = rest(child.stderr.take().unwrap());
    assert_eq!(child.wait().unwrap().code(), Some(4), "{said}");
    assert_eq!(output, "out!1\nout!2\nout!3\n");
    assert!(
        said.contains("streamlog: terminated by SIGTERM; the run was still going on (the state was not quiescent); no error was shown (no `err` label)"),
        "{said}"
    );
    assert!(said.contains("streamlog: counters: ") && said.contains("calls: spin "), "{said}");
    // The record is what there was of the run: the replay follows it and ends there, though
    // `spin` would go on for ever.
    let text = std::fs::read_to_string(&record).unwrap();
    assert!(text.ends_with("cut\nstatus 4\n"), "{text}");
    let replayed = replay(&file, &record).unwrap();
    let shown = String::from_utf8_lossy(&replayed.stdout);
    assert!(replayed.status.success(), "{shown}{}", String::from_utf8_lossy(&replayed.stderr));
    assert!(shown.contains("as far as the run went before it was ended"), "{shown}");
    // A cut record is still held to what it says.
    let wrong = path("spinning-wrong.rec");
    std::fs::write(&wrong, text.replace("out!3", "out!4")).unwrap();
    let replayed = replay(&file, &wrong).unwrap();
    assert_eq!(replayed.status.code(), Some(1), "{}", String::from_utf8_lossy(&replayed.stdout));
}

#[test]
fn a_waiting_program_that_is_told_to_end_says_that_it_waited() {
    // With and without the module `host`, whose timers are waited for elsewhere.
    let plain = ":- ext in : ch(int).\n:- ext out : ch(int).\nmain :- out ! 1, in ? N, out ! N.\n";
    let timer = ":- include(host).\n:- ext out : ch(int).\n\
        main :- host::start(H), out ! 1, new F : fut(int), host::after(H, 3600000, F!), out ! 2.\n";
    for (name, src, closed) in [("plain", plain, false), ("timer", timer, true)] {
        let file = program(&format!("waiting-{name}.kl1"), src);
        let record = path(&format!("waiting-{name}.rec"));
        let mut child = start(&file, &["--record", &record]);
        // The run with a timer waits on after the end of its input.
        let open = child.stdin.take().filter(|_| !closed);
        let (line, out) = first_line(&mut child);
        assert_eq!(line, "out!1\n", "{name}: {}", rest(child.stderr.take().unwrap()));
        std::thread::sleep(Duration::from_millis(200));
        let sent = Instant::now();
        send("-TERM", &child);
        let said = rest(child.stderr.take().unwrap());
        assert_eq!(child.wait().unwrap().code(), Some(4), "{name}: {said}");
        assert!(sent.elapsed() < Duration::from_secs(3), "{name}: {:?}", sent.elapsed());
        assert_eq!(rest(out), "", "{name}");
        assert!(said.contains("terminated by SIGTERM; the run was waiting for input on "), "{name}: {said}");
        // Such a run has a state to replay to, so its record is not cut.
        assert!(!std::fs::read_to_string(&record).unwrap().contains("cut\n"), "{name}");
        let replayed = replay(&file, &record).unwrap();
        assert!(replayed.status.success(), "{name}: {}", String::from_utf8_lossy(&replayed.stdout));
        drop(open);
    }
}

/// Prints for ever; the pipe is full soon after nobody reads it.
const PRINTING: &str =
    ":- ext out : ch(int).\n:- proc count(+int).\ncount(N) :- out ! N, count(N + 1).\nmain :- count(0).\n";

#[test]
fn an_interrupt_ends_a_run_as_well() {
    // A shell without job control starts its background jobs, and this test with them,
    // ignoring SIGINT; a run started so ignores it too, as it should.
    let asked = Command::new("sh").args(["-c", "kill -INT $$; echo ignored"]).output().unwrap();
    if !asked.stdout.is_empty() {
        eprintln!("SIGINT is ignored here: not tested");
        return;
    }
    let file =
        program("interrupted.kl1", ":- ext in : ch(int).\n:- ext out : ch(int).\nmain :- out ! 1, in ? _.\n");
    let mut child = start(&file, &[]);
    let _open = child.stdin.take();
    assert_eq!(first_line(&mut child).0, "out!1\n");
    send("-INT", &child);
    let said = rest(child.stderr.take().unwrap());
    assert_eq!(child.wait().unwrap().code(), Some(4), "{said}");
    assert!(said.contains("terminated by SIGINT; the run was waiting"), "{said}");
}

#[test]
fn a_run_that_cannot_stop_does_not_keep_the_one_who_asked() {
    let file = program("printing.kl1", PRINTING);
    let mut child = start(&file, &["--counters"]);
    let (line, out) = first_line(&mut child);
    assert_eq!(line, "out!0\n");
    std::thread::sleep(Duration::from_millis(500));
    let sent = Instant::now();
    send("-TERM", &child);
    let said = rest(child.stderr.take().unwrap());
    assert_eq!(child.wait().unwrap().code(), Some(4), "{said}");
    let took = sent.elapsed();
    assert!(took > Duration::from_secs(4) && took < Duration::from_secs(20), "{took:?}");
    assert!(said.contains("terminated by SIGTERM; the run did not stop within 5 s"), "{said}");
    drop(out);
}

/// The run has stopped, and its record goes to somebody who reads it only after the five seconds: that is no run that cannot stop, so the process
/// waits and gives all of it.
#[test]
fn the_reports_of_a_stopped_run_may_take_their_time() {
    let file = program("spinning-late.kl1", SPINNING);
    let record = path("late.fifo");
    let _ = std::fs::remove_file(&record);
    assert!(Command::new("mkfifo").arg(&record).status().unwrap().success());
    let mut child = start(&file, &["--record", &record]);
    let (line, _out) = first_line(&mut child);
    assert_eq!(line, "out!1\n");
    send("-TERM", &child);
    std::thread::sleep(Duration::from_secs(7));
    // Whoever opens the pipe waits for the other end, so the process must be there.
    if child.try_wait().unwrap().is_some() {
        panic!("it ended without its record: {}", rest(child.stderr.take().unwrap()));
    }
    let recorded = std::fs::read_to_string(&record).unwrap();
    let said = rest(child.stderr.take().unwrap());
    assert_eq!(child.wait().unwrap().code(), Some(4), "{said}");
    assert!(said.contains("terminated by SIGTERM; the run was still going on"), "{said}");
    assert_eq!(recorded.lines().filter(|l| l.starts_with("event ")).count(), 3, "{recorded}");
    std::fs::remove_file(&record).unwrap();
}

#[test]
fn a_stopped_run_prints_all_that_it_had_shown() {
    // The run is ahead of its output by many lines when it is stopped: they are part of it,
    // and of its record.
    let file = program("printing-read.kl1", PRINTING);
    let record = path("printing-read.rec");
    let mut child = start(&file, &["--record", &record]);
    let (first, out) = first_line(&mut child);
    let reader = std::thread::spawn(move || rest(out));
    std::thread::sleep(Duration::from_millis(100));
    send("-TERM", &child);
    let output = first + &reader.join().unwrap();
    let said = rest(child.stderr.take().unwrap());
    assert_eq!(child.wait().unwrap().code(), Some(4), "{said}");
    let shown = output.lines().count();
    assert!(output.lines().enumerate().all(|(i, l)| l == format!("out!{i}")), "{shown} lines, not in order");
    let recorded =
        std::fs::read_to_string(&record).unwrap().lines().filter(|l| l.starts_with("event ")).count();
    assert!(shown > 100 && shown == recorded, "{shown} lines printed, {recorded} events in the record");
}

#[test]
fn a_second_signal_ends_the_process_at_once() {
    use std::os::unix::process::ExitStatusExt;
    let file = program("printing-twice.kl1", PRINTING);
    let mut child = start(&file, &[]);
    let (_, out) = first_line(&mut child);
    std::thread::sleep(Duration::from_millis(500));
    let sent = Instant::now();
    send("-TERM", &child);
    std::thread::sleep(Duration::from_millis(300));
    send("-TERM", &child);
    let status = child.wait().unwrap();
    assert_eq!(status.signal(), Some(15), "{status}");
    assert!(sent.elapsed() < Duration::from_secs(4), "{:?}", sent.elapsed());
    drop(out);
}

#[test]
fn a_signal_that_the_run_was_started_ignoring_stays_ignored() {
    let file = program(
        "ignoring.kl1",
        ":- ext in : ch(int).\n:- ext out : ch(int).\nmain :- out ! 1, in ? N, out ! N.\n",
    );
    let mut command = Command::new("sh");
    command.args(["-c", "trap '' INT; exec \"$0\" run \"$1\"", BIN, &file]);
    let mut child = limited(command);
    let mut input = child.stdin.take().unwrap();
    let (line, out) = first_line(&mut child);
    assert_eq!(line, "out!1\n");
    send("-INT", &child);
    std::thread::sleep(Duration::from_millis(300));
    // It still takes its input and completes.
    writeln!(input, "in?7").unwrap();
    assert_eq!(rest(out), "out!7\n");
    assert_eq!(child.wait().unwrap().code(), Some(0));
}
