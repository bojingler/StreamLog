//! The server programs of `examples/`, on real sockets: what they answer, and what remains when
//! their workers are killed.

mod sockets;

use sockets::{Client, Server, WAYS};
use std::collections::{BTreeSet, HashMap};
use std::io::{BufRead, Write};
use std::net::SocketAddr;
use std::path::PathBuf;
use std::process::{ChildStdin, Stdio};
use std::sync::atomic::{AtomicBool, Ordering};
use std::sync::{Arc, Mutex};
use std::time::{Duration, Instant};

fn example(file: &str) -> String {
    let path = PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("../../examples").join(file);
    path.to_str().expect("a UTF-8 path").to_string()
}

/// The key-value server on a port of the system's choice, and its standard input.
fn kv_server(way: &[&str], options: &[&str]) -> (Server, ChildStdin) {
    let mut all = options.to_vec();
    all.extend(["--", "127.0.0.1:0"]);
    let mut server = Server::start_with(way, &example("kv-server.kl1"), &all, Stdio::piped());
    let kill = server.child.stdin.take().unwrap();
    (server, kill)
}

/// What the server answers, on both machines, and a worker that is killed: its client sees the
/// end of its connection, the other client nothing, and what it had stored is there.
#[test]
fn the_key_value_server_answers_and_outlives_a_worker() {
    for way in WAYS {
        let (mut server, mut kill) = kv_server(way, &[]);
        let (mut a, mut b) = (server.client(), server.client());
        for (line, answer) in [
            ("put name Ada Lovelace", "ok"),
            ("get name", "value Ada Lovelace"),
            ("get nobody", "none"),
            ("put x 1", "ok"),
            ("put x 2", "ok"),
            ("list", "keys name x"),
            ("del x", "ok"),
            ("del x", "none"),
            ("list", "keys name"),
            ("get two words", "error: put <key> <value>, get <key>, del <key> or list"),
        ] {
            assert_eq!(a.ask(&format!("{line}\n")), format!("{answer}\n"), "{way:?}: {line}");
        }
        assert_eq!(b.ask("get name\n"), "value Ada Lovelace\n", "{way:?}");
        let numbers: HashMap<String, usize> = (0..2).map(|_| opened(&server.line()).unwrap()).collect();
        writeln!(kill, "kill?{}", numbers[&local(&a)]).unwrap();
        assert_eq!(a.hear(), "", "{way:?}: the end of the killed worker's connection");
        assert_eq!(b.ask("get name\n"), "value Ada Lovelace\n", "{way:?}");
        assert_eq!(server.client().ask("list\n"), "keys name\n", "{way:?}");
    }
}

/// The peer and the number of a line `log!open(3,"127.0.0.1:52410")`.
fn opened(line: &str) -> Option<(String, usize)> {
    let (number, peer) = line.strip_prefix("log!open(")?.strip_suffix("\")")?.split_once(",\"")?;
    Some((peer.to_string(), number.parse().ok()?))
}

fn local(client: &Client) -> String {
    let address: SocketAddr = client.0.get_ref().local_addr().unwrap();
    address.to_string()
}

/// Random numbers of a fixed function of the seed (xorshift).
struct Random(u64);

impl Random {
    fn below(&mut self, n: u64) -> u64 {
        self.0 ^= self.0 << 13;
        self.0 ^= self.0 >> 7;
        self.0 ^= self.0 << 17;
        self.0 % n
    }
}

/// What the test knows of the server while it runs, from its log and from what it killed.
#[derive(Default)]
struct Known {
    /// The number of the connection from each address of a client.
    number: HashMap<String, usize>,
    open: BTreeSet<usize>,
    /// Told to fail; entered before the server hears of it.
    killed: BTreeSet<usize>,
    failed: BTreeSet<usize>,
}

const CLIENTS: u64 = 8;
const KILLS: usize = 60;
/// Keys that are there from the start, so that the store takes its time for a request, and a kill
/// finds workers that wait for its answer.
const FILLED: usize = 400;

/// A client that fails ends the test for the others too.
struct Stop<'a>(&'a AtomicBool);

impl Drop for Stop<'_> {
    fn drop(&mut self) {
        if std::thread::panicking() {
            self.0.store(true, Ordering::SeqCst);
        }
    }
}

/// Several clients at work, each on keys of its own, while workers are killed at random moments:
///
/// - every `put` and `del` that was answered is kept, and one whose answer never came was done
///   or was not;
/// - only the client of a worker that was killed sees its connection end;
/// - no worker fails that was not killed.
#[test]
fn a_put_that_was_answered_outlives_the_workers_that_are_killed() {
    for options in [&["--workers", "4"][..], &["--workers", "1"]] {
        let (mut server, mut kill) = kv_server(&["run", "--inputs", "eager"], options);
        let known = Arc::new(Mutex::new(Known::default()));
        let done = AtomicBool::new(false);
        let mut out = std::mem::replace(&mut server.out, sockets::nothing());
        let log = known.clone();
        let reader = std::thread::spawn(move || {
            let mut line = String::new();
            while out.read_line(&mut line).is_ok_and(|n| n > 0) {
                let mut known = log.lock().unwrap();
                let text = line.trim_end();
                if let Some((peer, n)) = opened(text) {
                    known.number.insert(peer, n);
                    known.open.insert(n);
                } else if let Some(rest) = text.strip_prefix("log!failed(") {
                    let n = rest.split(',').next().unwrap().parse().unwrap();
                    known.failed.insert(n);
                    known.open.remove(&n);
                } else if let Some(rest) = text.strip_prefix("log!closed(") {
                    known.open.remove(&rest.trim_end_matches(')').parse().unwrap());
                }
                line.clear();
            }
        });
        let mut first = server.client();
        let mut keys = BTreeSet::new();
        for n in 0..FILLED {
            assert_eq!(first.ask(&format!("put filled-{n} {n}\n")), "ok\n");
            keys.insert(format!("filled-{n}"));
        }
        drop(first);
        // What each client may find under each of its keys in the end.
        let books: Vec<HashMap<String, BTreeSet<Option<String>>>> = std::thread::scope(|scope| {
            let clients: Vec<_> = (0..CLIENTS)
                .map(|c| {
                    let (port, known, done) = (server.port, &known, &done);
                    scope.spawn(move || at_work(c, port, known, done))
                })
                .collect();
            let mut random = Random(0x5eed);
            let until = Instant::now() + Duration::from_secs(60);
            while known.lock().unwrap().killed.len() < KILLS
                && Instant::now() < until
                && !done.load(Ordering::SeqCst)
            {
                std::thread::sleep(Duration::from_micros(500 + random.below(8000)));
                let victim = {
                    let mut known = known.lock().unwrap();
                    let live: Vec<usize> = known.open.difference(&known.killed).copied().collect();
                    let victim = (!live.is_empty()).then(|| live[random.below(live.len() as u64) as usize]);
                    known.killed.extend(victim);
                    victim
                };
                if let Some(n) = victim {
                    writeln!(kill, "kill?{n}").unwrap();
                }
            }
            done.store(true, Ordering::SeqCst);
            clients.into_iter().map(|c| c.join().unwrap()).collect()
        });
        let mut last = server.client();
        for (key, may) in books.iter().flatten() {
            let found = value(&last.ask(&format!("get {key}\n")));
            assert!(may.contains(&found), "{options:?}: {key} is {found:?}, not one of {may:?}");
            if found.is_some() {
                keys.insert(key.clone());
            }
        }
        let list = last.ask("list\n");
        let listed: BTreeSet<String> = list.split_whitespace().skip(1).map(String::from).collect();
        assert_eq!(listed, keys, "{options:?}");
        drop(last);
        // The log is complete when the server is gone: its pipe ends.
        std::thread::sleep(Duration::from_millis(200));
        drop(server);
        reader.join().unwrap();
        let known = known.lock().unwrap();
        assert_eq!(known.killed.len(), KILLS, "{options:?}: too few workers killed in a minute");
        assert!(known.failed.is_subset(&known.killed), "{options:?}: {:?}", known.failed);
        assert!(known.failed.len() > KILLS / 2, "{options:?}: only {} failed", known.failed.len());
    }
}

/// The value in an answer to `get`.
fn value(answer: &str) -> Option<String> {
    match answer.trim_end() {
        "none" => None,
        answer => Some(answer.strip_prefix("value ").unwrap_or_else(|| panic!("{answer:?}")).to_string()),
    }
}

/// One client: puts, gets and deletes on its own keys, a new connection whenever its worker was
/// killed, until the test says that it is done. Returns what each key may hold.
fn at_work(
    client: u64,
    port: u16,
    known: &Mutex<Known>,
    done: &AtomicBool,
) -> HashMap<String, BTreeSet<Option<String>>> {
    let _stop = Stop(done);
    let mut random = Random(client + 1);
    let mut books: HashMap<String, BTreeSet<Option<String>>> = HashMap::new();
    let mut connection = Client::of(port);
    let mut step = 0;
    while !done.load(Ordering::SeqCst) {
        step += 1;
        let key = format!("c{client}-{}", random.below(5));
        let may = books.entry(key.clone()).or_insert_with(|| BTreeSet::from([None]));
        let (line, new) = match random.below(4) {
            0 => (format!("get {key}\n"), None),
            1 => (format!("del {key}\n"), Some(None)),
            _ => (format!("put {key} v{step} of {client}\n"), Some(Some(format!("v{step} of {client}")))),
        };
        match connection.try_ask(&line) {
            Some(answer) => match new {
                None => {
                    let found = value(&answer);
                    assert!(may.contains(&found), "{key} is {found:?}, not one of {may:?}");
                    *may = BTreeSet::from([found]);
                }
                Some(new) => {
                    let ok = answer == "ok\n" || (answer == "none\n" && new.is_none() && may.contains(&None));
                    assert!(ok, "{line:?}: {answer:?}");
                    *may = BTreeSet::from([new]);
                }
            },
            // The connection has ended without an answer: done or not done, but only if its
            // worker was killed.
            None => {
                may.extend(new);
                let me = local(&connection);
                let known = known.lock().unwrap();
                assert!(
                    known.number.get(&me).is_some_and(|n| known.killed.contains(n)),
                    "client {client}: its connection ended, and nobody had killed its worker"
                );
                drop(known);
                connection = Client::of(port);
            }
        }
    }
    books
}

/// A server that was recorded while a worker was killed, and stopped by a signal: the record is an
/// execution of the reference machine.
#[cfg(unix)]
#[test]
fn a_recorded_kill_replays() {
    let record = PathBuf::from(env!("CARGO_TARGET_TMPDIR")).join("servers-kill.txt");
    let record = record.to_str().unwrap();
    let (mut server, mut kill) = kv_server(&["run"], &["--record", record]);
    let (mut a, mut b) = (server.client(), server.client());
    assert_eq!((a.ask("put k 1\n"), b.ask("get k\n")), ("ok\n".into(), "value 1\n".into()));
    let numbers: HashMap<String, usize> = (0..2).map(|_| opened(&server.line()).unwrap()).collect();
    writeln!(kill, "kill?{}", numbers[&local(&a)]).unwrap();
    assert_eq!((a.hear(), b.ask("get k\n")), (String::new(), "value 1\n".into()));
    let told = std::process::Command::new("kill").args(["-TERM", &server.child.id().to_string()]).status();
    assert!(told.unwrap().success());
    let (status, _, told) = server.end();
    assert_eq!(status, Some(4), "{told}");
    let out = sockets::command(&["replay"], &example("kv-server.kl1"), &[record]).output().unwrap();
    let said = String::from_utf8_lossy(&out.stdout);
    assert_eq!(out.status.code(), Some(0), "{said}{}", String::from_utf8_lossy(&out.stderr));
    assert!(said.starts_with("the run is an execution of the reference machine"), "{said}");
}
