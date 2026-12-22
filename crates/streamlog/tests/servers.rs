//! The server programs of `examples/`, on real sockets: what they answer, and what remains when
//! their workers are killed.

mod sockets;

use sockets::{Client, Server, WAYS};
use std::collections::{BTreeMap, BTreeSet, HashMap};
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

/// A server of `examples/` on a port of the system's choice, and its standard input.
fn serve(file: &str, way: &[&str], options: &[&str]) -> (Server, ChildStdin) {
    let mut all = options.to_vec();
    all.extend(["--", "127.0.0.1:0"]);
    let mut server = Server::start_with(way, &example(file), &all, Stdio::piped());
    let kill = server.child.stdin.take().unwrap();
    (server, kill)
}

/// What the server answers, on both machines, and a worker that is killed: its client sees the
/// end of its connection, the other client nothing, and what it had stored is there.
#[test]
fn the_key_value_server_answers_and_outlives_a_worker() {
    for way in WAYS {
        let (mut server, mut kill) = serve("kv-server.kl1", way, &[]);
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
        let (mut server, mut kill) = serve("kv-server.kl1", &["run", "--inputs", "eager"], options);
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
    let (mut server, mut kill) = serve("kv-server.kl1", &["run"], &["--record", record]);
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

/// The facts of a file as the test's editor knows them, each with its line.
#[derive(Clone, Default)]
struct File {
    defines: BTreeSet<(u64, String)>,
    uses: BTreeSet<(u64, String)>,
    imports: BTreeSet<String>,
}

impl File {
    fn random(random: &mut Random) -> File {
        let mut file = File::default();
        for _ in 0..random.below(4) {
            file.defines.insert((1 + random.below(50), format!("n{}", random.below(8))));
        }
        for _ in 0..random.below(6) {
            file.uses.insert((1 + random.below(50), format!("n{}", random.below(8))));
        }
        for _ in 0..random.below(3) {
            file.imports.insert(name(random.below(FILES)));
        }
        file
    }

    /// What the editor says of it.
    fn told(&self, name: &str) -> String {
        let mut text = format!("begin {name}\n");
        text.extend(self.uses.iter().map(|(l, n)| format!("use {l} {n}\n")));
        text.extend(self.imports.iter().map(|f| format!("import {f}\n")));
        text.extend(self.defines.iter().map(|(l, n)| format!("define {l} {n}\n")));
        text + "end\n"
    }
}

const FILES: u64 = 6;

/// The name of a file has a space in it.
fn name(n: u64) -> String {
    format!("part {n}.kl1")
}

/// The project as the editor has it, and what follows from it, computed without a rule.
#[derive(Default)]
struct Project(BTreeMap<String, File>);

impl Project {
    /// The files whose definitions are visible from a file: itself, and those it imports,
    /// directly or through others.
    fn sees(&self, from: &str) -> BTreeSet<String> {
        let mut seen = BTreeSet::from([from.to_string()]);
        let mut next = vec![from.to_string()];
        while let Some(file) = next.pop() {
            for import in self.0.get(&file).iter().flat_map(|f| &f.imports) {
                if seen.insert(import.clone()) {
                    next.push(import.clone());
                }
            }
        }
        seen
    }

    fn defines(&self, file: &str, name: &str) -> bool {
        self.0.get(file).is_some_and(|f| f.defines.iter().any(|(_, n)| n == name))
    }

    fn undefined(&self, file: &str) -> Vec<(u64, String)> {
        let sees = self.sees(file);
        let uses = self.0.get(file).map(|f| f.uses.clone()).unwrap_or_default();
        uses.into_iter().filter(|(_, n)| !sees.iter().any(|g| self.defines(g, n))).collect()
    }

    /// Where the definition of a name in a file is used.
    fn uses(&self, name: &str, file: &str) -> Vec<(String, u64)> {
        if !self.defines(file, name) {
            return Vec::new();
        }
        let from = self.0.iter().filter(|(f, _)| self.sees(f).contains(file));
        from.flat_map(|(f, facts)| facts.uses.iter().map(move |u| (f, u)))
            .filter(|(_, (_, n))| n == name)
            .map(|(f, (l, _))| (f.clone(), *l))
            .collect()
    }

    /// A question at random, and its answer.
    fn question(&self, random: &mut Random) -> (String, Vec<String>) {
        let (file, n) = (name(random.below(FILES)), format!("n{}", random.below(8)));
        match random.below(4) {
            0 => {
                let found = self.undefined(&file).iter().map(|(l, n)| format!("{l} {n}")).collect();
                (format!("undefined {file}"), found)
            }
            1 => {
                let defined = self.0.get(&file).map(|f| f.defines.clone()).unwrap_or_default();
                let unused = defined.iter().filter(|(_, n)| self.uses(n, &file).is_empty());
                (format!("unused {file}"), unused.map(|(l, n)| format!("{l} {n}")).collect())
            }
            2 => {
                let found = self.uses(&n, &file).iter().map(|(f, l)| format!("{l} {f}")).collect();
                (format!("uses {n} {file}"), found)
            }
            _ => {
                let found = |f: &String| {
                    let undefined = self.undefined(f).into_iter();
                    undefined.map(|(l, n)| format!("{l} {n} {f}")).collect::<Vec<_>>()
                };
                ("problems".to_string(), self.0.keys().flat_map(found).collect())
            }
        }
    }
}

/// The lines of an answer `found <n>`.
fn found(client: &mut Client, question: &str) -> Vec<String> {
    let first = client.ask(&format!("{question}\n"));
    let n = first.trim_end().strip_prefix("found ").and_then(|n| n.parse().ok());
    let n: usize = n.unwrap_or_else(|| panic!("{question}: {first:?}"));
    (0..n).map(|_| client.hear().trim_end().to_string()).collect()
}

/// An editor changes a project at random, six files that import one another, also in a circle, and
/// asks: every answer is the one that the test finds without rules, on the runtime with the bulk
/// queries on two of its devices and on the reference machine. Two connections take turns.
#[test]
fn the_analysis_server_answers_as_an_editor_expects() {
    let runs: [(&[&str], &[&str], u64); 3] = [
        (&["run", "--inputs", "eager"], &[], 150),
        (&["run"], &["--device", "cores"], 50),
        (&["ref", "run"], &[], 8),
    ];
    for (way, options, steps) in runs {
        let (server, _input) = serve("knowledge/analysis-server.kl1", way, options);
        let mut editors = [server.client(), server.client()];
        let mut random = Random(0xed17 + steps);
        let mut project = Project::default();
        let mut answers = 0;
        for step in 0..steps {
            let editor = &mut editors[(step % 2) as usize];
            let file = name(random.below(FILES));
            if random.below(8) == 0 {
                project.0.remove(&file);
                assert_eq!(editor.ask(&format!("forget {file}\n")), "ok\n", "{way:?}");
            } else {
                let facts = File::random(&mut random);
                assert_eq!(editor.ask(&facts.told(&file)), "ok\n", "{way:?}");
                project.0.insert(file, facts);
            }
            for _ in 0..3 {
                let (question, expected) = project.question(&mut random);
                answers += usize::from(!expected.is_empty());
                let editor = &mut editors[random.below(2) as usize];
                assert_eq!(found(editor, &question), expected, "{way:?}, step {step}: {question}");
            }
        }
        assert!(2 * answers as u64 > steps, "{way:?}: only {answers} answers had something in them");
        // Half a file is nobody's business yet, and a file with a line that is none changes nothing.
        let [mut a, mut b] = editors;
        let before = found(&mut b, "problems");
        a.say("begin part 0.kl1\nuse 1 nowhere\n");
        assert_eq!(found(&mut b, "problems"), before, "{way:?}");
        assert_eq!(a.ask("use one nowhere\nend\n"), "error: not understood: use one nowhere\n", "{way:?}");
        assert_eq!(found(&mut b, "problems"), before, "{way:?}");
        assert_eq!(a.ask("end\n"), "error: `end` without `begin`\n", "{way:?}");
    }
}
