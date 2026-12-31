//! The host of a test: what the lines `% host-…:` of a program file say takes the place of the
//! clock, the files, the arguments and the network of this machine, so that `streamlog test` can run
//! a program that includes the module `host`, and every run finds the same (`docs/reference/testing.md`,
//! *Tests*).
//!
//! Its **clock** stands still while the program can move, and goes to the next timer when everything
//! waits: a limit of ten seconds is tested at once, and the shorter of two times always comes first.
//! Its **files** are in memory. A **client** connects to a listener of the program, a **server** is
//! there for the program to connect to; either sends its text and finishes, and what it received is
//! looked at when the run ends.
//!
//! The replies are those of [`crate::host`] in the same case, and in the same words. A `TestHost` is a
//! plain value: the exploration of the runs of a program keeps one with each of its states.

use crate::host::{Host, draw, in_channel, out_channel, strings};
use crate::net::{Address, Demand, Got, Inbox};
use std::collections::{BTreeMap, VecDeque};
use std::hash::{Hash, Hasher};
use std::sync::Arc;
use streamlog_core::{Program, Term, quoted};

/// The lines of a test that say what its host is, without their `% ` and `:`.
pub const LINES: [&str; 8] = [
    "host-args",
    "host-client",
    "host-clock",
    "host-env",
    "host-file",
    "host-file-after",
    "host-seed",
    "host-server",
];

/// The other side of one connection.
#[derive(Clone, Debug)]
struct Peer {
    /// The line that says it.
    line: usize,
    /// A server, which the program connects to, or a client of a listener of the program.
    server: bool,
    address: String,
    sends: Sends,
    /// What it must have received when the run ends, if the line says so.
    receives: Option<String>,
}

#[derive(Clone, Debug)]
enum Sends {
    Text(String),
    /// The connection does not come about, for this reason.
    Failed(String),
    /// The server does not answer.
    Late,
}

/// What the lines say and no run changes.
#[derive(Debug, Default)]
struct Given {
    args: Vec<String>,
    /// `None` without a line: then the variables are not allowed.
    env: Option<BTreeMap<String, String>>,
    /// The clock goes no further than this.
    until: Option<i128>,
    /// The files as they must be when the run ends; `None`: there is none.
    after: Vec<(String, Option<String>)>,
    peers: Vec<Peer>,
}

/// [`Given`], the same in every state of a run, so that states need not compare it.
#[derive(Clone, Debug)]
struct Fixed(Arc<Given>);

impl PartialEq for Fixed {
    fn eq(&self, _: &Fixed) -> bool {
        true
    }
}

impl Eq for Fixed {}

impl Hash for Fixed {
    fn hash<H: Hasher>(&self, _: &mut H) {}
}

#[derive(Clone, Debug, PartialEq, Eq, Hash)]
struct Timer {
    due: i128,
    /// The number of the request.
    number: String,
    kind: Kind,
}

#[derive(Clone, Debug, PartialEq, Eq, Hash)]
enum Kind {
    /// A timer, with its name if it can be cancelled.
    Fires(Option<String>),
    /// The time limit of a request that waits for the network.
    Limit,
}

#[derive(Clone, Debug, PartialEq, Eq, Hash)]
enum Link {
    /// With the requests for a connection that wait.
    Listener { address: String, accepts: Vec<String> },
    /// With the number of its other side among the peers.
    Connection { peer: usize, inbox: Inbox, finished: bool },
}

/// The host of one run of a test.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct TestHost {
    given: Fixed,
    now: i128,
    rng: u64,
    /// The files, by [`plain`] path; for one that cannot be used, why.
    files: BTreeMap<String, Result<String, String>>,
    /// In the order in which they were asked for.
    timers: Vec<Timer>,
    /// The requests for a connection to a server that does not answer.
    connecting: Vec<String>,
    links: BTreeMap<String, Link>,
    /// What each peer has received; `None` while it has no connection.
    received: Vec<Option<String>>,
    ready: VecDeque<Term>,
}

/// A path without `.`, `..` and doubled separators, as the program and the lines may write it.
fn plain(path: &str) -> String {
    let mut parts: Vec<&str> = Vec::new();
    for part in path.split('/') {
        match part {
            "" | "." => {}
            ".." if parts.last().is_some_and(|p| *p != "..") => {
                parts.pop();
            }
            other => parts.push(other),
        }
    }
    format!("{}{}", if path.starts_with('/') { "/" } else { "" }, parts.join("/"))
}

fn failed(why: &str) -> String {
    format!("host::failed({})", quoted(why))
}

fn opened(address: &str) -> String {
    format!("host::opened({})", quoted(address))
}

/// A part of a line: a string as the program writes it, or a word.
#[derive(Debug, PartialEq)]
enum Part {
    Text(String),
    Word(String),
}

/// The strings and words of a line, which spaces separate.
fn parts(prog: &Program, text: &str) -> Result<Vec<Part>, String> {
    let mut found = Vec::new();
    let mut rest = text.trim_start();
    while !rest.is_empty() {
        let end = if rest.starts_with('"') {
            let mut escaped = false;
            let close = rest.char_indices().skip(1).find(|(_, c)| {
                let closes = *c == '"' && !escaped;
                escaped = *c == '\\' && !escaped;
                closes
            });
            close.map(|(i, _)| i + 1).ok_or("a string has no end")?
        } else {
            rest.find(char::is_whitespace).unwrap_or(rest.len())
        };
        let (part, after) = rest.split_at(end);
        if part.starts_with('"') {
            let value = streamlog_syntax::parse_written_value(prog, part)
                .map_err(|d| format!("`{part}`: {}", d.msg))?;
            let Term::Str(text) = &value else { return Err(format!("`{part}` is no string")) };
            found.push(Part::Text(text.to_string()));
            if !after.is_empty() && !after.starts_with(char::is_whitespace) {
                return Err(format!("a space is missing after {part}"));
            }
        } else {
            found.push(Part::Word(part.to_string()));
        }
        rest = after.trim_start();
    }
    Ok(found)
}

/// What a line of each kind looks like.
fn form(line: &str) -> &'static str {
    match line {
        "host-args" => "`% host-args: \"one\" \"two\"`",
        "host-client" => {
            "`% host-client: \"127.0.0.1:7000\" \"what it sends\"`, and after it, if you like, what it must receive"
        }
        "host-clock" => "`% host-clock: 1000`, in milliseconds, or `% host-clock: 1000 to 61000`",
        "host-env" => "`% host-env: \"NAME\" \"value\"`",
        "host-file" => "`% host-file: \"path\" \"its text\"` or `% host-file: \"path\" failed \"not UTF-8\"`",
        "host-file-after" => {
            "`% host-file-after: \"path\" \"its text\"` or `% host-file-after: \"path\" none`"
        }
        "host-seed" => "`% host-seed: 7`",
        _ => {
            "`% host-server: \"example.org:80\" \"what it sends\"`, and after it, if you like, what it must \
             receive; or `failed \"refused\"` or `late` after the address"
        }
    }
}

impl TestHost {
    /// The host that the lines of a program file describe; `None` if there are none. Otherwise what
    /// is wrong with them, each with its line.
    pub fn of(prog: &Program, src: &str) -> Result<Option<TestHost>, Vec<(usize, String)>> {
        let mut given = Given::default();
        let mut host = TestHost {
            given: Fixed(Arc::default()),
            now: 0,
            rng: 1,
            files: BTreeMap::new(),
            timers: Vec::new(),
            connecting: Vec::new(),
            links: BTreeMap::new(),
            received: Vec::new(),
            ready: VecDeque::new(),
        };
        let (mut wrong, mut first) = (Vec::new(), None);
        for (i, line) in src.lines().enumerate() {
            let said = LINES.iter().find_map(|l| Some((*l, line.strip_prefix(&format!("% {l}:"))?)));
            let Some((kind, text)) = said else { continue };
            first.get_or_insert(i + 1);
            match parts(prog, text).and_then(|parts| host.take_line(&mut given, i + 1, kind, parts)) {
                Ok(()) => {}
                Err(why) if why.is_empty() => {
                    wrong.push((i + 1, format!("`% {kind}:` is written {}", form(kind))));
                }
                Err(why) => wrong.push((i + 1, why)),
            }
        }
        let Some(first) = first else { return Ok(None) };
        if prog.ext_payload(&out_channel()).is_none() || prog.ext_payload(&in_channel()).is_none() {
            wrong.push((
                first,
                "the program does not include the module `host`, so this line has no effect".into(),
            ));
        }
        if !wrong.is_empty() {
            return Err(wrong);
        }
        host.received = vec![None; given.peers.len()];
        host.given = Fixed(Arc::new(given));
        Ok(Some(host))
    }

    /// One line; the error is empty if it does not have its form.
    fn take_line(
        &mut self,
        given: &mut Given,
        line: usize,
        kind: &str,
        parts: Vec<Part>,
    ) -> Result<(), String> {
        use Part::{Text, Word};
        let number = |w: &str| w.replace('_', "").parse::<i64>().map_err(|_| String::new());
        match (kind, &parts[..]) {
            ("host-args", _) => {
                for part in parts {
                    match part {
                        Text(arg) => given.args.push(arg),
                        Word(_) => return Err(String::new()),
                    }
                }
            }
            ("host-clock", [Word(from)]) => self.now = number(from)?.into(),
            ("host-clock", [Word(from), Word(to), Word(until)]) if to == "to" => {
                self.now = number(from)?.into();
                given.until = Some(number(until)?.into());
            }
            ("host-seed", [Word(seed)]) => {
                // As `--seed` does.
                self.rng = seed.parse::<u64>().map_err(|_| String::new())? | 1;
            }
            ("host-env", [Text(name), Text(value)]) => {
                given.env.get_or_insert_default().insert(name.clone(), value.clone());
            }
            ("host-file", [Text(path), Text(text)]) => {
                self.files.insert(plain(path), Ok(text.clone()));
            }
            ("host-file", [Text(path), Word(w), Text(why)]) if w == "failed" => {
                self.files.insert(plain(path), Err(why.clone()));
            }
            ("host-file-after", [Text(path), Text(text)]) => {
                given.after.push((plain(path), Some(text.clone())));
            }
            ("host-file-after", [Text(path), Word(w)]) if w == "none" => {
                given.after.push((plain(path), None));
            }
            ("host-client" | "host-server", [Text(address), rest @ ..]) => {
                let server = kind == "host-server";
                let (sends, receives) = match rest {
                    [Text(sends)] => (Sends::Text(sends.clone()), None),
                    [Text(sends), Text(receives)] => (Sends::Text(sends.clone()), Some(receives.clone())),
                    [Word(w), Text(why)] if server && w == "failed" => (Sends::Failed(why.clone()), None),
                    [Word(w)] if server && w == "late" => (Sends::Late, None),
                    _ => return Err(String::new()),
                };
                Address::parse(address, false)?;
                given.peers.push(Peer { line, server, address: address.clone(), sends, receives });
            }
            _ => return Err(String::new()),
        }
        Ok(())
    }

    /// A value that the program sent on `host_out`.
    pub fn request(&mut self, prog: &Program, value: &Term) {
        let Term::Ctor(req, args) = value else { return };
        match (req.name.as_str(), &args[..]) {
            ("host::hang_up", [number]) => self.hang_up(prog, &number.to_string()),
            ("host::req", [number, Term::Ctor(kind, fields)]) => {
                let number = number.to_string();
                if let Some(reply) = self.serve(prog, &number, kind.name.as_str(), fields) {
                    self.answer(prog, &number, &reply);
                }
            }
            _ => {}
        }
    }

    fn answer(&mut self, prog: &Program, number: &str, reply: &str) {
        self.ready.extend(Host::answer(prog, number, reply));
    }

    /// In so many milliseconds that is due.
    fn at(&mut self, ms: &streamlog_core::Integer, number: &str, kind: Kind) {
        let ms = ms.to_string().parse::<u64>().unwrap_or(0).min(1_000_000_000_000);
        self.timers.push(Timer { due: self.now + i128::from(ms), number: number.into(), kind });
    }

    /// The time limit of a request that waits, if it has one.
    fn limit(&mut self, ms: &streamlog_core::Integer, number: &str) {
        let text = ms.to_string();
        if text != "0" && !text.starts_with('-') {
            self.at(ms, number, Kind::Limit);
        }
    }

    /// The reply to a request, if there is one now.
    fn serve(&mut self, prog: &Program, number: &str, kind: &str, fields: &[Term]) -> Option<String> {
        let given = self.given.0.clone();
        Some(match (kind, fields) {
            ("host::time_now", []) => format!("host::time({})", self.now),
            ("host::timer", [Term::Int(ms)]) => {
                self.at(ms, number, Kind::Fires(None));
                return None;
            }
            ("host::named_timer", [Term::Int(ms), Term::Str(name)]) => {
                self.at(ms, number, Kind::Fires(Some(name.to_string())));
                return None;
            }
            ("host::stop_timer", [Term::Str(name)]) => {
                let named = |t: &Timer| matches!(&t.kind, Kind::Fires(Some(n)) if n.as_str() == &**name);
                let stopped: Vec<Timer> = self.timers.iter().filter(|t| named(t)).cloned().collect();
                self.timers.retain(|t| !named(t));
                for timer in stopped {
                    self.answer(prog, &timer.number, "host::cancelled");
                }
                "host::done".into()
            }
            ("host::draw", [Term::Int(n)]) => match n.to_string().parse::<u64>() {
                Ok(bound) if bound > 0 => format!("host::number({})", draw(&mut self.rng, bound)),
                _ => failed("the bound of a random number is a positive integer"),
            },
            ("host::arguments", []) => strings(&given.args),
            ("host::variable", [Term::Str(name)]) => match &given.env {
                None => failed("not allowed"),
                Some(env) => match env.get(&**name) {
                    Some(value) => format!("host::text({})", quoted(value)),
                    None => "host::unset".into(),
                },
            },
            ("host::read", [Term::Str(path)]) => {
                let path = plain(path);
                match self.files.get(&path) {
                    Some(Ok(text)) => format!("host::text({})", quoted(text)),
                    Some(Err(why)) => failed(why),
                    None if self.names_in(&path).is_some() => failed("a directory"),
                    None => failed("not found"),
                }
            }
            ("host::write" | "host::append", [Term::Str(path), Term::Str(text)]) => {
                let path = plain(path);
                if self.names_in(&path).is_some() {
                    return Some(failed("a directory"));
                }
                // Behind a file there is no place for another.
                if path.match_indices('/').any(|(i, _)| self.files.contains_key(&path[..i])) {
                    return Some(failed("not found"));
                }
                match self.files.entry(path).or_insert_with(|| Ok(String::new())) {
                    Err(why) => failed(why),
                    Ok(there) => {
                        if kind == "host::write" {
                            there.clear();
                        }
                        there.push_str(text);
                        "host::done".into()
                    }
                }
            }
            ("host::list", [Term::Str(path)]) => match self.names_in(&plain(path)) {
                Some(names) => strings(&names),
                None if self.files.contains_key(&plain(path)) => failed("not a directory"),
                None => failed("not found"),
            },
            ("host::open_listener", [Term::Str(address)]) => self.listen(number, address),
            ("host::open_connection", [Term::Str(address), Term::Int(ms)]) => {
                if let Err(why) = Address::parse(address, false) {
                    return Some(failed(&why));
                }
                let Some(peer) = self.next_peer(true, address) else { return Some(failed("refused")) };
                self.received[peer] = Some(String::new());
                match &given.peers[peer].sends {
                    Sends::Text(text) => self.connect(number, peer, text, address),
                    Sends::Failed(why) => failed(why),
                    Sends::Late => {
                        self.connecting.push(number.into());
                        self.limit(ms, number);
                        return None;
                    }
                }
            }
            ("host::of_link", [Term::Int(link), demand, Term::Int(ms)]) => {
                match crate::host::demand_of(demand) {
                    None => failed("no such request"),
                    Some(demand) => {
                        let reply = self.order(number, &link.to_string(), demand);
                        if reply.is_none() {
                            self.limit(ms, number);
                        }
                        return reply;
                    }
                }
            }
            _ => failed("no such request"),
        })
    }

    /// The names in a directory, sorted; `None` if no file lies in it. The directory of the run is
    /// there without one.
    fn names_in(&self, dir: &str) -> Option<Vec<String>> {
        let within = |path: &str| -> Option<String> {
            let rest = match dir {
                "" if path.starts_with('/') => return None,
                "" => path,
                "/" => path.strip_prefix('/')?,
                dir => path.strip_prefix(dir)?.strip_prefix('/')?,
            };
            rest.split('/').next().map(str::to_string)
        };
        let mut names: Vec<String> = self.files.keys().filter_map(|path| within(path)).collect();
        names.sort();
        names.dedup();
        (dir.is_empty() || !names.is_empty()).then_some(names)
    }

    /// The first peer of that kind at the address that has no connection yet.
    fn next_peer(&self, server: bool, address: &str) -> Option<usize> {
        let mut peers = self.given.0.peers.iter().zip(&self.received);
        peers.position(|(p, met)| p.server == server && p.address == address && met.is_none())
    }

    fn connect(&mut self, number: &str, peer: usize, text: &str, address: &str) -> String {
        self.received[peer] = Some(String::new());
        self.links
            .insert(number.into(), Link::Connection { peer, inbox: Inbox::whole(text), finished: false });
        opened(address)
    }

    fn listen(&mut self, number: &str, address: &str) -> String {
        if let Err(why) = Address::parse(address, false) {
            return failed(&why);
        }
        let any_port = address.ends_with(":0");
        let listens = |l: &Link| matches!(l, Link::Listener { address: a, .. } if a == address);
        if !any_port && self.links.values().any(listens) {
            return failed("address in use");
        }
        let shown = match address.strip_suffix(":0") {
            Some(host) => {
                let before = self.links.values().filter(|l| matches!(l, Link::Listener { .. })).count();
                format!("{host}:{}", 49152 + before)
            }
            None => address.to_string(),
        };
        let accepts = Vec::new();
        self.links.insert(number.into(), Link::Listener { address: address.into(), accepts });
        opened(&shown)
    }

    /// What is asked of a link; `None` if the request waits.
    fn order(&mut self, number: &str, link: &str, demand: Demand) -> Option<String> {
        let client = match self.links.get(link) {
            Some(Link::Listener { address, .. }) if demand == Demand::NextPeer => {
                self.next_peer(false, &address.clone())
            }
            _ => None,
        };
        if let Some(peer) = client {
            let given = self.given.0.clone();
            let Sends::Text(text) = &given.peers[peer].sends else { return Some(failed("refused")) };
            return Some(self.connect(number, peer, text, &format!("127.0.0.1:{}", 50001 + peer)));
        }
        Some(match (self.links.get_mut(link), demand) {
            (None, _) => "host::ended".into(),
            (Some(Link::Listener { accepts, .. }), Demand::NextPeer) => {
                accepts.push(number.into());
                return None;
            }
            (Some(Link::Listener { .. }), _) => failed("a listener carries no text"),
            (Some(Link::Connection { .. }), Demand::NextPeer) => failed("a connection accepts no other"),
            // The other side has sent all it sends, so there is an answer.
            (Some(Link::Connection { inbox, .. }), Demand::Receive(want)) => match inbox.receive(want) {
                Some(Got::Text(text)) => format!("host::text({})", quoted(&text)),
                Some(Got::Failed(why)) => failed(&why),
                Some(Got::Ended) | None => "host::ended".into(),
            },
            (Some(Link::Connection { finished: true, .. }), Demand::Send(_)) => failed("connection lost"),
            (Some(Link::Connection { peer, .. }), Demand::Send(text)) => {
                self.received[*peer].get_or_insert_default().push_str(&text);
                "host::done".into()
            }
            (Some(Link::Connection { finished, .. }), Demand::Finish) => {
                *finished = true;
                "host::done".into()
            }
        })
    }

    /// Nobody waits for that request, or holds the link it opened, any more.
    fn hang_up(&mut self, prog: &Program, number: &str) {
        let waits = |t: &Timer| t.number == number && matches!(t.kind, Kind::Fires(_));
        if let Some(at) = self.timers.iter().position(waits) {
            self.timers.remove(at);
            self.answer(prog, number, "host::cancelled");
        }
        if self.forget(number) {
            self.answer(prog, number, "host::cancelled");
        }
        if let Some(Link::Listener { accepts, .. }) = self.links.remove(number) {
            for request in accepts {
                self.timers.retain(|t| t.number != request);
                self.answer(prog, &request, "host::ended");
            }
        }
    }

    /// Takes a request out of those that wait for a connection to a server; whether it was there.
    fn forget(&mut self, number: &str) -> bool {
        let Some(at) = self.connecting.iter().position(|r| r == number) else { return false };
        self.connecting.remove(at);
        self.timers.retain(|t| t.number != number);
        true
    }

    pub fn take_ready(&mut self) -> Option<Term> {
        self.ready.pop_front()
    }

    pub fn not_taken(&mut self, reply: Term) {
        self.ready.push_front(reply);
    }

    pub fn has_ready(&self) -> bool {
        !self.ready.is_empty()
    }

    /// When the next timer is due, if the clock may go so far.
    fn next_due(&self) -> Option<i128> {
        let until = self.given.0.until;
        self.timers.iter().map(|t| t.due).min().filter(|due| until.is_none_or(|until| *due <= until))
    }

    /// Whether the host can still move a waiting run on.
    pub fn busy(&self) -> bool {
        !self.ready.is_empty() || self.next_due().is_some()
    }

    /// Everything waits: the clock goes to the next timer, and what is due then is answered.
    pub fn wait(&mut self, prog: &Program) {
        let Some(due) = self.next_due().filter(|_| self.ready.is_empty()) else { return };
        self.now = due;
        let (fired, kept) = std::mem::take(&mut self.timers).into_iter().partition(|t| t.due <= due);
        self.timers = kept;
        for Timer { number, kind, .. } in Vec::<Timer>::into_iter(fired) {
            match kind {
                Kind::Fires(_) => self.answer(prog, &number, &format!("host::fired({due})")),
                Kind::Limit => {
                    self.connecting.retain(|r| *r != number);
                    for link in self.links.values_mut() {
                        if let Link::Listener { accepts, .. } = link {
                            accepts.retain(|r| *r != number);
                        }
                    }
                    self.answer(prog, &number, "host::late");
                }
            }
        }
    }

    /// What the lines ask of the end of a run and is not so.
    pub fn fault(&self) -> Option<String> {
        for (path, expected) in &self.given.0.after {
            let there = self.files.get(path).and_then(|f| f.as_ref().ok());
            let path = quoted(path);
            match (there, expected) {
                (None, Some(text)) => {
                    return Some(format!("there is no file {path}, not one with {}", quoted(text)));
                }
                (Some(_), None) => return Some(format!("there is a file {path}")),
                (Some(there), Some(text)) if there != text => {
                    return Some(format!("the file {path} holds {}, not {}", quoted(there), quoted(text)));
                }
                _ => {}
            }
        }
        for (peer, received) in self.given.0.peers.iter().zip(&self.received) {
            let who = format!("the {} of line {}", if peer.server { "server" } else { "client" }, peer.line);
            match (received, &peer.receives) {
                (None, _) if peer.server => return Some(format!("nobody has connected to {who}")),
                (None, _) => return Some(format!("nobody has accepted {who}")),
                (Some(got), Some(text)) if got != text => {
                    return Some(format!("{who} has received {}, not {}", quoted(got), quoted(text)));
                }
                _ => {}
            }
        }
        None
    }
}
