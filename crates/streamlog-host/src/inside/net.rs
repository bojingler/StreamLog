//! TCP for the module `host` (`lib/host.kl1`; `docs/reference/host-protocol.md`, *TCP*): listeners and
//! connections, with the standard library alone. It has no way to wait for many sockets at
//! once, so every connection has a thread that reads and one that writes, and every listener
//! one that accepts. They bring [`News`] to the run (`super::arrivals`), and nothing here
//! makes the run itself wait for a socket.
//!
//! A link, a listener or a connection, has the number of the request that opened it. What is
//! asked of it is answered in its order, for each of the two directions; the answers are
//! replies as the program reads them. The library's keeper hangs a link up when no task holds
//! it any more ([`Net::hang_up`]).

use super::arrivals::Arrivals;
use std::collections::{BTreeMap, VecDeque};
use std::io::{ErrorKind, Read, Write};
use std::net::{IpAddr, Ipv4Addr, Ipv6Addr, Shutdown, SocketAddr, TcpListener, TcpStream, ToSocketAddrs};
use std::sync::atomic::{AtomicBool, Ordering};
use std::sync::mpsc::{Receiver, Sender, channel};
use std::sync::{Arc, Condvar, Mutex, MutexGuard, PoisonError};
use std::time::{Duration, Instant};
use streamlog_core::quoted;

/// How much of what a peer sends is read before the program asks for it.
const READ_AHEAD: usize = 64 << 10;

/// The longest line, in characters.
const LINE: usize = 65_536;

/// How much is read while a task waits for a line that has no end yet: a line of the
/// greatest length and its end, a character having at most four bytes.
const LINE_BYTES: usize = 4 * LINE + 8;

/// How long the other side of a link that was hung up may take nothing of what is still to be sent,
/// before the rest is given up. Not less: the system says that there is room again only when a good
/// part of its buffer has gone, which takes seconds on a slow line.
const STALLED: Duration = Duration::from_secs(5);
/// How long to wait then for the other side to finish, before the socket is closed regardless.
const LINGER: Duration = Duration::from_secs(1);
/// How much is written to a connection at a time.
const WRITE: usize = 64 << 10;

/// How long the end of a run waits for its connections to close, once all is sent, or once the run was
/// told to end.
const AT_THE_END: Duration = Duration::from_millis(500);

/// The connections open at a time, unless `--max-connections` says otherwise.
pub const MAX_CONNECTIONS: usize = 256;

/// The stack of a connection's threads: they call the system and little else.
const STACK: usize = 128 << 10;

fn lock<T>(m: &Mutex<T>) -> MutexGuard<'_, T> {
    m.lock().unwrap_or_else(PoisonError::into_inner)
}

/// An address as a program or an option writes it: a name or an IP address, an IPv6 one in
/// brackets, and a port.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Address {
    host: String,
    /// `None` is `*`, any port: in a grant only.
    port: Option<u16>,
}

impl Address {
    pub fn parse(text: &str, any_port: bool) -> Result<Address, String> {
        let wrong = || format!("`{text}` is not an address `host:port`");
        let (host, port) = text.rsplit_once(':').ok_or_else(wrong)?;
        let host = match host.strip_prefix('[') {
            Some(rest) => {
                let ip = rest.strip_suffix(']').ok_or_else(wrong)?;
                ip.parse::<Ipv6Addr>().map_err(|_| wrong())?.to_string()
            }
            None => match host.parse::<Ipv4Addr>() {
                Ok(ip) => ip.to_string(),
                Err(_) if host.is_empty() || host.contains([':', '/', '*', ' ', '[', ']']) => {
                    return Err(wrong());
                }
                Err(_) => host.to_ascii_lowercase(),
            },
        };
        let port = match port {
            "*" if any_port => None,
            // `u16::from_str` also reads `+7`.
            p if p.bytes().all(|b| b.is_ascii_digit()) => Some(p.parse().map_err(|_| wrong())?),
            _ => return Err(wrong()),
        };
        Ok(Address { host, port })
    }

    /// What `--allow-listen` or `--allow-connect` grants.
    pub fn grant(text: &str) -> Result<Address, String> {
        Address::parse(text, true)
    }

    fn within(&self, grants: &[Address]) -> bool {
        grants.iter().any(|g| g.host == self.host && (g.port.is_none() || g.port == self.port))
    }

    /// The addresses it stands for; a name is looked up.
    fn resolve(&self) -> Result<Vec<SocketAddr>, String> {
        let port = self.port.unwrap_or(0);
        if let Ok(ip) = self.host.parse::<IpAddr>() {
            return Ok(vec![SocketAddr::new(ip, port)]);
        }
        match (self.host.as_str(), port).to_socket_addrs() {
            Ok(found) => Ok(found.collect()),
            Err(_) => Err("no such host".into()),
        }
    }
}

/// Why an operation on a socket failed, as the program sees it; the usual reasons in the same
/// words on every system.
fn why(e: &std::io::Error) -> String {
    match e.kind() {
        ErrorKind::ConnectionRefused => "refused".into(),
        ErrorKind::AddrInUse => "address in use".into(),
        ErrorKind::AddrNotAvailable => "address not available".into(),
        ErrorKind::PermissionDenied => "permission denied".into(),
        ErrorKind::HostUnreachable | ErrorKind::NetworkUnreachable => "unreachable".into(),
        ErrorKind::ConnectionReset
        | ErrorKind::ConnectionAborted
        | ErrorKind::BrokenPipe
        | ErrorKind::NotConnected => "connection lost".into(),
        _ => e.to_string(),
    }
}

/// The places for connections: one for each that is open, taken before it is accepted.
struct Slots {
    free: Mutex<usize>,
    freed: Condvar,
}

/// A place taken; it is free again when this is dropped, with the last of the connection's
/// threads.
struct Slot(Arc<Slots>);

impl Drop for Slot {
    fn drop(&mut self) {
        *lock(&self.0.free) += 1;
        self.0.freed.notify_all();
    }
}

impl Slots {
    fn take_now(self: &Arc<Slots>) -> Option<Slot> {
        let mut free = lock(&self.free);
        *free = free.checked_sub(1)?;
        Some(Slot(self.clone()))
    }

    /// Waits for a place, until `over`.
    fn take(self: &Arc<Slots>, over: impl Fn() -> bool) -> Option<Slot> {
        let mut free = lock(&self.free);
        while *free == 0 {
            if over() {
                return None;
            }
            let wait = self.freed.wait_timeout(free, Duration::from_millis(100));
            free = wait.unwrap_or_else(PoisonError::into_inner).0;
        }
        *free -= 1;
        Some(Slot(self.clone()))
    }
}

/// What the threads of the network tell the run.
pub struct News(Kind);

enum Kind {
    /// The connection that a request asked for, or why there is none.
    Connected { request: String, result: Result<Arrived, String> },
    /// A connection reached a listener.
    Peer { link: String, result: Result<Arrived, String> },
    /// Something came on a connection, or its other side has finished.
    Readable { link: String },
    /// The system has taken the text of a request, or the end of the output.
    Sent { link: String, request: String, result: Result<(), String> },
}

struct Arrived {
    stream: TcpStream,
    peer: SocketAddr,
    slot: Slot,
}

/// A connection as its threads share it.
struct Conn {
    stream: TcpStream,
    inbox: Mutex<Inbox>,
    changed: Condvar,
    _slot: Slot,
}

/// How the other side's text ended.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
enum End {
    Finished,
    Failed(String),
}

/// What came from the other side and was not yet received.
#[derive(Clone, Debug, Default, PartialEq, Eq, Hash)]
pub struct Inbox {
    bytes: Vec<u8>,
    /// Where the first byte not yet received is.
    at: usize,
    /// Up to where no line end was found, for the line now waited for.
    searched: usize,
    limit: usize,
    /// A task waits for more: the reader tells when it comes.
    wanted: bool,
    end: Option<End>,
    /// What came cannot be received as text: every further receive says why.
    broken: Option<String>,
    /// The link was hung up: what still comes is dropped.
    closing: bool,
    /// The writer has written all, and said so to the other side.
    written: bool,
    /// How many pieces the system has taken from the writer.
    pieces: usize,
}

/// What a receive asks for: what has come, or a whole line.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Want {
    Text,
    Line,
}

/// What a receive gets.
#[derive(Debug, PartialEq, Eq)]
pub enum Got {
    Text(String),
    Ended,
    Failed(String),
}

impl Inbox {
    /// All that a side has to say which has finished: that of a test (`crate::test_host`).
    pub fn whole(text: &str) -> Inbox {
        Inbox { bytes: text.as_bytes().to_vec(), end: Some(End::Finished), ..Inbox::default() }
    }

    fn rest(&self) -> &[u8] {
        &self.bytes[self.at..]
    }

    /// Takes the next `n` bytes and drops `more` after them.
    fn take(&mut self, n: usize, more: usize) -> Vec<u8> {
        let taken = self.bytes[self.at..self.at + n].to_vec();
        self.at += n + more;
        self.searched = 0;
        if self.at == self.bytes.len() {
            self.bytes.clear();
            self.at = 0;
        } else if self.at > self.bytes.len() / 2 {
            self.bytes.drain(..self.at);
            self.at = 0;
        }
        taken
    }

    fn fail(&mut self, why: &str) -> Option<Got> {
        self.broken = Some(why.into());
        self.bytes = Vec::new();
        self.at = 0;
        Some(Got::Failed(why.into()))
    }

    /// The end, once everything was received.
    fn ended(&self) -> Option<Got> {
        self.end.as_ref().map(|end| match end {
            End::Finished => Got::Ended,
            End::Failed(why) => Got::Failed(why.clone()),
        })
    }

    /// What there is for a receive now; `None` if it has to wait.
    pub fn receive(&mut self, want: Want) -> Option<Got> {
        if let Some(why) = &self.broken {
            return Some(Got::Failed(why.clone()));
        }
        if self.rest().is_empty() {
            return self.ended();
        }
        match want {
            Want::Text => {
                let there = self.rest();
                let there = &there[..there.len().min(READ_AHEAD)];
                let whole = match std::str::from_utf8(there) {
                    Ok(_) => there.len(),
                    Err(e) if e.valid_up_to() > 0 => e.valid_up_to(),
                    // The first character is not whole yet, and more may come.
                    Err(e) if e.error_len().is_none() && self.end.is_none() => return None,
                    Err(_) => return self.fail("not UTF-8"),
                };
                let text = self.take(whole, 0);
                String::from_utf8(text).ok().map(Got::Text)
            }
            Want::Line => {
                let there = self.rest();
                let (n, more) = match there[self.searched..].iter().position(|b| *b == b'\n') {
                    Some(i) => {
                        let n = self.searched + i;
                        if n > 0 && there[n - 1] == b'\r' { (n - 1, 2) } else { (n, 1) }
                    }
                    // The last line may have no end.
                    None if self.end.is_some() => (there.len(), 0),
                    None => {
                        let n = there.len();
                        if n >= LINE_BYTES || characters(there) > LINE + 1 {
                            return self.fail("line too long");
                        }
                        self.searched = n;
                        return None;
                    }
                };
                if characters(&there[..n]) > LINE {
                    return self.fail("line too long");
                }
                match String::from_utf8(self.take(n, more)) {
                    Ok(line) => Some(Got::Text(line)),
                    Err(_) => self.fail("not UTF-8"),
                }
            }
        }
    }
}

/// The characters of a text in UTF-8: the bytes that begin one.
fn characters(text: &[u8]) -> usize {
    if text.len() <= LINE { text.len() } else { text.iter().filter(|b| **b & 0xC0 != 0x80).count() }
}

/// What the writer of a connection is to do; it ends when nobody can ask it any more.
enum ToWrite {
    Text(String, Vec<u8>),
    Finish(String),
}

/// A connection as the host sees it.
struct Connection {
    conn: Arc<Conn>,
    receives: VecDeque<(String, Want)>,
    writer: Sender<ToWrite>,
    /// The requests that the writer has not answered.
    sends: Vec<String>,
}

/// A listener as its thread shares it.
struct Listening {
    /// How many connections the thread is still to accept.
    wanted: Mutex<usize>,
    changed: Condvar,
    closing: AtomicBool,
    address: SocketAddr,
}

/// A listener as the host sees it.
struct Listener {
    shared: Arc<Listening>,
    accepts: VecDeque<String>,
    /// How many connections its thread was asked for and has not brought.
    asked: usize,
    /// Connections that came after the request for them had passed its time limit.
    arrived: VecDeque<Arrived>,
}

enum Link {
    Listener(Listener),
    Connection(Connection),
}

/// Links that were hung up and have not closed yet.
#[derive(Default)]
struct Closing {
    count: Mutex<Count>,
    changed: Condvar,
}

/// How many links are being closed, and how many of them have something to send yet.
#[derive(Default)]
struct Count {
    open: usize,
    sending: usize,
}

/// A reply that is ready: the number of its request, and the reply as the program reads it.
pub type Reply = (String, String);

/// The network of one run.
pub struct Net {
    listen: Vec<Address>,
    connect: Vec<Address>,
    slots: Arc<Slots>,
    arrivals: Arc<Arrivals>,
    links: BTreeMap<String, Link>,
    /// The requests for a connection that is not there yet.
    connecting: Vec<String>,
    closing: Arc<Closing>,
}

fn failed(why: &str) -> String {
    format!("host::failed({})", quoted(why))
}

fn opened(address: SocketAddr) -> String {
    format!("host::opened({})", quoted(&address.to_string()))
}

impl Net {
    pub fn new(listen: Vec<Address>, connect: Vec<Address>, max: usize, arrivals: Arc<Arrivals>) -> Net {
        Net {
            listen,
            connect,
            slots: Arc::new(Slots { free: Mutex::new(max), freed: Condvar::new() }),
            arrivals,
            links: BTreeMap::new(),
            connecting: Vec::new(),
            closing: Arc::new(Closing::default()),
        }
    }

    /// Whether a request waits for the network.
    pub fn busy(&self) -> bool {
        !self.connecting.is_empty()
            || self.links.values().any(|link| match link {
                Link::Listener(l) => !l.accepts.is_empty(),
                Link::Connection(c) => !c.receives.is_empty() || !c.sends.is_empty(),
            })
    }

    /// Opens a listener: the reply to that request.
    pub fn listen(&mut self, request: &str, address: &str) -> String {
        match self.open_listener(request, address) {
            Ok(address) => opened(address),
            Err(why) => failed(&why),
        }
    }

    fn open_listener(&mut self, request: &str, address: &str) -> Result<SocketAddr, String> {
        let address = Address::parse(address, false)?;
        if !address.within(&self.listen) {
            return Err("not allowed".into());
        }
        let listener = TcpListener::bind(&address.resolve()?[..]).map_err(|e| why(&e))?;
        let address = listener.local_addr().map_err(|e| why(&e))?;
        let shared = Arc::new(Listening {
            wanted: Mutex::new(0),
            changed: Condvar::new(),
            closing: AtomicBool::new(false),
            address,
        });
        let (l, slots, to, link) =
            (shared.clone(), self.slots.clone(), self.arrivals.clone(), request.to_string());
        spawn(move || accept_all(&listener, &l, &slots, &to, &link))?;
        self.links.insert(
            request.to_string(),
            Link::Listener(Listener { shared, accepts: VecDeque::new(), asked: 0, arrived: VecDeque::new() }),
        );
        Ok(address)
    }

    /// Asks for a connection. The reply comes with the news, unless it can be given now.
    pub fn connect(&mut self, request: &str, address: &str, limit: Option<Duration>) -> Option<String> {
        let begun = (|| {
            let address = Address::parse(address, false)?;
            if !address.within(&self.connect) {
                return Err("not allowed".to_string());
            }
            let slot = self.slots.take_now().ok_or("too many connections")?;
            let (to, request) = (self.arrivals.clone(), request.to_string());
            spawn(move || {
                let result = reach(&address, limit).and_then(|stream| {
                    let peer = stream.peer_addr().map_err(|e| why(&e))?;
                    Ok(Arrived { stream, peer, slot })
                });
                to.tell(News(Kind::Connected { request, result }));
            })
        })();
        match begun {
            Ok(()) => {
                self.connecting.push(request.to_string());
                None
            }
            Err(why) => Some(failed(&why)),
        }
    }

    /// What is asked of a link: the replies that can be given now, which may be of earlier
    /// requests too.
    pub fn order(&mut self, request: &str, link: &str, demand: Demand) -> Vec<Reply> {
        let answer = |reply: String| vec![(request.to_string(), reply)];
        let Some(open) = self.links.get_mut(link) else {
            return answer("host::ended".into());
        };
        match (open, demand) {
            (Link::Listener(l), Demand::NextPeer) => {
                if let Some(arrived) = l.arrived.pop_front() {
                    return answer(self.open(request, arrived));
                }
                l.accepts.push_back(request.to_string());
                if l.accepts.len() > l.asked {
                    l.asked += 1;
                    *lock(&l.shared.wanted) += 1;
                    l.shared.changed.notify_all();
                }
                Vec::new()
            }
            (Link::Connection(c), Demand::Receive(want)) => {
                c.receives.push_back((request.to_string(), want));
                c.serve()
            }
            (Link::Connection(c), Demand::Send(text)) => {
                c.sends.push(request.to_string());
                // The writer lives as long as this side of its channel.
                let _ = c.writer.send(ToWrite::Text(request.to_string(), text.into_bytes()));
                Vec::new()
            }
            (Link::Connection(c), Demand::Finish) => {
                c.sends.push(request.to_string());
                let _ = c.writer.send(ToWrite::Finish(request.to_string()));
                Vec::new()
            }
            (Link::Listener(_), _) => answer(failed("a listener carries no text")),
            (Link::Connection(_), Demand::NextPeer) => answer(failed("a connection accepts no other")),
        }
    }

    /// A connection that is there, as the link that `request` opens: its reply.
    fn open(&mut self, request: &str, arrived: Arrived) -> String {
        let Arrived { stream, peer, slot } = arrived;
        // A request and its answer are short: each goes out at once.
        let _ = stream.set_nodelay(true);
        let conn = Arc::new(Conn {
            stream,
            inbox: Mutex::new(Inbox { limit: READ_AHEAD, ..Inbox::default() }),
            changed: Condvar::new(),
            _slot: slot,
        });
        let (writer, orders) = channel();
        let begun = {
            let (c, to, link) = (conn.clone(), self.arrivals.clone(), request.to_string());
            spawn(move || read_all(&c, &to, &link)).and_then(|()| {
                let (c, to, link) = (conn.clone(), self.arrivals.clone(), request.to_string());
                spawn(move || write_all(&c, &orders, &to, &link))
            })
        };
        if let Err(why) = begun {
            let _ = conn.stream.shutdown(Shutdown::Both);
            return failed(&why);
        }
        self.links.insert(
            request.to_string(),
            Link::Connection(Connection { conn, receives: VecDeque::new(), writer, sends: Vec::new() }),
        );
        opened(peer)
    }

    /// The replies that the news make ready.
    pub fn hear(&mut self) -> Vec<Reply> {
        let mut replies = Vec::new();
        for News(news) in self.arrivals.news() {
            match news {
                Kind::Connected { request, result } => {
                    // A connection that nobody waits for any more is dropped, and so closed.
                    let Some(at) = self.connecting.iter().position(|r| *r == request) else { continue };
                    self.connecting.remove(at);
                    let reply = match result {
                        Ok(arrived) => self.open(&request, arrived),
                        Err(why) if why == LATE => "host::late".into(),
                        Err(why) => failed(&why),
                    };
                    replies.push((request, reply));
                }
                Kind::Peer { link, result } => {
                    let Some(Link::Listener(l)) = self.links.get_mut(&link) else { continue };
                    l.asked = l.asked.saturating_sub(1);
                    match (l.accepts.pop_front(), result) {
                        (Some(request), Ok(arrived)) => {
                            let reply = self.open(&request, arrived);
                            replies.push((request, reply));
                        }
                        (Some(request), Err(why)) => replies.push((request, failed(&why))),
                        (None, Ok(arrived)) => l.arrived.push_back(arrived),
                        (None, Err(_)) => {}
                    }
                }
                Kind::Readable { link } => {
                    if let Some(Link::Connection(c)) = self.links.get_mut(&link) {
                        replies.extend(c.serve());
                    }
                }
                Kind::Sent { link, request, result } => {
                    let Some(Link::Connection(c)) = self.links.get_mut(&link) else { continue };
                    let Some(at) = c.sends.iter().position(|r| *r == request) else { continue };
                    c.sends.remove(at);
                    let reply = result.map_or_else(|why| failed(&why), |()| "host::done".into());
                    replies.push((request, reply));
                }
            }
        }
        replies
    }

    /// The time limit of a request has passed: `host::late`, if it still waits. What it waited
    /// for goes on: a connection that comes is there for the next accept, text for the next
    /// receive, and what is being sent is sent.
    pub fn late(&mut self, request: &str) -> Option<String> {
        self.forget(request).then(|| "host::late".to_string())
    }

    /// Takes a request out of those that wait; whether it was among them.
    fn forget(&mut self, request: &str) -> bool {
        if let Some(at) = self.connecting.iter().position(|r| r == request) {
            self.connecting.remove(at);
            return true;
        }
        self.links.values_mut().any(|link| match link {
            Link::Listener(l) => {
                let at = l.accepts.iter().position(|r| r == request);
                at.map(|at| l.accepts.remove(at)).is_some()
            }
            Link::Connection(c) => {
                if let Some(at) = c.receives.iter().position(|(r, _)| r == request) {
                    c.receives.remove(at);
                    return true;
                }
                let at = c.sends.iter().position(|r| r == request);
                at.map(|at| c.sends.remove(at)).is_some()
            }
        })
    }

    /// Nobody waits for that request, or holds the link it opened, any more. The replies to
    /// what was still asked of the link.
    pub fn hang_up(&mut self, request: &str) -> Vec<Reply> {
        if self.connecting.iter().any(|r| r == request) {
            self.forget(request);
            return vec![(request.to_string(), "host::cancelled".into())];
        }
        let ended = |r: String| (r, "host::ended".to_string());
        match self.links.remove(request) {
            None => Vec::new(),
            Some(Link::Listener(l)) => {
                self.close(move |sent| {
                    sent();
                    l.shared.close();
                });
                l.accepts.into_iter().map(ended).collect()
            }
            Some(Link::Connection(c)) => {
                let Connection { conn, receives, writer, sends } = c;
                lock(&conn.inbox).closing = true;
                conn.changed.notify_all();
                // Without its orders the writer writes what is left, and ends.
                drop(writer);
                self.close(move |sent| conn.close(sent));
                receives.into_iter().map(|(r, _)| r).chain(sends).map(ended).collect()
            }
        }
    }

    /// Closes a link on a thread of its own, since it may take a while. `how` calls what it is given
    /// when nothing is left to send.
    fn close(&self, how: impl FnOnce(&dyn Fn()) + Send + 'static) {
        fn less(closing: &Closing, open: usize, sending: usize) {
            let mut count = lock(&closing.count);
            count.open -= open;
            count.sending -= sending;
            closing.changed.notify_all();
        }
        {
            let mut count = lock(&self.closing.count);
            count.open += 1;
            count.sending += 1;
        }
        let closing = self.closing.clone();
        let started = spawn(move || {
            how(&|| less(&closing, 0, 1));
            less(&closing, 1, 0);
        });
        if started.is_err() {
            // No thread to be had: the end of the process closes what is left.
            less(&self.closing, 1, 1);
        }
    }
}

/// The end of a run: every link is hung up, and what was sent still arrives. A run that was told to end
/// does not wait for that.
impl Drop for Net {
    fn drop(&mut self) {
        for link in self.links.keys().cloned().collect::<Vec<_>>() {
            self.hang_up(&link);
        }
        let mut until = Instant::now() + AT_THE_END;
        let mut count = lock(&self.closing.count);
        while count.open > 0 {
            if count.sending > 0 && streamlog_signal::asked().is_none() {
                until = Instant::now() + AT_THE_END;
            }
            let left = until.saturating_duration_since(Instant::now());
            if left.is_zero() {
                return;
            }
            // Not the whole time at once: a signal wakes nobody here.
            let wait = self.closing.changed.wait_timeout(count, left.min(AT_THE_END / 5));
            count = wait.unwrap_or_else(PoisonError::into_inner).0;
        }
    }
}

/// What a program asks of a link.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Demand {
    NextPeer,
    Receive(Want),
    Send(String),
    Finish,
}

impl Connection {
    /// Answers the receives that what has come can answer, the oldest first.
    fn serve(&mut self) -> Vec<Reply> {
        let mut replies = Vec::new();
        let mut inbox = lock(&self.conn.inbox);
        while let Some((_, want)) = self.receives.front() {
            let Some(got) = inbox.receive(*want) else { break };
            let reply = match got {
                Got::Text(text) => format!("host::text({})", quoted(&text)),
                Got::Ended => "host::ended".into(),
                Got::Failed(why) => failed(&why),
            };
            if let Some((request, _)) = self.receives.pop_front() {
                replies.push((request, reply));
            }
        }
        inbox.wanted = !self.receives.is_empty();
        let line = matches!(self.receives.front(), Some((_, Want::Line)));
        inbox.limit = if line { LINE_BYTES } else { READ_AHEAD };
        drop(inbox);
        self.conn.changed.notify_all();
        replies
    }
}

fn spawn(body: impl FnOnce() + Send + 'static) -> Result<(), String> {
    std::thread::Builder::new()
        .stack_size(STACK)
        .spawn(body)
        .map(|_| ())
        .map_err(|e| format!("no thread for it: {e}"))
}

/// What [`reach`] says when the time limit has passed; not a reason of the system.
const LATE: &str = "late";

/// Connects to the first address that answers, within the limit.
fn reach(address: &Address, limit: Option<Duration>) -> Result<TcpStream, String> {
    let until = limit.map(|d| Instant::now() + d);
    let mut last = "no such host".to_string();
    for a in address.resolve()? {
        let connected = match until {
            None => TcpStream::connect(a),
            Some(until) => match until.saturating_duration_since(Instant::now()) {
                d if d.is_zero() => return Err(LATE.into()),
                d => TcpStream::connect_timeout(&a, d),
            },
        };
        match connected {
            Ok(stream) => return Ok(stream),
            Err(e) if e.kind() == ErrorKind::TimedOut && until.is_some_and(|u| Instant::now() >= u) => {
                return Err(LATE.into());
            }
            Err(e) => last = why(&e),
        }
    }
    Err(last)
}

/// The thread of a listener: it accepts as many connections as the program asked for, each
/// once there is a place for it. The others wait in the system's queue.
fn accept_all(listener: &TcpListener, l: &Listening, slots: &Arc<Slots>, to: &Arrivals, link: &str) {
    let closing = || l.closing.load(Ordering::SeqCst);
    loop {
        {
            let mut wanted = lock(&l.wanted);
            while *wanted == 0 && !closing() {
                wanted = l.changed.wait(wanted).unwrap_or_else(PoisonError::into_inner);
            }
        }
        let Some(slot) = slots.take(closing) else { return };
        let accepted = listener.accept();
        if closing() {
            return;
        }
        let result = match accepted {
            Ok((stream, peer)) => Ok(Arrived { stream, peer, slot }),
            // The peer has given up while it waited, or the process has as many files open as
            // it may (EMFILE, ENFILE; WSAEMFILE): neither concerns the program.
            Err(e) if matches!(e.kind(), ErrorKind::ConnectionAborted | ErrorKind::Interrupted) => continue,
            Err(e) if matches!(e.raw_os_error(), Some(23 | 24 | 10024)) => {
                drop(slot);
                std::thread::sleep(Duration::from_millis(100));
                continue;
            }
            Err(e) => {
                std::thread::sleep(Duration::from_millis(100));
                Err(why(&e))
            }
        };
        *lock(&l.wanted) -= 1;
        to.tell(News(Kind::Peer { link: link.to_string(), result }));
    }
}

impl Listening {
    /// Ends the listener's thread, and with it the listener. An accept cannot be interrupted
    /// with the standard library, so a connection of our own ends it.
    fn close(&self) {
        {
            let _wanted = lock(&self.wanted);
            self.closing.store(true, Ordering::SeqCst);
        }
        self.changed.notify_all();
        let mut to = self.address;
        match to.ip() {
            IpAddr::V4(ip) if ip.is_unspecified() => to.set_ip(Ipv4Addr::LOCALHOST.into()),
            IpAddr::V6(ip) if ip.is_unspecified() => to.set_ip(Ipv6Addr::LOCALHOST.into()),
            _ => {}
        }
        let _ = TcpStream::connect_timeout(&to, LINGER);
    }
}

/// The thread that reads a connection, never further ahead than its inbox allows.
fn read_all(conn: &Conn, to: &Arrivals, link: &str) {
    let mut buffer = vec![0; 16 << 10];
    loop {
        {
            let mut inbox = lock(&conn.inbox);
            while inbox.rest().len() >= inbox.limit && !inbox.closing {
                inbox = conn.changed.wait(inbox).unwrap_or_else(PoisonError::into_inner);
            }
        }
        let end = match (&conn.stream).read(&mut buffer) {
            Ok(0) => Some(End::Finished),
            Ok(n) => {
                let mut inbox = lock(&conn.inbox);
                if !inbox.closing {
                    inbox.bytes.extend_from_slice(&buffer[..n]);
                }
                None
            }
            Err(e) if e.kind() == ErrorKind::Interrupted => continue,
            Err(e) => Some(End::Failed(why(&e))),
        };
        let over = end.is_some();
        let wanted = {
            let mut inbox = lock(&conn.inbox);
            inbox.end = end;
            std::mem::take(&mut inbox.wanted)
        };
        if wanted {
            to.tell(News(Kind::Readable { link: link.to_string() }));
        }
        if over {
            conn.changed.notify_all();
            return;
        }
    }
}

/// The thread that writes to a connection. When nobody can ask it for more, it tells the
/// other side that nothing more comes. What an order after a finish gets does not depend on the
/// system, nor on whether the other side has finished meanwhile: another finish has nothing to
/// do, and a text cannot be sent any more.
fn write_all(conn: &Conn, orders: &Receiver<ToWrite>, to: &Arrivals, link: &str) {
    let mut broken: Option<String> = None;
    let mut finished = false;
    for order in orders {
        let (request, done) = match order {
            ToWrite::Text(request, _) if finished => (request, Err(ErrorKind::BrokenPipe.into())),
            ToWrite::Finish(request) if finished => (request, Ok(())),
            // In pieces, since Windows takes a single write whole, however large it is and
            // though nobody reads: a send would be done at once, and all of the text in the
            // system's memory.
            ToWrite::Text(request, text) => {
                let write = |piece: &[u8]| {
                    (&conn.stream).write_all(piece)?;
                    lock(&conn.inbox).pieces += 1;
                    conn.changed.notify_all();
                    Ok(())
                };
                (request, text.chunks(WRITE).try_for_each(write))
            }
            ToWrite::Finish(request) => {
                let done = conn.stream.shutdown(Shutdown::Write);
                finished = done.is_ok();
                (request, done)
            }
        };
        let done = done.map_err(|e| why(&e));
        // What failed once fails from then on.
        if broken.is_none() && !finished {
            broken = done.clone().err();
        }
        let result = broken.clone().map_or(done, Err);
        to.tell(News(Kind::Sent { link: link.to_string(), request, result }));
    }
    let _ = conn.stream.shutdown(Shutdown::Write);
    lock(&conn.inbox).written = true;
    conn.changed.notify_all();
}

impl Conn {
    /// Closes a connection that was hung up: once what was to be sent is sent (it calls `sent`), or
    /// the other side has taken nothing of it for a while, and once the other side has finished as
    /// well, or has had time to. A socket closed while text from the other side is unread would lose
    /// what was sent last.
    fn close(&self, sent: &dyn Fn()) {
        // Waits until `done`, and starts over with every piece that the other side takes.
        let wait = |limit: Duration, done: fn(&Inbox) -> bool| {
            let mut inbox = lock(&self.inbox);
            let (mut until, mut pieces) = (Instant::now() + limit, inbox.pieces);
            while !done(&inbox) {
                if inbox.pieces != pieces {
                    (until, pieces) = (Instant::now() + limit, inbox.pieces);
                }
                let left = until.saturating_duration_since(Instant::now());
                if left.is_zero() {
                    break;
                }
                let wait = self.changed.wait_timeout(inbox, left);
                inbox = wait.unwrap_or_else(PoisonError::into_inner).0;
            }
        };
        wait(STALLED, |i| i.written);
        sent();
        wait(LINGER, |i| i.end.is_some());
        let _ = self.stream.shutdown(Shutdown::Both);
        // The place of the connection is free, and its socket closed, when both threads have
        // ended. They do so now, on Windows with some help.
        let until = Instant::now() + 10 * LINGER;
        let mut inbox = lock(&self.inbox);
        while !(inbox.written && inbox.end.is_some()) && Instant::now() < until {
            streamlog_signal::unblock(&self.stream);
            let wait = self.changed.wait_timeout(inbox, Duration::from_millis(20));
            inbox = wait.unwrap_or_else(PoisonError::into_inner).0;
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn inbox(bytes: &[u8]) -> Inbox {
        Inbox { bytes: bytes.to_vec(), limit: READ_AHEAD, ..Inbox::default() }
    }

    fn text(s: &str) -> Option<Got> {
        Some(Got::Text(s.into()))
    }

    #[test]
    fn a_character_split_between_two_pieces_is_held_back() {
        let mut i = inbox(b"a\xe2\x82");
        assert_eq!(i.receive(Want::Text), text("a"));
        assert_eq!(i.receive(Want::Text), None);
        i.bytes.extend_from_slice(b"\xacb");
        assert_eq!(i.receive(Want::Text), text("€b"));
        assert_eq!(i.receive(Want::Text), None);
        i.end = Some(End::Finished);
        assert_eq!(i.receive(Want::Text), Some(Got::Ended));
        // Half a character at the end is none.
        let mut i = inbox(b"a\xe2\x82");
        i.end = Some(End::Finished);
        assert_eq!(i.receive(Want::Text), text("a"));
        assert_eq!(i.receive(Want::Text), Some(Got::Failed("not UTF-8".into())));
        assert_eq!(i.receive(Want::Line), Some(Got::Failed("not UTF-8".into())));
    }

    #[test]
    fn lines_come_whole_and_without_their_ends() {
        let mut i = inbox(b"one\r\ntwo\n\nth");
        assert_eq!(i.receive(Want::Line), text("one"));
        assert_eq!(i.receive(Want::Line), text("two"));
        assert_eq!(i.receive(Want::Line), text(""));
        assert_eq!(i.receive(Want::Line), None);
        i.bytes.extend_from_slice("r\u{e9}e".as_bytes());
        assert_eq!(i.receive(Want::Line), None);
        i.bytes.extend_from_slice(b"\nrest");
        assert_eq!(i.receive(Want::Line), text("thr\u{e9}e"));
        i.end = Some(End::Failed("connection lost".into()));
        assert_eq!(i.receive(Want::Line), text("rest"));
        assert_eq!(i.receive(Want::Line), Some(Got::Failed("connection lost".into())));
        // What a line left over is there for a receive of text.
        let mut i = inbox(b"a\nbc");
        assert_eq!(i.receive(Want::Line), text("a"));
        assert_eq!(i.receive(Want::Text), text("bc"));
    }

    /// The limit counts characters: a line of the greatest length passes whatever its
    /// characters take, in one piece or in many, and one character more does not.
    #[test]
    fn a_line_has_a_greatest_length() {
        for c in ["a", "\u{1f600}"] {
            for end in ["\n", "\r\n"] {
                let longest = c.repeat(LINE);
                let mut i = inbox(format!("{longest}{end}").as_bytes());
                assert_eq!(i.receive(Want::Line), text(&longest));
                let mut i = inbox(longest.as_bytes());
                assert_eq!(i.receive(Want::Line), None);
                i.bytes.extend_from_slice(end.as_bytes());
                assert_eq!(i.receive(Want::Line), text(&longest));
                let mut i = inbox(format!("{longest}{c}{end}").as_bytes());
                assert_eq!(i.receive(Want::Line), Some(Got::Failed("line too long".into())));
                let mut i = inbox(format!("{longest}{c}{c}").as_bytes());
                assert_eq!(i.receive(Want::Line), Some(Got::Failed("line too long".into())));
            }
        }
        const { assert!(LINE_BYTES > 4 * LINE + 2) };
    }

    #[test]
    fn addresses_are_read_and_granted() {
        let grant = |g: &str, a: &str| {
            Address::parse(a, false).is_ok_and(|a| a.within(&[Address::grant(g).unwrap()]))
        };
        assert!(grant("127.0.0.1:7000", "127.0.0.1:7000"));
        assert!(!grant("127.0.0.1:7000", "127.0.0.1:7001"));
        assert!(grant("127.0.0.1:*", "127.0.0.1:7001"));
        assert!(!grant("127.0.0.1:*", "0.0.0.0:7001"));
        // A name is granted as a name: what it stands for is looked up when it is used.
        assert!(!grant("localhost:7000", "127.0.0.1:7000"));
        assert!(grant("Example.org:443", "example.ORG:443"));
        assert!(grant("[::1]:7000", "[0:0:0:0:0:0:0:1]:7000"));
        for wrong in [
            "",
            "7000",
            ":7000",
            "a:",
            "a:b",
            "a:70000",
            "a:+7",
            "::1:7000",
            "[a]:1",
            "a b:1",
            "*:1",
            "http://a:1",
        ] {
            assert!(Address::parse(wrong, true).is_err(), "{wrong}");
        }
        assert!(Address::parse("a:*", false).is_err());
    }
}
