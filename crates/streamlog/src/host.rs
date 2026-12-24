//! The host's side of the library module `host` (`lib/host.kl1`; `docs/syntax.md`,
//! *Services of the host*): `run` and `ref run` answer each request a program sends on
//! `host_out` with a reply on `host_in`. The clock, timers, random numbers, the
//! program's arguments, environment variables when `--allow-env` grants them, the files that
//! `--allow-read` and `--allow-write` grant, singly or by their directory, and TCP at the addresses
//! `--allow-listen` and `--allow-connect` grant (`crate::net`). Replies are inputs of the run
//! (§3.2): delivered when the run waits, or as soon as the requester receives with `--inputs eager`.

use crate::arrivals::Arrivals;
use crate::net::{Address, Demand, MAX_CONNECTIONS, Net, Want};
use crate::test_host::TestHost;
use std::collections::VecDeque;
use std::path::{Component, Path, PathBuf};
use std::sync::{Arc, Mutex, MutexGuard, PoisonError};
use std::time::{Duration, Instant, SystemTime, UNIX_EPOCH};
use streamlog_core::{Program, Symbol, Term, quoted};

/// What the command line grants the host: the arguments after `--`, environment
/// variables, the files and directories it may read and write, the addresses it may listen on and
/// connect to, how many connections it may have open, and the seed of the random numbers.
#[derive(Clone, Debug, Default)]
pub struct HostConfig {
    pub args: Vec<String>,
    pub allow_env: bool,
    pub seed: Option<u64>,
    pub read: Vec<Grant>,
    pub write: Vec<Grant>,
    pub listen: Vec<Address>,
    pub connect: Vec<Address>,
    pub max_connections: Option<usize>,
    /// The host of a test in place of this machine: then nothing above counts.
    pub test: Option<Arc<Mutex<TestHost>>>,
}

/// Who answers the requests of a run: this machine, or the host of a test.
pub enum Answers {
    Machine(Box<Host>),
    Test(Arc<Mutex<TestHost>>),
}

fn lock(host: &Mutex<TestHost>) -> MutexGuard<'_, TestHost> {
    host.lock().unwrap_or_else(PoisonError::into_inner)
}

impl Answers {
    /// Who answers a program that includes the module `host`; `None` for any other. `arrivals` is
    /// where the run waits for its environment.
    pub fn of(prog: &Program, config: HostConfig, arrivals: Arc<Arrivals>) -> Option<Answers> {
        match config.test {
            // Made for a program that includes the module (`TestHost::of`).
            Some(test) => Some(Answers::Test(test)),
            None => Host::of(prog, config, arrivals).map(|host| Answers::Machine(Box::new(host))),
        }
    }

    /// Whether this is the host of a test, whose talk with the program is no part of the trace.
    pub fn is_test(&self) -> bool {
        matches!(self, Answers::Test(_))
    }

    /// [`Host::request`].
    pub fn request(&mut self, prog: &Program, value: &Term) -> Option<String> {
        match self {
            Answers::Machine(host) => host.request(prog, value),
            Answers::Test(host) => {
                lock(host).request(prog, value);
                None
            }
        }
    }

    /// [`Host::take_ready`].
    pub fn take_ready(&mut self, prog: &Program) -> Option<Term> {
        match self {
            Answers::Machine(host) => host.take_ready(prog),
            Answers::Test(host) => lock(host).take_ready(),
        }
    }

    /// [`Host::next_due`]; in a test nobody waits for a time.
    pub fn next_due(&self) -> Option<Duration> {
        match self {
            Answers::Machine(host) => host.next_due(),
            Answers::Test(_) => None,
        }
    }

    /// [`Host::busy`].
    pub fn busy(&self) -> bool {
        match self {
            Answers::Machine(host) => host.busy(),
            Answers::Test(host) => lock(host).busy(),
        }
    }

    /// Everything waits. The clock of a test goes on by itself; for this machine's the run has to
    /// wait, and this is `false`.
    pub fn wait(&mut self, prog: &Program) -> bool {
        match self {
            Answers::Machine(_) => false,
            Answers::Test(host) => {
                lock(host).wait(prog);
                true
            }
        }
    }
}

/// What `--allow-read` or `--allow-write` grants, a directory with everything below it or a single
/// file: as given, made absolute, and resolved (symbolic links followed).
#[derive(Clone, Debug)]
pub struct Grant {
    given: PathBuf,
    real: PathBuf,
    file: bool,
}

impl Grant {
    /// The grant of a directory or a file; otherwise why not. The file of a grant to write
    /// (`create`) may not exist yet, but its directory must.
    pub fn of(path: &str, create: bool) -> Result<Grant, String> {
        let given = absolute(Path::new(path));
        let real = match Path::new(path).canonicalize() {
            Ok(real) => real,
            Err(e) if e.kind() == std::io::ErrorKind::NotFound && create => {
                // Neither a link that leads nowhere, nor the name of a directory (`out/`).
                let named = !path.ends_with(['/', std::path::MAIN_SEPARATOR]);
                let (Some(dir), Some(name)) = (given.parent(), given.file_name()) else {
                    return Err(format!("`{path}`: {e}"));
                };
                if !named || std::fs::symlink_metadata(&given).is_ok() {
                    return Err(format!("`{path}`: {e}"));
                }
                let dir = dir.canonicalize().map_err(|e| format!("the directory of `{path}`: {e}"))?;
                return Ok(Grant { real: dir.join(name), given, file: true });
            }
            Err(e) => return Err(format!("`{path}`: {e}")),
        };
        let file = !real.is_dir();
        Ok(Grant { given, real, file })
    }

    /// Whether the grant covers a path: as it is written, or with links followed (`real`).
    fn covers(&self, path: &Path, real: bool) -> bool {
        let within = |granted: &Path| if self.file { path == granted } else { path.starts_with(granted) };
        within(&self.real) || !real && within(&self.given)
    }
}

/// The path made absolute against the working directory, with `.` and `..` taken out as
/// written (no link is followed).
fn absolute(path: &Path) -> PathBuf {
    let joined = if path.is_absolute() {
        path.to_path_buf()
    } else {
        std::env::current_dir().map(|d| d.join(path)).unwrap_or_else(|_| path.to_path_buf())
    };
    let mut out = PathBuf::new();
    for part in joined.components() {
        match part {
            Component::CurDir => {}
            Component::ParentDir => {
                out.pop();
            }
            other => out.push(other),
        }
    }
    out
}

/// A random number less than `bound`, by xorshift64*: enough for the programs' own randomness, and
/// repeatable by its seed.
pub fn draw(state: &mut u64, bound: u64) -> u64 {
    let mut x = *state;
    x ^= x >> 12;
    x ^= x << 25;
    x ^= x >> 27;
    *state = x;
    x.wrapping_mul(0x2545_F491_4F6C_DD1D) % bound
}

/// The reply that carries a list of strings.
pub fn strings(items: &[String]) -> String {
    let items: Vec<String> = items.iter().map(|s| quoted(s)).collect();
    format!("host::strings([{}])", items.join(", "))
}

/// Why an operation on a file failed, as the program sees it; the usual reasons in the same
/// words on every system. Whether the path names a directory or a file is looked at before,
/// since Windows calls writing to a directory a lack of permission. What is left of
/// `NotADirectory` is a path that goes on behind a file, where there is nothing.
fn why(e: &std::io::Error) -> String {
    match e.kind() {
        std::io::ErrorKind::NotFound | std::io::ErrorKind::NotADirectory => "not found".into(),
        std::io::ErrorKind::PermissionDenied => "permission denied".into(),
        std::io::ErrorKind::IsADirectory => "a directory".into(),
        _ => e.to_string(),
    }
}

/// The file `path` names, if it lies inside one of the `grants`, links followed; for a
/// write (`create`), the file may not exist yet, and its directory must. A path outside
/// is refused before anything about it is looked up, so that the reply does not tell
/// whether it exists.
fn granted(path: &str, grants: &[Grant], create: bool) -> Result<PathBuf, String> {
    let inside = |p: &Path, real: bool| grants.iter().any(|g| g.covers(p, real));
    let written = absolute(Path::new(path));
    if !inside(&written, false) {
        return Err("not allowed".into());
    }
    let real = if create {
        let (Some(dir), Some(name)) = (written.parent(), written.file_name()) else {
            return Err("not allowed".into());
        };
        let target = dir.canonicalize().map_err(|e| why(&e))?.join(name);
        // An existing file may be a link: what it leads to must be inside too. A link that
        // leads nowhere would have the write create its target wherever it points, so it
        // is refused.
        match std::fs::symlink_metadata(&target) {
            Ok(meta) if meta.file_type().is_symlink() => {
                target.canonicalize().map_err(|_| "not allowed".to_string())?
            }
            Ok(_) => target.canonicalize().map_err(|e| why(&e))?,
            Err(_) => target,
        }
    } else {
        written.canonicalize().map_err(|e| why(&e))?
    };
    if inside(&real, true) { Ok(real) } else { Err("not allowed".into()) }
}

/// Something that is due at its time: a timer of the program, or the time limit of a request
/// to the network.
struct Timer {
    due: Instant,
    /// The number of the request.
    number: String,
    kind: Kind,
}

enum Kind {
    /// A timer, with its name if it can be cancelled (`host::alarm`).
    Fires(Option<String>),
    Limit,
}

/// The host of one run.
pub struct Host {
    config: HostConfig,
    /// Replies ready to be delivered, oldest first.
    ready: VecDeque<Term>,
    timers: Vec<Timer>,
    net: Net,
    rng: u64,
    seed: u64,
    told_seed: bool,
}

/// The request channel of the module, and its reply channel.
pub fn out_channel() -> Symbol {
    Symbol::new("host_out")
}
pub fn in_channel() -> Symbol {
    Symbol::new("host_in")
}

fn now_ms() -> i128 {
    SystemTime::now().duration_since(UNIX_EPOCH).map(|d| d.as_millis() as i128).unwrap_or(0)
}

impl Host {
    /// The host of a program that includes the module `host`; `None` for any other.
    /// `arrivals` is where the run waits for its environment.
    pub fn of(prog: &Program, config: HostConfig, arrivals: Arc<Arrivals>) -> Option<Host> {
        prog.ext_payload(&out_channel())?;
        prog.ext_payload(&in_channel())?;
        let seed = config.seed.unwrap_or_else(|| {
            let t = SystemTime::now().duration_since(UNIX_EPOCH).map(|d| d.as_nanos()).unwrap_or(1);
            (t as u64) ^ ((t >> 64) as u64) ^ 0x9E37_79B9_7F4A_7C15
        });
        let max = config.max_connections.unwrap_or(MAX_CONNECTIONS);
        let net = Net::new(config.listen.clone(), config.connect.clone(), max, arrivals);
        Some(Host {
            config,
            ready: VecDeque::new(),
            timers: Vec::new(),
            net,
            rng: seed | 1,
            seed,
            told_seed: false,
        })
    }

    /// A reply as a value of `host::answer`, read as a value of the program is.
    pub fn answer(prog: &Program, number: &str, reply: &str) -> Option<Term> {
        let read = |reply: &str| {
            streamlog_syntax::parse_written_value(prog, &format!("host::rep({number}, {reply})"))
        };
        // A reply is never lost: the task that asked would wait for it for ever.
        let failed = |why: String| read(&format!("host::failed({})", quoted(&why)));
        let value =
            read(reply).or_else(|d| failed(format!("the reply is no value of the program: {}", d.msg)));
        debug_assert!(value.is_ok(), "{number}: {reply}");
        value.ok().map(|v| v.strip())
    }

    /// A value the program sent on `host_out`. Returns a diagnostic for the run's standard
    /// error, if there is one to tell (the seed of the random numbers, once).
    pub fn request(&mut self, prog: &Program, value: &Term) -> Option<String> {
        let Term::Ctor(req, args) = value else { return None };
        // Nobody waits for that request, or holds the link it opened, any more: its timer, if it
        // is one that is still pending, is answered now, so that the run does not wait for it.
        if req.name.as_str() == "host::hang_up" && args.len() == 1 {
            let gone = args[0].to_string();
            if let Some(at) =
                self.timers.iter().position(|t| t.number == gone && matches!(t.kind, Kind::Fires(_)))
            {
                self.timers.remove(at);
                self.ready.extend(Host::answer(prog, &gone, "host::cancelled"));
            }
            let replies = self.net.hang_up(&gone);
            self.reply(prog, replies);
            return None;
        }
        if req.name.as_str() != "host::req" || args.len() != 2 {
            return None;
        }
        let number = args[0].to_string();
        let Term::Ctor(kind, fields) = &args[1] else { return None };
        let quote = quoted;
        let mut told = None;
        let reply = match (kind.name.as_str(), fields.as_slice()) {
            ("host::time_now", []) => format!("host::time({})", now_ms()),
            ("host::timer", [Term::Int(ms)]) => {
                let ms = ms.to_string().parse::<u64>().unwrap_or(0);
                self.at(ms, number, Kind::Fires(None));
                return None;
            }
            ("host::named_timer", [Term::Int(ms), Term::Str(name)]) => {
                let ms = ms.to_string().parse::<u64>().unwrap_or(0);
                self.at(ms, number, Kind::Fires(Some(name.to_string())));
                return None;
            }
            // Every pending timer of that name is answered `host::cancelled` now, before the
            // reply to the cancel itself.
            ("host::stop_timer", [Term::Str(name)]) => {
                let (stopped, kept): (Vec<_>, Vec<_>) = std::mem::take(&mut self.timers)
                    .into_iter()
                    .partition(|t| matches!(&t.kind, Kind::Fires(Some(n)) if n.as_str() == name.as_ref()));
                self.timers = kept;
                for t in stopped {
                    self.ready.extend(Host::answer(prog, &t.number, "host::cancelled"));
                }
                "host::done".to_string()
            }
            ("host::draw", [Term::Int(n)]) => match n.to_string().parse::<u64>() {
                Ok(bound) if bound > 0 => {
                    if !self.told_seed {
                        self.told_seed = true;
                        told = Some(format!(
                            "streamlog: random numbers from the seed {} (--seed {} repeats them)\n",
                            self.seed, self.seed
                        ));
                    }
                    format!("host::number({})", draw(&mut self.rng, bound))
                }
                _ => format!("host::failed({})", quote("the bound of a random number is a positive integer")),
            },
            ("host::arguments", []) => strings(&self.config.args),
            ("host::variable", [Term::Str(name)]) if !self.config.allow_env => {
                let _ = name;
                format!("host::failed({})", quote("not allowed"))
            }
            ("host::variable", [Term::Str(name)]) => match std::env::var(name.as_ref()) {
                Ok(v) => format!("host::text({})", quote(&v)),
                Err(std::env::VarError::NotPresent) => "host::unset".to_string(),
                Err(std::env::VarError::NotUnicode(_)) => {
                    format!("host::failed({})", quote("the value is not Unicode"))
                }
            },
            ("host::read", [Term::Str(path)]) => {
                let read = granted(path, &self.config.read, false).and_then(|file| {
                    if file.is_dir() {
                        return Err("a directory".into());
                    }
                    let bytes = std::fs::read(&file).map_err(|e| why(&e))?;
                    String::from_utf8(bytes).map_err(|_| "not UTF-8".to_string())
                });
                match read {
                    Ok(text) => format!("host::text({})", quote(&text)),
                    Err(w) => format!("host::failed({})", quote(&w)),
                }
            }
            ("host::write" | "host::append", [Term::Str(path), Term::Str(text)]) => {
                let append = kind.name.as_str() == "host::append";
                let done = granted(path, &self.config.write, true).and_then(|file| {
                    use std::io::Write;
                    if file.is_dir() {
                        return Err("a directory".into());
                    }
                    let mut f = std::fs::OpenOptions::new()
                        .write(true)
                        .create(true)
                        .append(append)
                        .truncate(!append)
                        .open(&file)
                        .map_err(|e| why(&e))?;
                    f.write_all(text.as_bytes()).map_err(|e| why(&e))
                });
                match done {
                    Ok(()) => "host::done".to_string(),
                    Err(w) => format!("host::failed({})", quote(&w)),
                }
            }
            ("host::list", [Term::Str(path)]) => {
                let listed = granted(path, &self.config.read, false).and_then(|dir| {
                    if dir.is_file() {
                        return Err("not a directory".into());
                    }
                    let mut names: Vec<String> = std::fs::read_dir(&dir)
                        .map_err(|e| why(&e))?
                        .filter_map(|entry| entry.ok()?.file_name().into_string().ok())
                        .collect();
                    names.sort();
                    Ok(names)
                });
                match listed {
                    Ok(names) => strings(&names),
                    Err(w) => format!("host::failed({})", quote(&w)),
                }
            }
            ("host::open_listener", [Term::Str(address)]) => self.net.listen(&number, address),
            ("host::open_connection", [Term::Str(address), Term::Int(ms)]) => {
                let limit = time_limit(ms);
                match self.net.connect(&number, address, limit.map(Duration::from_millis)) {
                    Some(reply) => reply,
                    None => {
                        if let Some(ms) = limit {
                            self.at(ms, number, Kind::Limit);
                        }
                        return None;
                    }
                }
            }
            ("host::of_link", [Term::Int(link), demand, Term::Int(ms)]) => {
                let replies = match demand_of(demand) {
                    Some(demand) => self.net.order(&number, &link.to_string(), demand),
                    None => vec![(number.clone(), format!("host::failed({})", quote("no such request")))],
                };
                if let Some(ms) = time_limit(ms) {
                    if !replies.iter().any(|(n, _)| *n == number) {
                        self.at(ms, number, Kind::Limit);
                    }
                }
                self.reply(prog, replies);
                return None;
            }
            _ => format!("host::failed({})", quote("no such request")),
        };
        if let Some(answer) = Host::answer(prog, &number, &reply) {
            self.ready.push_back(answer);
        }
        told
    }

    /// In so many milliseconds that is due.
    fn at(&mut self, ms: u64, number: String, kind: Kind) {
        // A time beyond what the clock can hold is one that never comes: thirty years will do.
        let after = Duration::from_millis(ms.min(1_000_000_000_000));
        self.timers.push(Timer { due: Instant::now() + after, number, kind });
    }

    /// Replies of the network become ready, and their time limits void.
    fn reply(&mut self, prog: &Program, replies: Vec<(String, String)>) {
        for (number, reply) in replies {
            self.timers.retain(|t| t.number != number);
            self.ready.extend(Host::answer(prog, &number, &reply));
        }
    }

    /// Moves the replies of the timers that are due to the ready ones.
    fn fire_due(&mut self, prog: &Program) {
        let now = Instant::now();
        self.timers.sort_by_key(|t| t.due);
        while self.timers.first().is_some_and(|t| t.due <= now) {
            let Timer { number, kind, .. } = self.timers.remove(0);
            let reply = match kind {
                Kind::Fires(_) => Some(format!("host::fired({})", now_ms())),
                Kind::Limit => self.net.late(&number),
            };
            self.ready.extend(reply.and_then(|reply| Host::answer(prog, &number, &reply)));
        }
    }

    /// The oldest reply that is ready.
    pub fn take_ready(&mut self, prog: &Program) -> Option<Term> {
        // What has come is heard before a time limit is looked at: it came in time.
        let heard = self.net.hear();
        self.reply(prog, heard);
        self.fire_due(prog);
        self.ready.pop_front()
    }

    /// How long until the next timer or time limit is due; `None` if none is pending.
    pub fn next_due(&self) -> Option<Duration> {
        let now = Instant::now();
        self.timers.iter().map(|t| t.due.saturating_duration_since(now)).min()
    }

    /// Whether a reply is ready, a timer is pending, or a request waits for the network.
    pub fn busy(&self) -> bool {
        !self.ready.is_empty() || !self.timers.is_empty() || self.net.busy()
    }
}

/// A time limit as the program gives it: in milliseconds, none if it is not positive.
fn time_limit(ms: &streamlog_core::Integer) -> Option<u64> {
    let ms = ms.to_string();
    if ms.starts_with('-') || ms == "0" { None } else { Some(ms.parse().unwrap_or(u64::MAX)) }
}

/// What the program asks of a link (`host::demand`).
pub fn demand_of(demand: &Term) -> Option<Demand> {
    let Term::Ctor(kind, fields) = demand else { return None };
    match (kind.name.as_str(), fields.as_slice()) {
        ("host::next_peer", []) => Some(Demand::NextPeer),
        ("host::some_text", []) => Some(Demand::Receive(Want::Text)),
        ("host::one_line", []) => Some(Demand::Receive(Want::Line)),
        ("host::put_text", [Term::Str(text)]) => Some(Demand::Send(text.to_string())),
        ("host::end_output", []) => Some(Demand::Finish),
        _ => None,
    }
}
