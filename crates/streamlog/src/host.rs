//! The host's side of the library module `host` (`lib/host.kl1`; `docs/syntax.md`,
//! *Services of the host*): `run` and `ref run` answer each request a program sends on
//! `host_out` with a reply on `host_in`. The clock, timers, random numbers, the
//! program's arguments, environment variables when `--allow-env` grants them, and files
//! in the directories `--allow-read` and `--allow-write` grant. Replies
//! are inputs of the run (§3.2): delivered when the run waits, or as soon as the requester
//! receives with `--inputs eager`.

use std::collections::VecDeque;
use std::path::{Component, Path, PathBuf};
use std::time::{Duration, Instant, SystemTime, UNIX_EPOCH};
use streamlog_core::{Program, Symbol, Term};

/// What the command line grants the host: the arguments after `--`, environment
/// variables, the directories it may read and write, and the seed of the random numbers.
#[derive(Clone, Debug, Default)]
pub struct HostConfig {
    pub args: Vec<String>,
    pub allow_env: bool,
    pub seed: Option<u64>,
    pub read: Vec<Grant>,
    pub write: Vec<Grant>,
}

/// A directory granted by `--allow-read` or `--allow-write`: as given, made absolute, and
/// resolved (symbolic links followed).
#[derive(Clone, Debug)]
pub struct Grant {
    given: PathBuf,
    real: PathBuf,
}

impl Grant {
    /// The grant of a directory that exists; otherwise why not.
    pub fn of(dir: &str) -> Result<Grant, String> {
        let real = Path::new(dir).canonicalize().map_err(|e| format!("`{dir}`: {e}"))?;
        if !real.is_dir() {
            return Err(format!("`{dir}` is not a directory"));
        }
        Ok(Grant { given: absolute(Path::new(dir)), real })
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

/// Why an operation on a file failed, as the program sees it.
fn why(e: &std::io::Error) -> String {
    match e.kind() {
        std::io::ErrorKind::NotFound => "not found".into(),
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
    let inside = |p: &Path, real: bool| {
        grants.iter().any(|g| p.starts_with(if real { &g.real } else { &g.given }) || p.starts_with(&g.real))
    };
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

/// The host of one run.
pub struct Host {
    config: HostConfig,
    /// Replies ready to be delivered, oldest first.
    ready: VecDeque<Term>,
    /// Timers not yet due: when, the number of the request, and the name of a timer that
    /// can be cancelled (`host::alarm`).
    timers: Vec<(Instant, String, Option<String>)>,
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
    pub fn of(prog: &Program, config: HostConfig) -> Option<Host> {
        prog.ext_payload(&out_channel())?;
        prog.ext_payload(&in_channel())?;
        let seed = config.seed.unwrap_or_else(|| {
            let t = SystemTime::now().duration_since(UNIX_EPOCH).map(|d| d.as_nanos()).unwrap_or(1);
            (t as u64) ^ ((t >> 64) as u64) ^ 0x9E37_79B9_7F4A_7C15
        });
        Some(Host {
            config,
            ready: VecDeque::new(),
            timers: Vec::new(),
            rng: seed | 1,
            seed,
            told_seed: false,
        })
    }

    /// A reply as a value of `host::answer`, read as a value of the program is.
    fn answer(prog: &Program, number: &str, reply: &str) -> Option<Term> {
        streamlog_syntax::parse_written_value(prog, &format!("host::rep({number}, {reply})"))
            .ok()
            .map(|v| v.strip())
    }

    fn draw(&mut self, bound: u64) -> u64 {
        // xorshift64*: enough for the programs' own randomness, and repeatable by its seed.
        let mut x = self.rng;
        x ^= x >> 12;
        x ^= x << 25;
        x ^= x >> 27;
        self.rng = x;
        x.wrapping_mul(0x2545_F491_4F6C_DD1D) % bound
    }

    /// A value the program sent on `host_out`. Returns a diagnostic for the run's standard
    /// error, if there is one to tell (the seed of the random numbers, once).
    pub fn request(&mut self, prog: &Program, value: &Term) -> Option<String> {
        let Term::Ctor(req, args) = value else { return None };
        // Nobody waits for that request any more: its timer, if it is one that is still
        // pending, is answered now, so that the run does not wait for it.
        if req.name.as_str() == "host::hang_up" && args.len() == 1 {
            let gone = args[0].to_string();
            if let Some(at) = self.timers.iter().position(|(_, n, _)| *n == gone) {
                self.timers.remove(at);
                self.ready.extend(Host::answer(prog, &gone, "host::cancelled"));
            }
            return None;
        }
        if req.name.as_str() != "host::req" || args.len() != 2 {
            return None;
        }
        let number = args[0].to_string();
        let Term::Ctor(kind, fields) = &args[1] else { return None };
        let quote = |s: &str| Term::Str(s.into()).to_string();
        let mut told = None;
        let reply = match (kind.name.as_str(), fields.as_slice()) {
            ("host::time_now", []) => format!("host::time({})", now_ms()),
            ("host::timer", [Term::Int(ms)]) => {
                let ms = ms.to_string().parse::<u64>().unwrap_or(0);
                self.timers.push((Instant::now() + Duration::from_millis(ms), number, None));
                return None;
            }
            ("host::named_timer", [Term::Int(ms), Term::Str(name)]) => {
                let ms = ms.to_string().parse::<u64>().unwrap_or(0);
                self.timers.push((
                    Instant::now() + Duration::from_millis(ms),
                    number,
                    Some(name.to_string()),
                ));
                return None;
            }
            // Every pending timer of that name is answered `host::cancelled` now, before the
            // reply to the cancel itself.
            ("host::stop_timer", [Term::Str(name)]) => {
                let (stopped, kept): (Vec<_>, Vec<_>) = std::mem::take(&mut self.timers)
                    .into_iter()
                    .partition(|(_, _, n)| n.as_deref() == Some(name.as_ref()));
                self.timers = kept;
                for (_, n, _) in stopped {
                    if let Some(answer) = Host::answer(prog, &n, "host::cancelled") {
                        self.ready.push_back(answer);
                    }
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
                    format!("host::number({})", self.draw(bound))
                }
                _ => format!("host::failed({})", quote("the bound of a random number is a positive integer")),
            },
            ("host::arguments", []) => {
                let mut list = String::from("nil");
                for a in self.config.args.iter().rev() {
                    list = format!("cons({}, {list})", quote(a));
                }
                format!("host::strings({list})")
            }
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
                    let mut names: Vec<String> = std::fs::read_dir(&dir)
                        .map_err(|e| why(&e))?
                        .filter_map(|entry| entry.ok()?.file_name().into_string().ok())
                        .collect();
                    names.sort();
                    Ok(names)
                });
                match listed {
                    Ok(names) => {
                        let mut list = String::from("nil");
                        for n in names.iter().rev() {
                            list = format!("cons({}, {list})", quote(n));
                        }
                        format!("host::strings({list})")
                    }
                    Err(w) => format!("host::failed({})", quote(&w)),
                }
            }
            _ => format!("host::failed({})", quote("no such request")),
        };
        if let Some(answer) = Host::answer(prog, &number, &reply) {
            self.ready.push_back(answer);
        }
        told
    }

    /// Moves the replies of the timers that are due to the ready ones.
    pub fn fire_due(&mut self, prog: &Program) {
        let now = Instant::now();
        self.timers.sort_by_key(|(due, _, _)| *due);
        while let Some((due, _, _)) = self.timers.first()
            && *due <= now
        {
            let (_, number, _) = self.timers.remove(0);
            if let Some(answer) = Host::answer(prog, &number, &format!("host::fired({})", now_ms())) {
                self.ready.push_back(answer);
            }
        }
    }

    /// The oldest reply that is ready.
    pub fn take_ready(&mut self, prog: &Program) -> Option<Term> {
        self.fire_due(prog);
        self.ready.pop_front()
    }

    /// How long until the next timer is due; `None` if no timer is pending.
    pub fn next_due(&self) -> Option<Duration> {
        let now = Instant::now();
        self.timers.iter().map(|(due, _, _)| due.saturating_duration_since(now)).min()
    }

    /// Whether a reply is ready or a timer is pending.
    pub fn busy(&self) -> bool {
        !self.ready.is_empty() || !self.timers.is_empty()
    }
}
