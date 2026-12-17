//! The host's side of the library module `host` (`lib/host.kl1`; `docs/syntax.md`,
//! *Services of the host*): `run` and `ref run` answer each request a program sends on
//! `host_out` with a reply on `host_in`. The clock, timers, random numbers, the
//! program's arguments, and environment variables when `--allow-env` grants them. Replies
//! are inputs of the run (§3.2): delivered when the run waits, or as soon as the requester
//! receives with `--inputs eager`.

use std::collections::VecDeque;
use std::time::{Duration, Instant, SystemTime, UNIX_EPOCH};
use streamlog_core::{Program, Symbol, Term};

/// What the command line grants the host: the arguments after `--`, environment
/// variables, and the seed of the random numbers.
#[derive(Clone, Debug, Default)]
pub struct HostConfig {
    pub args: Vec<String>,
    pub allow_env: bool,
    pub seed: Option<u64>,
}

/// The host of one run.
pub struct Host {
    config: HostConfig,
    /// Replies ready to be delivered, oldest first.
    ready: VecDeque<Term>,
    /// Timers not yet due: when, and the number of the request.
    timers: Vec<(Instant, String)>,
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
                self.timers.push((Instant::now() + Duration::from_millis(ms), number));
                return None;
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
        self.timers.sort_by_key(|(due, _)| *due);
        while let Some((due, _)) = self.timers.first()
            && *due <= now
        {
            let (_, number) = self.timers.remove(0);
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
        self.timers.iter().map(|(due, _)| due.saturating_duration_since(now)).min()
    }

    /// Whether a reply is ready or a timer is pending.
    pub fn busy(&self) -> bool {
        !self.ready.is_empty() || !self.timers.is_empty()
    }
}
