use crate::inside::net::Address;
use crate::inside::server::{Grant, HostConfig};
use crate::{Error, Program, Run};
use std::sync::Arc;
use streamlog_pim::{Config, Hook};

/// How a program is run. Every setting that is not given is the default of `streamlog run`, and none of them
/// changes what a program means.
///
/// ```
/// use streamlog_host::{Options, Services};
///
/// let options = Options::new().workers(8).max_tasks(100_000).serve(Services::none().clock());
/// ```
#[derive(Clone, Debug)]
pub struct Options {
    pub(crate) config: Config,
    pub(crate) device: Option<String>,
    pub(crate) services: Services,
    pub(crate) eager: bool,
}

impl Default for Options {
    fn default() -> Options {
        Options::new()
    }
}

impl Options {
    /// The defaults.
    pub fn new() -> Options {
        // A program that writes faster than its host reads waits at its outputs rather than filling memory.
        let config = Config { max_pending: Some(1 << 16), ..Config::default() };
        Options { config, device: None, services: Services::none(), eager: false }
    }

    /// The threads that work, at most; each is started when there is work for it. Default: one for each
    /// processor.
    pub fn workers(mut self, threads: usize) -> Options {
        self.config.workers = threads.max(1);
        self
    }

    /// The device that computes bulk queries (`tabled all`, `@gpu all`): `cores`, the default, or another name that
    /// `streamlog devices` lists. One that is not there is refused at the start; one that fails later is made up
    /// for on the CPU, with an [`Event::Note`](crate::Event::Note) if it was named here.
    pub fn device(mut self, name: impl Into<String>) -> Options {
        self.device = Some(name.into());
        self
    }

    /// The tasks that may exist at one time; one more ends the run with [`Stop::Limit`](crate::Stop::Limit).
    /// Default: 1,000,000.
    pub fn max_tasks(mut self, tasks: usize) -> Options {
        self.config.max_tasks = tasks;
        self
    }

    /// The events that may wait for the host: while there are more, a task that sends to the host waits.
    /// Default: 65,536.
    pub fn max_pending(mut self, events: usize) -> Options {
        self.config.max_pending = Some(events);
        self
    }

    /// The run pauses with [`Event::Paused`](crate::Event::Paused) after so many steps, and goes on for as many more as
    /// [`Run::resume`] gives. Default: no limit. A step is a transition of a task or a step of a search; how many
    /// a program takes may change with every version.
    pub fn budget(mut self, steps: u64) -> Options {
        self.config.budget = Some(steps);
        self
    }

    /// Shows the whole trace of the run as events: what comes in as well ([`Event::Input`](crate::Event::Input)), and
    /// what the program exchanges with [`Services`] on `host_out` and `host_in`. Default: `false`.
    pub fn trace(mut self, all: bool) -> Options {
        self.config.show_inputs = all;
        self
    }

    /// The program gets the replies of [`Services`] as soon as it asks for them, not only when nothing else moves.
    /// A program that never rests needs this for its timers and connections; without it, a run is easier to
    /// repeat. Default: `false`, as `streamlog run` without `--inputs eager`.
    pub fn eager(mut self, eager: bool) -> Options {
        self.eager = eager;
        self
    }

    /// What a program that includes the library module `host` gets from this machine. Default: nothing.
    pub fn serve(mut self, services: Services) -> Options {
        self.services = services;
        self
    }

    /// A function that the run calls when there is something to read, for a host that waits in a loop of its own, an
    /// asynchronous one for example. When it was called, call [`Run::next`] with no time to wait until it gives
    /// `None`; it is called again for what comes after. It may be called when there is nothing.
    ///
    /// It runs on a thread of the run, the first time perhaps before [`Program::start`] has returned, and must be quick: it
    /// wakes whoever reads, and neither waits nor uses the [`Run`] itself.
    pub fn on_event(mut self, tell: impl Fn() + Send + Sync + 'static) -> Options {
        self.config.on_event = Some(Hook(Arc::new(tell)));
        self
    }
}

impl Program {
    /// Starts a run with these options; [`Run`] says how to go on. A program can be run as often as you like, also at
    /// the same time.
    pub fn start(&self, options: Options) -> Result<Run, Error> {
        Run::start(self, options)
    }
}

/// What a program that includes the library module `host` gets from this machine.
///
/// Everything is denied until it is granted by name. A program that asks for what it was not granted gets the
/// answer `host::failed("not allowed")`; where the library has no room for that answer, as in `host::now`, the task
/// that asked fails. A program that does not include the module asks for nothing.
///
/// The requests are served inside [`Run::next`], on the thread that calls it.
///
/// ```
/// use streamlog_host::Services;
///
/// let services = Services::none().clock().read("data/").connect("example.org:443");
/// ```
#[derive(Clone, Debug, Default)]
pub struct Services {
    config: HostConfig,
    read: Vec<String>,
    write: Vec<String>,
    listen: Vec<String>,
    connect: Vec<String>,
}

impl Services {
    /// Nothing.
    pub fn none() -> Services {
        Services::default()
    }

    /// The time, and timers.
    pub fn clock(mut self) -> Services {
        self.config.clock = true;
        self
    }

    /// Random numbers, from another seed in every run. They are not for secrets.
    pub fn random(mut self) -> Services {
        self.config.random = true;
        self
    }

    /// Random numbers from this seed: the same ones in every run.
    pub fn seed(mut self, seed: u64) -> Services {
        self.config.random = true;
        self.config.seed = Some(seed);
        self
    }

    /// The arguments that the program sees (`host::args`). Without them it sees an empty list.
    pub fn arguments<T: Into<String>>(mut self, arguments: impl IntoIterator<Item = T>) -> Services {
        self.config.args = arguments.into_iter().map(Into::into).collect();
        self
    }

    /// The environment variables of this process, all of them.
    pub fn environment(mut self) -> Services {
        self.config.allow_env = true;
        self
    }

    /// Reading this file, or everything in this directory and below. It must exist when the run starts.
    pub fn read(mut self, path: impl Into<String>) -> Services {
        self.read.push(path.into());
        self
    }

    /// Writing this file, or everything in this directory and below. The directory must exist when the run starts.
    pub fn write(mut self, path: impl Into<String>) -> Services {
        self.write.push(path.into());
        self
    }

    /// Listening on this address, `"127.0.0.1:7000"`; the port may be `*`, for any.
    pub fn listen(mut self, address: impl Into<String>) -> Services {
        self.listen.push(address.into());
        self
    }

    /// Connecting to this address, `"example.org:443"`; the port may be `*`, for any.
    pub fn connect(mut self, address: impl Into<String>) -> Services {
        self.connect.push(address.into());
        self
    }

    /// The connections that may be open at one time. Default: 256.
    pub fn max_connections(mut self, connections: usize) -> Services {
        self.config.max_connections = Some(connections);
        self
    }

    /// The grants, each looked at.
    pub(crate) fn granted(&self) -> Result<HostConfig, Error> {
        let mut config = self.config.clone();
        let paths = |paths: &[String], create| {
            paths.iter().map(|p| Grant::of(p, create)).collect::<Result<Vec<_>, _>>().map_err(Error::NoGrant)
        };
        let addresses = |all: &[String]| {
            all.iter().map(|a| Address::grant(a)).collect::<Result<Vec<_>, _>>().map_err(Error::NoGrant)
        };
        config.read = paths(&self.read, false)?;
        config.write = paths(&self.write, true)?;
        config.listen = addresses(&self.listen)?;
        config.connect = addresses(&self.connect)?;
        Ok(config)
    }
}
