use crate::inside::Compiled;
use crate::inside::arrivals::Arrivals;
use crate::inside::server::{Host, Server, in_channel, out_channel};
use crate::{Error, Options, Program, Value};
use std::fmt;
use std::sync::atomic::{AtomicBool, AtomicUsize, Ordering};
use std::sync::{Arc, Condvar, Mutex, MutexGuard, PoisonError};
use std::time::{Duration, Instant};
use streamlog_core::{Label, Symbol};
use streamlog_pim::{Machine, Nudger};

/// What happens in a run, as its host sees it.
#[derive(Clone, Debug, PartialEq, Eq)]
#[non_exhaustive]
pub enum Event {
    /// The program sent a value on an environment channel (`c!v`).
    Output(Channel, Value),
    /// With [`Options::trace`] only: a task took a value from an environment channel (`c?v`).
    Input(Channel, Value),
    /// A task failed, with this error (`err(e)`), a value of the type `std::error`. The other tasks go on.
    Error(Value),
    /// A task failed in a group that reports it (`caught(e)`): the program knows, and it is no error of the run.
    Caught(Value),
    /// Nothing moves any more until an input comes: offer one ([`Run::offer`]), or end the run ([`Run::stop`]). A
    /// timer or the network may still move it on, if [`Run::is_served`] says so. The host's inputs need not wait for
    /// this event: any time will do when a task is receiving.
    Waiting,
    /// The budget of steps is spent ([`Options::budget`]): [`Run::resume`] gives more.
    Paused,
    /// Something that whoever runs the program may want to know, and that changes nothing: a device failed, and
    /// the CPU took over; or the seed of the random numbers, when the program asks for the first.
    Note(String),
    /// The run is over: it has come to its outcome.
    Halted(Outcome),
    /// The run is over: it was ended before it came to an outcome.
    Stopped(Stop),
}

/// The outcome of a run (specification, §3.2). There are these two, for good.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub enum Outcome {
    /// `✓`: no task remains.
    Completed,
    /// `δ`: tasks remain, and none can ever move. [`Run::report`] says who waits for what.
    Deadlocked,
}

/// Why a run was ended before it came to an outcome.
#[derive(Clone, PartialEq, Eq, Debug)]
#[non_exhaustive]
pub enum Stop {
    /// The host asked for it ([`Run::stop`]).
    Asked,
    /// A limit was reached: the number of tasks ([`Options::max_tasks`]), for example.
    Limit(String),
    /// A fault of StreamLog itself. Please [report it](https://github.com/bojingler/StreamLog/issues/new/choose), with the
    /// program.
    Fault(String),
}

/// The name of an environment channel. It compares with text: `channel == "out"`.
#[derive(Clone, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct Channel(Symbol);

impl Channel {
    /// The name.
    pub fn as_str(&self) -> &str {
        self.0.as_str()
    }
}

impl Channel {
    pub(crate) fn symbol(&self) -> &Symbol {
        &self.0
    }
}

impl fmt::Display for Channel {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(self.as_str())
    }
}

impl fmt::Debug for Channel {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(self.as_str())
    }
}

impl AsRef<str> for Channel {
    fn as_ref(&self) -> &str {
        self.as_str()
    }
}

impl PartialEq<str> for Channel {
    fn eq(&self, name: &str) -> bool {
        self.as_str() == name
    }
}

impl PartialEq<&str> for Channel {
    fn eq(&self, name: &&str) -> bool {
        self.as_str() == *name
    }
}

/// A run of a program, on threads of its own. [`Program::start`] starts it, and dropping it ends it.
///
/// The host is the environment of the program. It reads what happens, with [`Run::next`] or [`Run::events`], and gives
/// the inputs, with [`Run::offer`]. Threads may share a run: one may read while another offers. Every event goes to
/// one reader.
///
/// ```
/// use streamlog_host::{Event, Options, Outcome, Program, Syntax};
///
/// let program = Program::from_text(
///     ":- ext line : ch(int), sum : ch(int).
///      :- proc add(+int).
///      add(S) :- line ? N, sum ! S + N, add(S + N).
///      main :- add(0).",
///     Syntax::Kl1,
/// )?;
/// let run = program.start(Options::new())?;
/// let (mut inputs, mut sums) = ([5, 6, 7].into_iter(), Vec::new());
/// for event in run.events() {
///     match event {
///         Event::Output(channel, value) if channel == "sum" => sums.push(i64::try_from(value)?),
///         Event::Waiting => match inputs.next() {
///             Some(n) => run.offer("line", n)?,
///             None => run.stop(),
///         },
///         Event::Stopped(_) => {}
///         other => panic!("{other:?}"),
///     }
/// }
/// assert_eq!(sums, [5, 11, 18]);
/// # Ok::<(), streamlog_host::Error>(())
/// ```
pub struct Run {
    program: Program,
    machine: Machine,
    /// The other side of the library module `host`, if the program includes it.
    served: Option<Served>,
    all: bool,
    /// How many threads are inside [`Run::next`].
    readers: AtomicUsize,
    notes: Mutex<Vec<String>>,
    /// Whether a device was named, whose failures are to be told, and how many were.
    device: Option<AtomicUsize>,
    asked: AtomicBool,
    over: AtomicBool,
    /// How the run ended, for its report.
    end: Mutex<Option<String>>,
}

/// The host's side of the module `host` in a run.
struct Served {
    host: Mutex<Box<dyn Server>>,
    channels: (Symbol, Symbol),
    eager: bool,
    /// Calls the host when a timer is due, if it waits elsewhere (`Options::on_event`).
    clock: Option<Arc<Clock>>,
}

/// How long a wait lasts that has no end: it is begun again.
const LONG: Duration = Duration::from_secs(3600);
/// How often a reply is offered again that is ready before its task receives.
const AGAIN: Duration = Duration::from_millis(2);
/// How long a reader waits at most while there are others: one of them may have taken on a request with a time
/// limit that this one does not know of.
const SHARED: Duration = Duration::from_millis(50);

fn lock<T>(m: &Mutex<T>) -> MutexGuard<'_, T> {
    m.lock().unwrap_or_else(PoisonError::into_inner)
}

impl Run {
    pub(crate) fn start(program: &Program, options: Options) -> Result<Run, Error> {
        program.starts()?;
        let granted = options.services.granted()?;
        let compiled = program.compiled(options.device.as_deref())?;
        let arrivals = Arc::new(Arrivals::default());
        let host = Host::of(program.checked(), granted, arrivals.clone());
        let host = host.map(|host| Box::new(host) as Box<dyn Server>);
        Ok(Run::begin(program, options, compiled, host, &arrivals))
    }

    /// Starts the compiled program with this server for the module `host`, whose news come by `arrivals`.
    pub(crate) fn begin(
        program: &Program,
        options: Options,
        compiled: Compiled,
        host: Option<Box<dyn Server>>,
        arrivals: &Arrivals,
    ) -> Run {
        let mut config = options.config;
        config.engine = Some(compiled.engine);
        let told = config.on_event.is_some();
        let all = config.show_inputs;
        let machine = Machine::start(compiled.code, config);
        let served = host.map(|host| {
            let nudger = machine.nudger();
            // Nobody sets it but this.
            let _ = arrivals.on_news.set(Box::new(move || nudger.nudge()));
            Served {
                host: Mutex::new(host),
                channels: (out_channel(), in_channel()),
                eager: options.eager,
                clock: told.then(|| Clock::start(machine.nudger())),
            }
        });
        Run {
            program: program.clone(),
            machine,
            served,
            all,
            readers: AtomicUsize::new(0),
            notes: Mutex::new(compiled.note.into_iter().collect()),
            device: options.device.map(|_| AtomicUsize::new(0)),
            asked: AtomicBool::new(false),
            over: AtomicBool::new(false),
            end: Mutex::new(None),
        }
    }

    pub(crate) fn machine(&self) -> &Machine {
        &self.machine
    }

    /// The next event. `None` if none comes within this time, or if the run is over and everything was read
    /// ([`Run::is_over`]).
    pub fn next(&self, timeout: Duration) -> Option<Event> {
        // Beyond what the clock can hold is never.
        let until = Instant::now().checked_add(timeout);
        let _inside = Inside::of(self);
        let event = loop {
            if self.is_over() {
                break None;
            }
            if let Some(note) = self.note() {
                break Some(Event::Note(note));
            }
            let mut wait = until.map_or(LONG, |t| t.saturating_duration_since(Instant::now()).min(LONG));
            let asked = self.asked.load(Ordering::SeqCst);
            if asked {
                wait = Duration::ZERO;
            } else if let Some(served) = &self.served {
                if !self.reply(served) {
                    self.go_on(served);
                }
                let shared = if self.readers.load(Ordering::SeqCst) > 1 { SHARED } else { LONG };
                wait = wait.min(self.due(served).unwrap_or(LONG)).min(shared);
            }
            match self.machine.next_event(wait) {
                Some(event) => match self.told(event, asked) {
                    None => {}
                    event => break event,
                },
                None if asked => {
                    // Everything that the run had shown is read.
                    self.over.store(true, Ordering::SeqCst);
                    break Some(Event::Stopped(Stop::Asked));
                }
                None if until.is_some_and(|t| t <= Instant::now()) => break None,
                None => {}
            }
        };
        if let Some((served, clock)) = self.served.as_ref().and_then(|s| Some((s, s.clock.as_ref()?))) {
            clock.set(self.due(served).and_then(|d| Instant::now().checked_add(d)));
        }
        event
    }

    /// The events as they come, waiting for each, until the run is over.
    pub fn events(&self) -> Events<'_> {
        Events(self)
    }

    /// Whether the run is over and its last event was read.
    pub fn is_over(&self) -> bool {
        self.over.load(Ordering::SeqCst)
    }

    /// Gives the program an input: the task that has waited longest at a receive on the channel takes it.
    ///
    /// Nothing changes if the input is refused: with [`Error::NotReceiving`] if no task is receiving on the channel now,
    /// with [`Error::WrongValue`] if the value has not the type of the channel, and with [`Error::NoChannel`].
    pub fn offer(&self, channel: &str, value: impl Into<Value>) -> Result<(), Error> {
        let (name, ty) = self.program.channel(channel)?;
        if self.serves(name) {
            return Err(Error::NoChannel(channel.into()));
        }
        let value = value.into();
        match self.machine.offer_if_receiving(name, &value.0) {
            Ok(true) => Ok(()),
            Ok(false) => Err(Error::NotReceiving(channel.into())),
            Err(_) => {
                Err(Error::WrongValue(format!("`{channel}` carries {ty}, and `{value}` is not of that type")))
            }
        }
    }

    /// The environment channels on which a task is receiving now, in the order in which the program declares them.
    pub fn receiving(&self) -> Vec<Channel> {
        self.machine.receiving().into_iter().filter(|c| !self.serves(c)).map(Channel).collect()
    }

    /// Whether [`Services`](crate::Services) can still move the run on by themselves: a timer is running, or a request
    /// waits for the network.
    pub fn is_served(&self) -> bool {
        // Once the task that takes the replies is gone with its group, none helps.
        let takes = |s: &Served| self.machine.receiving().contains(&s.channels.1);
        self.served.as_ref().is_some_and(|s| lock(&s.host).busy() && takes(s))
    }

    /// Lets a run with a budget go on for so many steps more ([`Options::budget`]). Without a budget, nothing happens.
    pub fn resume(&self, steps: u64) {
        self.machine.resume(steps);
    }

    /// Ends the run. It returns when no task moves any more. What the program had sent before can still be read;
    /// after that comes [`Event::Stopped`], or the outcome if the run had come to it.
    pub fn stop(&self) {
        // Held until the workers have ended, so that a second call returns no sooner.
        let mut end = lock(&self.end);
        if end.is_some() || self.is_over() {
            return;
        }
        let state = self.machine.interrupt();
        *end = Some(format!("the run was ended; {state}{}", self.machine.task_list()));
        self.asked.store(true, Ordering::SeqCst);
        self.machine.nudger().nudge();
    }

    /// Where the run stands, for a person to read: after a deadlock, which task waits for what; while the run waits or
    /// is paused, and after its end, its tasks; and while they move, how many there are. The wording may change
    /// with every version.
    pub fn report(&self) -> String {
        let census = self.machine.census();
        match census.halted {
            Some(streamlog_core::Outcome::Completed) => return "completed: no task remains\n".into(),
            Some(streamlog_core::Outcome::Deadlocked) => return self.machine.deadlock_report(),
            None => {}
        }
        if let Some(end) = &*lock(&self.end) {
            return end.clone();
        }
        let tasks = format!("{} task{}", census.live, if census.live == 1 { "" } else { "s" });
        if census.active == 0 {
            return format!("{tasks}, waiting for the environment\n{}", self.machine.task_list());
        }
        format!("{tasks}, {} of them waiting for the environment\n", census.parked)
    }

    /// Whether this channel belongs to the library module `host`, whose requests are served here.
    fn serves(&self, channel: &Symbol) -> bool {
        self.served.as_ref().is_some_and(|s| *channel == s.channels.0 || *channel == s.channels.1)
    }

    /// What there is to note: a failure of the device since the last look, if one was named.
    fn note(&self) -> Option<String> {
        let mut notes = lock(&self.notes);
        if let Some(told) = &self.device {
            let all = self.machine.device_diagnostics();
            let from = told.swap(all.len(), Ordering::SeqCst).min(all.len());
            notes.extend(all[from..].iter().cloned());
        }
        if notes.is_empty() { None } else { Some(notes.remove(0)) }
    }

    /// Nothing moves: no task can, the run is not over, and the host has read everything.
    fn at_rest(&self) -> bool {
        let census = self.machine.census();
        census.active == 0
            && census.parked > 0
            && census.halted.is_none()
            && census.stopped.is_none()
            && self.machine.unread() == 0
    }

    /// Lets a clock that goes by itself go on (`Server::wait`): nothing moves, and the host has had its turn.
    fn go_on(&self, served: &Served) {
        let mut host = lock(&served.host);
        let waits = host.busy() && !host.has_ready() && self.at_rest();
        let takes = || self.machine.receiving().contains(&served.channels.1);
        if waits && takes() && host.wait(self.program.checked()) {
            drop(host);
            self.reply(served);
        }
    }

    /// Gives the program the replies that are ready, if it may have them now. Whether it took one.
    fn reply(&self, served: &Served) -> bool {
        let mut host = lock(&served.host);
        let prog = self.program.checked();
        let mut any = false;
        while let Some(value) = host.take_ready(prog) {
            // Without `eager` a reply comes when nothing else moves: one, and then the run goes on.
            let now = served.eager || self.at_rest();
            if !now || self.machine.offer_if_receiving(&served.channels.1, &value) != Ok(true) {
                host.not_taken(value);
                break;
            }
            any = true;
            if !served.eager {
                break;
            }
        }
        any
    }

    /// How long until the services may have something for the program, if no event comes before.
    fn due(&self, served: &Served) -> Option<Duration> {
        let host = lock(&served.host);
        // Its task may receive at any moment. Without `eager` the run says when nothing moves.
        let again = (served.eager && host.has_ready()).then_some(AGAIN);
        host.next_due().into_iter().chain(again).min()
    }

    /// An event of the machine as the host sees it; `None` if it is none for the host.
    fn told(&self, event: streamlog_pim::Event, asked: bool) -> Option<Event> {
        use streamlog_pim::Event as E;
        Some(match event {
            E::Label(Label::Out(c, v)) => {
                if let Some(served) = self.served.as_ref().filter(|s| s.channels.0 == c) {
                    let note = lock(&served.host).request(self.program.checked(), &v);
                    lock(&self.notes).extend(note);
                    if !self.all {
                        return None;
                    }
                }
                Event::Output(Channel(c), Value(v))
            }
            E::Label(Label::In(c, v)) => Event::Input(Channel(c), Value(v)),
            E::Label(Label::Err(e)) => Event::Error(Value(e.to_term())),
            E::Label(Label::Caught(e)) => Event::Caught(Value(e.to_term())),
            // These two are no events of the machine.
            E::Label(Label::Tau | Label::Halt(_)) => return None,
            E::Quiescent | E::Paused if asked => return None,
            // An input that came since has made this report stale: another follows.
            E::Quiescent if !self.at_rest() => return None,
            E::Quiescent if self.served.as_ref().is_some_and(|s| self.reply(s)) => return None,
            E::Quiescent => {
                // While a reply is due and no task receives anything else, the host can do nothing.
                if self.is_served() && self.receiving().is_empty() {
                    return None;
                }
                Event::Waiting
            }
            E::Paused => Event::Paused,
            E::Halt(outcome) => {
                self.over.store(true, Ordering::SeqCst);
                Event::Halted(match outcome {
                    streamlog_core::Outcome::Completed => Outcome::Completed,
                    streamlog_core::Outcome::Deadlocked => Outcome::Deadlocked,
                })
            }
            E::Stopped(why) => {
                let state = self.machine.interrupt();
                self.over.store(true, Ordering::SeqCst);
                let (why, text) = match why {
                    streamlog_pim::Stop::Resource(why) => (Stop::Limit(why.clone()), why),
                    streamlog_pim::Stop::Fault(why) => (Stop::Fault(why.clone()), why),
                };
                *lock(&self.end) = Some(format!("the run was stopped: {text}; {state}"));
                Event::Stopped(why)
            }
        })
    }
}

impl fmt::Debug for Run {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("Run").field("program", &self.program).field("over", &self.is_over()).finish()
    }
}

/// The events of a run ([`Run::events`]).
#[derive(Clone, Debug)]
pub struct Events<'a>(&'a Run);

impl Iterator for Events<'_> {
    type Item = Event;

    fn next(&mut self) -> Option<Event> {
        loop {
            match self.0.next(LONG) {
                None if !self.0.is_over() => {}
                event => return event,
            }
        }
    }
}

/// A thread inside [`Run::next`], for as long as this lives.
struct Inside<'a>(&'a Run);

impl Inside<'_> {
    fn of(run: &Run) -> Inside<'_> {
        run.readers.fetch_add(1, Ordering::SeqCst);
        Inside(run)
    }
}

impl Drop for Inside<'_> {
    /// The last event went to one reader: it wakes another that still waits, and that one the next.
    fn drop(&mut self) {
        let others = self.0.readers.fetch_sub(1, Ordering::SeqCst) > 1;
        if others && self.0.is_over() {
            self.0.machine.nudger().nudge();
        }
    }
}

/// Wakes the host at the time that is set, on a thread that lives as long as the run.
struct Clock {
    state: Mutex<Set>,
    changed: Condvar,
}

#[derive(Default)]
struct Set {
    due: Option<Instant>,
    ended: bool,
}

impl Clock {
    fn start(nudger: Nudger) -> Arc<Clock> {
        let clock = Arc::new(Clock { state: Mutex::default(), changed: Condvar::new() });
        let mine = clock.clone();
        // Without the thread the host is not called for a timer; it finds the reply when it reads.
        let _ = std::thread::Builder::new().name("streamlog-clock".into()).spawn(move || mine.go(&nudger));
        clock
    }

    fn set(&self, due: Option<Instant>) {
        let mut state = lock(&self.state);
        if state.due != due {
            state.due = due;
            self.changed.notify_one();
        }
    }

    fn go(&self, nudger: &Nudger) {
        let mut state = lock(&self.state);
        while !state.ended {
            let now = Instant::now();
            state = match state.due {
                Some(due) if due <= now => {
                    state.due = None;
                    drop(state);
                    nudger.nudge();
                    lock(&self.state)
                }
                Some(due) => {
                    let wait = self.changed.wait_timeout(state, due - now);
                    wait.unwrap_or_else(PoisonError::into_inner).0
                }
                None => self.changed.wait(state).unwrap_or_else(PoisonError::into_inner),
            };
        }
    }
}

impl Drop for Served {
    fn drop(&mut self) {
        if let Some(clock) = &self.clock {
            lock(&clock.state).ended = true;
            clock.changed.notify_one();
        }
    }
}
