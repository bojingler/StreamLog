//! `streamlog bench`: inference rates, in LIPS, for old times' sake.
//!
//! **Top-down.** The pure engine of the parallel runtime on the classic benchmark, the
//! naive reverse of a list of thirty elements: 496 calls. A task repeats it in a loop of
//! queries, and a number of tasks do so side by side. An inference is a call of a pure
//! predicate, as the engine counts them ([`streamlog_pim::engine::calls`]); the count is
//! also known in advance, and the two must agree.
//!
//! **Bottom-up.** `ext(path)`, the transitive closure of a random graph, by the semi-naive
//! evaluation on a device. An inference is a head row that a rule derives, before the rows
//! already known are removed ([`streamlog_delta::datalog::Evaluation`]); every device must
//! report the same number and the same relation.
//!
//! The two numbers count different things and are not comparable with each other. Each
//! time is the median of the runs. The command measures; it asserts nothing about speed.

use std::process::ExitCode;
use std::time::Instant;
use streamlog_check::check_program;
use streamlog_core::{Label, Outcome, Symbol};
use streamlog_delta::conformance::{Rng, constant};
use streamlog_delta::datalog::{Atom, Rule, Rules, Slot};
use streamlog_pim::{Config, Event};
use streamlog_syntax::{Syntax, load};

pub struct Options {
    /// Bottom-up: the nodes and the edges of the graph.
    pub nodes: usize,
    pub edges: usize,
    /// Top-down: how often a task runs thirty reversals.
    pub rounds: usize,
    /// Top-down: the quantum of the runtime; `None` is its default.
    pub quantum: Option<u32>,
    /// The measurements per number.
    pub runs: usize,
    /// The devices of the bottom-up part; empty: every device of this machine with
    /// hardware of its own, and `cpu`.
    pub devices: Vec<String>,
}

impl Default for Options {
    fn default() -> Options {
        Options { nodes: 2500, edges: 6500, rounds: 300, quantum: None, runs: 3, devices: Vec::new() }
    }
}

/// The calls of one naive reverse of `n` elements: `n + 1` of `nrev` and `n(n+1)/2` of `app`.
fn nrev_calls(n: u64) -> u64 {
    (n + 1) + n * (n + 1) / 2
}

/// A list of `n` elements, as a term.
fn list(n: usize) -> String {
    (0..n).fold("nil".to_string(), |tail, _| format!("cons(e, {tail})"))
}

/// The program of the top-down part: `tasks` tasks, each a loop of `rounds` queries, each
/// query thirty reversals of a list of thirty elements.
fn nrev_program(tasks: usize, rounds: usize) -> String {
    let (thirty, counter) = (list(30), list(rounds));
    let task = format!("loop({counter}) . 0");
    format!(
        "data elem = e
data list = nil | cons(elem, list)
data unit = done
Ext: out : ch(unit)

pred app : +list × +list × −list
app(xs, ys, zs) :- (xs = nil) . (zs = ys) . 0
app(xs, ys, zs) :- (∃x:elem) (∃t:list) (∃r:list) (xs = cons(x, t)) . app(t, ys, r) . (zs = cons(x, r)) . 0

pred nrev : +list × −list
nrev(xs, ys) :- (xs = nil) . (ys = nil) . 0
nrev(xs, ys) :- (∃x:elem) (∃t:list) (∃r:list) (xs = cons(x, t)) . nrev(t, r) . app(r, cons(x, nil), ys) . 0

pred thirty : +list × −unit
thirty(k, u) :- (k = nil) . (u = done) . 0
thirty(k, u) :- (∃x:elem) (∃t:list) (∃r:list) (k = cons(x, t)) . nrev({thirty}, r) . thirty(t, u) . 0

pred step : +list × −list
step(k, t) :- (∃x:elem) (∃u:unit) (k = cons(x, t)) . thirty({thirty}, u) . 0

proc loop : +list
loop(k) :- (∃t:list) if step(k, t) then loop(t) . 0 else out⟨done⟩ . 0

main = {}
",
        vec![task; tasks].join("\n     | ")
    )
}

/// The calls of one task of [`nrev_program`]: per round one of `step`, 31 of `thirty` and
/// thirty reversals; and the last call of `step`, which fails and ends the loop.
fn task_calls(rounds: u64) -> u64 {
    rounds * (1 + 31 + 30 * nrev_calls(30)) + 1
}

fn median(mut times: Vec<f64>) -> f64 {
    times.sort_by(f64::total_cmp);
    times[times.len() / 2]
}

fn grouped(n: u64) -> String {
    let digits = n.to_string();
    let mut out = String::new();
    for (i, c) in digits.chars().enumerate() {
        if i > 0 && (digits.len() - i) % 3 == 0 {
            out.push(',');
        }
        out.push(c);
    }
    out
}

fn rate(inferences: u64, seconds: f64) -> String {
    let lips = inferences as f64 / seconds;
    if lips >= 1e6 { format!("{:.2} M", lips / 1e6) } else { format!("{:.1} K", lips / 1e3) }
}

/// One run of the top-down program: the calls it made and the seconds it took.
fn nrev_run(src: &str, tasks: usize, config: Config) -> Result<(u64, f64), String> {
    let prog = load(src, Syntax::Formal).map_err(|ds| format!("{}", ds[0]))?;
    check_program(&prog).map_err(|es| format!("{}", es[0]))?;
    let code = streamlog_pim::load(&prog)?;
    let before = streamlog_pim::engine::calls();
    let started = Instant::now();
    let machine = streamlog_pim::Machine::start(code, config);
    let mut outputs = 0;
    loop {
        match machine.wait_event() {
            Event::Label(Label::Out(..)) => outputs += 1,
            Event::Label(other) => return Err(format!("unexpected event `{other}`")),
            Event::Halt(Outcome::Completed) => break,
            other => return Err(format!("the run ended with {other:?}")),
        }
    }
    let seconds = started.elapsed().as_secs_f64();
    if outputs != tasks {
        return Err(format!("{outputs} of {tasks} tasks finished"));
    }
    Ok((streamlog_pim::engine::calls() - before, seconds))
}

fn top_down(options: &Options) -> Result<(), String> {
    let available = std::thread::available_parallelism().map_or(1, |n| n.get());
    let quantum = options.quantum.unwrap_or(Config::default().quantum);
    println!(
        "top-down: naive reverse of 30 elements (496 calls), {} times per task; the pure engine, by `if` \
         queries; quantum {quantum}",
        30 * options.rounds
    );
    println!("  {:>7} {:>7} {:>16} {:>10} {:>12}", "workers", "tasks", "inferences", "seconds", "LIPS");
    let mut widths = vec![1];
    if available > 1 {
        widths.push(available);
    }
    for workers in widths {
        let src = nrev_program(workers, options.rounds);
        let expected = workers as u64 * task_calls(options.rounds as u64);
        let mut times = Vec::new();
        for _ in 0..options.runs {
            let config = Config { workers, quantum, ..Config::default() };
            let (calls, seconds) = nrev_run(&src, workers, config)?;
            if calls != expected {
                return Err(format!("the engine counted {calls} calls; the program makes {expected}"));
            }
            times.push(seconds);
        }
        let seconds = median(times);
        println!(
            "  {workers:>7} {workers:>7} {:>16} {seconds:>10.3} {:>12}",
            grouped(expected),
            rate(expected, seconds)
        );
    }
    Ok(())
}

/// `path(x, y) :- edge(x, y).  path(x, z) :- edge(x, y), path(y, z).` over a random graph.
fn closure(nodes: usize, edges: usize) -> Rules {
    let rng = &mut Rng::new(0x5eed);
    let (edge, path) = (Symbol::new("edge"), Symbol::new("path"));
    let rows = (0..edges).map(|_| vec![constant(rng.below(nodes)), constant(rng.below(nodes))]).collect();
    let mut rules = Rules::default();
    rules.tables.insert(edge.clone(), rows);
    rules.arity.insert(edge.clone(), 2);
    rules.arity.insert(path.clone(), 2);
    let atom = |pred: &Symbol, a: usize, b: usize| Atom {
        pred: pred.clone(),
        args: vec![Slot::Var(a), Slot::Var(b)],
    };
    rules.rules.push(Rule { head: atom(&path, 0, 1), body: vec![atom(&edge, 0, 1)] });
    rules.rules.push(Rule { head: atom(&path, 0, 2), body: vec![atom(&edge, 0, 1), atom(&path, 1, 2)] });
    rules
}

fn bottom_up(options: &Options) -> Result<(), String> {
    let rules = closure(options.nodes, options.edges);
    let devices: Vec<String> = if options.devices.is_empty() {
        ["cpu", "metal", "opencl", "cuda"]
            .into_iter()
            .filter(|name| streamlog_devices::probe(name).is_ok())
            .map(str::to_string)
            .collect()
    } else {
        options.devices.clone()
    };
    println!(
        "bottom-up: ext(path), the transitive closure of a random graph of {} nodes and {} edges; semi-naive, on a device",
        grouped(options.nodes as u64),
        grouped(options.edges as u64)
    );
    println!(
        "  {:<8} {:>12} {:>7} {:>16} {:>10} {:>12}",
        "device", "rows", "rounds", "inferences", "seconds", "LIPS"
    );
    let mut reference = None;
    for device in &devices {
        let what = streamlog_devices::probe(device).map_err(|why| format!("the device `{device}`: {why}"))?;
        let mut times = Vec::new();
        let mut shape = (0, 0, 0);
        for _ in 0..options.runs {
            let started = Instant::now();
            let found = streamlog_devices::extensions(device, &rules)?;
            times.push(started.elapsed().as_secs_f64());
            shape = (found.ext[&Symbol::new("path")].len(), found.rounds, found.inferences);
            // Every device must compute the same relation in the same way.
            match &reference {
                None => reference = Some(found),
                Some(first) if *first != found => {
                    return Err(format!("`{device}` computes another relation than `{}`", devices[0]));
                }
                Some(_) => {}
            }
        }
        let seconds = median(times);
        println!(
            "  {device:<8} {:>12} {:>7} {:>16} {seconds:>10.3} {:>12}   {what}",
            grouped(shape.0 as u64),
            shape.1,
            grouped(shape.2),
            rate(shape.2, seconds)
        );
    }
    Ok(())
}

/// Runs both parts. Status 0; 69 if a device that was named is not on this machine, before
/// anything is measured; 70 if a run did not do what it must.
pub fn bench(options: &Options) -> ExitCode {
    for device in &options.devices {
        if let Err(why) = streamlog_devices::probe(device) {
            eprintln!("streamlog: the device `{device}` cannot be used: {why}");
            return ExitCode::from(crate::EX_UNAVAILABLE);
        }
    }
    println!("StreamLog inference rates; every time is the median of {} runs", options.runs);
    for part in [top_down, bottom_up] {
        if let Err(why) = part(options) {
            eprintln!("streamlog: bench: {why}");
            return ExitCode::from(70);
        }
    }
    ExitCode::SUCCESS
}
