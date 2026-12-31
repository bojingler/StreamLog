//! `streamlog bench`: inference rates, in LIPS, for old times' sake.
//!
//! **Top-down.** The pure engine of the parallel runtime on the classic benchmark, the
//! naive reverse of a list of thirty elements: 496 calls. A task repeats it in a loop of
//! queries, and a number of tasks do so side by side. An inference is a call of a pure
//! predicate, as the engine counts them ([`streamlog_pim::engine::calls`]); the count is
//! also known in advance, and the two must agree.
//!
//! **Or-parallel.** One task and one query over a search tree of `2ᵈ` leaves, each thirty
//! reversals: the workers that have no task of their own take parts of the tree
//! (`streamlog_pim::orpar`). The query is `all`, and then `once` with its answer at the last
//! leaf, so that the whole tree is searched before the first answer is known. The calls are
//! counted as above and must be the number known in advance: a part searched twice or lost
//! would change them. (The top-down part runs `if` queries, whose searches idle workers may
//! take parts of too; its table counts those parts.)
//!
//! **Arithmetic.** One task sums a thousand consecutive integers by a pure predicate, in a
//! loop of queries, from a start of one machine word, two, six and 52 words, once adding
//! the numbers and once their squares: what an integer costs in each range
//! (`streamlog_core::Integer` keeps a value in a word while it fits). The calls, built-ins
//! included, are counted and must be the number known in advance.
//!
//! **Bottom-up.** `ext(path)`, the transitive closure of a random graph, by the semi-naive
//! evaluation on a device; with `--closures <k>`, `k` closures of `k` graphs, which do not
//! depend on each other and can be computed at the same time (on `xpu`, on different
//! devices). An inference is a head row that a rule derives, before the rows
//! already known are removed ([`streamlog_delta::datalog::Evaluation`]); every device must
//! report the same number and the same relation. Closures of up to 65,536 nodes go over from joins
//! to products of bit matrices where that is less work; those count the inferences of the joins and
//! do not make them one by one, and a line under the table says so.
//!
//! **Batches.** Requests `path(k, y)` on `ext(path)` of the same graph, in batches of
//! 256, several batches at a time, on each device: what `xpu` spreads over its members. The
//! answers of every request must be the same on every device. Reported in requests per
//! second; no inferences are counted.
//!
//! **Dense** (`--dense <sizes>`, since 0.3.26; then only this part runs). The dense plan of
//! `ext(p)` (A8) against the joins, on closures whose relation is dense: a *ring* of
//! `--parts` parts (default 16), each node with an edge to every node of the next part, so
//! that a closure takes a round per part; and a *random* relation of `--density` percent of
//! the pairs (default 5), complete after a few rounds. For each size: the joins on `cores`
//! (the plan the engine takes without A8), where they fit under the engine's limit on the rows
//! of a table, then the dense plan on each device (`cores`, the GPUs, `ane`). Every plan and
//! every device must give the same relation, rounds and inferences. The time of the rounds
//! (the evaluation proper) is shown beside the whole of `ext(p)`, which codes the rows and
//! decodes the result.
//!
//! The two numbers of inferences count different things and are not comparable with each
//! other. Each
//! time is the median of the runs. The command measures; it asserts nothing about speed.

use std::process::ExitCode;
use std::sync::atomic::{AtomicUsize, Ordering};
use std::time::Instant;
use streamlog_check::check_program;
use streamlog_core::{Label, Outcome, Symbol, Table};
use streamlog_delta::conformance::{Rng, constant};
use streamlog_delta::datalog::{self, Atom, Rule, Rules, Slot};
use streamlog_delta::{Answer, Arg, Engine, Request, Tuples};
use streamlog_pim::{Config, Event};
use streamlog_syntax::{Syntax, load};

pub struct Options {
    /// Bottom-up: the nodes and the edges of each graph, and the number of graphs.
    pub nodes: usize,
    pub edges: usize,
    pub closures: usize,
    /// Top-down: how often a task runs thirty reversals.
    pub rounds: usize,
    /// Or-parallel: the depth of the search tree.
    pub depth: usize,
    /// Top-down: the quantum of the runtime; `None` is its default.
    pub quantum: Option<u32>,
    /// Batches: how many batches, and how many are evaluated at a time.
    pub batches: usize,
    pub in_flight: usize,
    /// The measurements per number.
    pub runs: usize,
    /// Top-down: the numbers of workers, each with as many tasks; empty: one, and one per
    /// core.
    pub workers: Vec<usize>,
    /// The devices of the bottom-up part; empty: every device of this machine with
    /// hardware of its own, and `cpu`.
    pub devices: Vec<String>,
    /// The dense part: the numbers of constants; empty: no dense part.
    pub dense: Vec<usize>,
    /// The dense part: the parts of the ring, and the percentage of pairs of the random
    /// relation.
    pub parts: usize,
    pub density: usize,
    /// The dense part: the joins on every device that joins, not on `cores` alone.
    pub joins: bool,
}

impl Default for Options {
    fn default() -> Options {
        Options {
            nodes: 2500,
            edges: 6500,
            closures: 1,
            rounds: 3000,
            depth: 10,
            quantum: None,
            batches: 64,
            in_flight: 4,
            runs: 3,
            workers: Vec::new(),
            devices: Vec::new(),
            dense: Vec::new(),
            parts: 16,
            density: 5,
            joins: false,
        }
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
data unit = done
Ext: out : ch(unit)

pred app : +list(elem) × +list(elem) × −list(elem)
app(xs, ys, zs) :- (xs = nil) . (zs = ys) . 0
app(xs, ys, zs) :- (∃x:elem) (∃t:list(elem)) (∃r:list(elem)) (xs = cons(x, t)) . app(t, ys, r) . (zs = cons(x, r)) . 0

pred nrev : +list(elem) × −list(elem)
nrev(xs, ys) :- (xs = nil) . (ys = nil) . 0
nrev(xs, ys) :- (∃x:elem) (∃t:list(elem)) (∃r:list(elem)) (xs = cons(x, t)) . nrev(t, r) . app(r, cons(x, nil), ys) . 0

pred thirty : +list(elem) × −unit
thirty(k, u) :- (k = nil) . (u = done) . 0
thirty(k, u) :- (∃x:elem) (∃t:list(elem)) (∃r:list(elem)) (k = cons(x, t)) . nrev({thirty}, r) . thirty(t, u) . 0

pred step : +list(elem) × −list(elem)
step(k, t) :- (∃x:elem) (∃u:unit) (k = cons(x, t)) . thirty({thirty}, u) . 0

proc loop : +list(elem)
loop(k) :- (∃t:list(elem)) if step(k, t) then loop(t) . 0 else out⟨done⟩ . 0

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

/// The program of the or-parallel part: one query whose search tree branches at every
/// level of `depth`, and whose leaves each run thirty reversals. `all` collects every leaf;
/// `once` takes the first leaf whose path is all `b`, the last one in depth-first order.
fn tree_program(depth: usize, once: bool) -> String {
    let main = if once {
        "(∃w:bits) once last(w) . out⟨w⟩ . 0"
    } else {
        "(∃r:set(unit)) (∃u:unit) (r = all(u : leaf(d, u))) . out⟨r⟩ . 0"
    };
    let ext = if once { "ch(bits)" } else { "ch(set(unit))" };
    let (thirty, depth) = (list(30), (0..depth).fold("z".to_string(), |t, _| format!("s({t})")));
    format!(
        "data elem = e
data unit = done
data bit = a | b
data bits = stop | more(bit, bits)
data nat = z | s(nat)
Ext: out : {ext}

pred app : +list(elem) × +list(elem) × −list(elem)
app(xs, ys, zs) :- (xs = nil) . (zs = ys) . 0
app(xs, ys, zs) :- (∃x:elem) (∃t:list(elem)) (∃r:list(elem)) (xs = cons(x, t)) . app(t, ys, r) . (zs = cons(x, r)) . 0

pred nrev : +list(elem) × −list(elem)
nrev(xs, ys) :- (xs = nil) . (ys = nil) . 0
nrev(xs, ys) :- (∃x:elem) (∃t:list(elem)) (∃r:list(elem)) (xs = cons(x, t)) . nrev(t, r) . app(r, cons(x, nil), ys) . 0

pred thirty : +list(elem) × −unit
thirty(k, u) :- (k = nil) . (u = done) . 0
thirty(k, u) :- (∃x:elem) (∃t:list(elem)) (∃r:list(elem)) (k = cons(x, t)) . nrev({thirty}, r) . thirty(t, u) . 0

pred digit : −bit
digit(x) :- (x = a) . 0
digit(x) :- (x = b) . 0

pred leaf : +nat × −unit
leaf(n, u) :- (n = z) . thirty({thirty}, u) . 0
leaf(n, u) :- (∃m:nat) (∃x:bit) (n = s(m)) . digit(x) . leaf(m, u) . 0

pred path : +nat × −bits
path(n, w) :- (∃u:unit) (n = z) . thirty({thirty}, u) . (w = stop) . 0
path(n, w) :- (∃m:nat) (∃x:bit) (∃v:bits) (n = s(m)) . digit(x) . path(m, v) . (w = more(x, v)) . 0

pred allb : +bits
allb(w) :- (w = stop) . 0
allb(w) :- (∃v:bits) (w = more(b, v)) . allb(v) . 0

pred last : −bits
last(w) :- path({depth}, w) . allb(w) . 0

main = {main}
",
        main = main.replace("leaf(d, u)", &format!("leaf({depth}, u)"))
    )
}

/// The calls of [`tree_program`]: `leaf` at each of the `2ᵈ⁺¹ − 1` nodes, `digit` at each
/// of the `2ᵈ − 1` inner ones, and at each leaf 31 of `thirty` and thirty reversals.
fn tree_calls(depth: u32) -> u64 {
    let leaves = 1u64 << depth;
    (2 * leaves - 1) + (leaves - 1) + leaves * (31 + 30 * nrev_calls(30))
}

/// The calls of the `once` query of [`tree_program`]: those of the tree (`path` for
/// `leaf`), one of `last`, and `2ᵈ⁺¹ − 1` of `allb`: on the `2ᵈ⁻ʲ` words that begin with
/// `j` letters `b`, a call for the `j`-th, for `j` from 0 to `d`.
fn first_calls(depth: u32) -> u64 {
    tree_calls(depth) + 1 + ((2u64 << depth) - 1)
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

/// One run of a top-down program, which must send `outputs` values: the calls it made,
/// the parts of `all` searches that other workers took, and the seconds it took.
fn pim_run(src: &str, outputs: usize, config: Config) -> Result<(u64, u64, f64), String> {
    let prog = load(src, Syntax::Formal).map_err(|ds| format!("{}", ds[0]))?;
    check_program(&prog).map_err(|es| format!("{}", es[0]))?;
    let code = streamlog_pim::load(&prog)?;
    let before = streamlog_pim::engine::calls();
    let started = Instant::now();
    let machine = streamlog_pim::Machine::start(code, config);
    let mut sent = 0;
    loop {
        match machine.wait_event() {
            Event::Label(Label::Out(..)) => sent += 1,
            Event::Label(other) => return Err(format!("unexpected event `{other}`")),
            Event::Halt(Outcome::Completed) => break,
            other => return Err(format!("the run ended with {other:?}")),
        }
    }
    let seconds = started.elapsed().as_secs_f64();
    if sent != outputs {
        return Err(format!("{sent} of {outputs} values were sent"));
    }
    let splits = machine.splits();
    // The workers add their calls when they end.
    drop(machine);
    Ok((streamlog_pim::engine::calls() - before, splits, seconds))
}

/// The numbers of workers to measure: those asked for, or one and one per core.
fn widths(options: &Options) -> Vec<usize> {
    let available = streamlog_memory::processors();
    let mut widths = options.workers.clone();
    if widths.is_empty() {
        widths.push(1);
        if available > 1 {
            widths.push(available);
        }
    }
    widths
}

fn top_down(options: &Options) -> Result<(), String> {
    let quantum = options.quantum.unwrap_or(Config::default().quantum);
    println!(
        "top-down: naive reverse of 30 elements (496 calls), {} times per task; the pure engine, by `if` \
         queries; quantum {quantum}",
        30 * options.rounds
    );
    println!(
        "  {:>7} {:>7} {:>7} {:>16} {:>10} {:>12}",
        "workers", "tasks", "parts", "inferences", "seconds", "LIPS"
    );
    for workers in widths(options) {
        let src = nrev_program(workers, options.rounds);
        let expected = workers as u64 * task_calls(options.rounds as u64);
        let (mut times, mut parts) = (Vec::new(), Vec::new());
        for _ in 0..options.runs {
            let config = Config { workers, quantum, ..Config::default() };
            let (calls, split, seconds) = pim_run(&src, workers, config)?;
            if calls != expected {
                return Err(format!("the engine counted {calls} calls; the program makes {expected}"));
            }
            times.push(seconds);
            parts.push(split);
        }
        let seconds = median(times);
        println!(
            "  {workers:>7} {workers:>7} {:>7} {:>16} {seconds:>10.3} {:>12}",
            grouped(median_count(parts)),
            grouped(expected),
            rate(expected, seconds)
        );
    }
    Ok(())
}

fn or_parallel(options: &Options) -> Result<(), String> {
    let quantum = options.quantum.unwrap_or(Config::default().quantum);
    let depth = u32::try_from(options.depth).ok().filter(|d| *d <= 24).ok_or("the depth is at most 24")?;
    for once in [false, true] {
        println!(
            "or-parallel: one `{}` over a search tree of {} leaves, each thirty reversals; one task; quantum {quantum}",
            if once { "once" } else { "all" },
            grouped(1 << depth)
        );
        if once {
            println!("  (its answer is at the last leaf: the whole tree is searched)");
        }
        println!("  {:>7} {:>7} {:>16} {:>10} {:>12}", "workers", "parts", "inferences", "seconds", "LIPS");
        let src = tree_program(options.depth, once);
        let expected = if once { first_calls(depth) } else { tree_calls(depth) };
        for workers in widths(options) {
            let (mut times, mut parts) = (Vec::new(), Vec::new());
            for _ in 0..options.runs {
                let config = Config { workers, quantum, ..Config::default() };
                let (calls, split, seconds) = pim_run(&src, 1, config)?;
                if calls != expected {
                    return Err(format!("the engine counted {calls} calls; the query makes {expected}"));
                }
                times.push(seconds);
                parts.push(split);
            }
            let seconds = median(times);
            println!(
                "  {workers:>7} {:>7} {:>16} {seconds:>10.3} {:>12}",
                grouped(median_count(parts)),
                grouped(expected),
                rate(expected, seconds)
            );
        }
    }
    Ok(())
}

fn median_count(mut counts: Vec<u64>) -> u64 {
    counts.sort_unstable();
    counts[counts.len() / 2]
}

/// The numbers summed by one query of the arithmetic part.
const SUMMED: u64 = 1000;

/// How many sums the arithmetic part makes: a tenth of the rounds, since with large integers one takes long.
fn sums(options: &Options) -> usize {
    options.rounds.div_ceil(10)
}

/// The program of the arithmetic part: one task, a loop of `rounds` queries, each summing
/// the [`SUMMED`] integers from `start` on by a pure predicate. Each number costs one call
/// of `sum`, two comparisons and two additions, and with `squares` one multiplication of
/// the number by itself, whose square is added instead.
fn arithmetic_program(start: &str, rounds: usize, squares: bool) -> String {
    let start_value = streamlog_core::Integer::parse(start).expect("a decimal literal");
    let end = start_value.add(&streamlog_core::Integer::from(SUMMED - 1)).to_string();
    let add = if squares { "(∃q:int) int::mul(i, i, q) . int::add(a, q, b)" } else { "int::add(a, i, b)" };
    format!(
        "data elem = e
Ext: out : ch(int)

pred sum : +int × +int × +int × −int
sum(i, n, a, s) :- ord::lt(n, i) . (s = a) . 0
sum(i, n, a, s) :- (∃j:int) (∃b:int) ord::le(i, n) . int::add(i, 1, j) . {add} . sum(j, n, b, s) . 0

pred step : +list(elem) × −list(elem)
step(k, t) :- (∃x:elem) (∃s:int) (k = cons(x, t)) . sum({start}, {end}, 0, s) . 0

proc loop : +list(elem)
loop(k) :- (∃t:list(elem)) if step(k, t) then loop(t) . 0 else out⟨0⟩ . 0

main = loop({}) . 0
",
        list(rounds)
    )
}

/// The calls of [`arithmetic_program`], built-ins included: per round one of `step`,
/// `SUMMED + 1` of `sum`, one of `ord::lt` (at the end; before, it rules the first clause out, which is then
/// not tried), and per number one of `ord::le` and two of `int::add`, and with `squares` one of
/// `int::mul`; and the last call of `step`, which fails and ends the loop.
fn arithmetic_calls(rounds: u64, squares: bool) -> u64 {
    let per_number = 3 + u64::from(squares);
    rounds * (1 + (SUMMED + 1) + 1 + per_number * SUMMED) + 1
}

/// Integers are kept in a machine word while they fit and in as many words as they need
/// beyond (`streamlog_core::Integer`): the same sums at four magnitudes show what each
/// range costs.
fn arithmetic(options: &Options) -> Result<(), String> {
    println!(
        "arithmetic: {} sums of {SUMMED} consecutive integers from a start, by a pure predicate; one task, one \
         worker",
        sums(options)
    );
    println!(
        "  {:<26} {:>7} {:>14} {:>10} {:>14} {:>9}",
        "start", "words", "numbers", "seconds", "numbers/s", "relative"
    );
    let starts = [
        ("0", 1),
        ("1000000000000000000000000000000", 2),
        (&*format!("1{}", "0".repeat(100)), 6),
        (&*format!("1{}", "0".repeat(1000)), 52),
    ];
    for squares in [false, true] {
        println!("  {}", if squares { "adding the squares of the numbers" } else { "adding the numbers" });
        let mut first = None;
        for (start, words) in &starts {
            let src = arithmetic_program(start, sums(options), squares);
            let expected = arithmetic_calls(sums(options) as u64, squares);
            let mut times = Vec::new();
            for _ in 0..options.runs {
                let (calls, _, seconds) = pim_run(&src, 1, Config { workers: 1, ..Config::default() })?;
                if calls != expected {
                    return Err(format!("the engine counted {calls} calls; the program makes {expected}"));
                }
                times.push(seconds);
            }
            let seconds = median(times);
            let numbers = sums(options) as u64 * SUMMED;
            let per_second = numbers as f64 / seconds;
            let relative = per_second / *first.get_or_insert(per_second);
            let shown = if start.len() > 12 { format!("10^{}", start.len() - 1) } else { start.to_string() };
            println!(
                "  {shown:<26} {words:>7} {:>14} {seconds:>10.3} {:>14} {relative:>9.2}",
                grouped(numbers),
                grouped(per_second as u64)
            );
        }
    }
    Ok(())
}

/// `path(x, y) :- edge(x, y).  path(x, z) :- edge(x, y), path(y, z).` over a random graph;
/// for `closures` above one, as many pairs `edge<i>` and `path<i>` over as many graphs.
fn closure(nodes: usize, edges: usize, closures: usize) -> Rules {
    let mut rules = Rules::default();
    for i in 0..closures {
        let rng = &mut Rng::new(0x5eed + i as u64);
        let name =
            |base: &str| Symbol::new(&if closures == 1 { base.to_string() } else { format!("{base}{i}") });
        let (edge, path) = (name("edge"), name("path"));
        let rows: Vec<_> =
            (0..edges).map(|_| vec![constant(rng.below(nodes)), constant(rng.below(nodes))]).collect();
        rules.tables.insert(edge.clone(), Table::from(rows).into());
        rules.arity.insert(edge.clone(), 2);
        rules.arity.insert(path.clone(), 2);
        let atom = |pred: &Symbol, a: usize, b: usize| Atom {
            pred: pred.clone(),
            args: vec![Slot::Var(a), Slot::Var(b)],
            negated: false,
            aggregate: None,
        };
        rules.rules.push(Rule { head: atom(&path, 0, 1), body: vec![atom(&edge, 0, 1)] });
        rules.rules.push(Rule { head: atom(&path, 0, 2), body: vec![atom(&edge, 0, 1), atom(&path, 1, 2)] });
    }
    rules
}

/// The devices to measure: those asked for, or every device of this machine with hardware
/// of its own (each CUDA GPU among them), and `cpu`.
fn devices(options: &Options) -> Vec<String> {
    if options.devices.is_empty() {
        ["cpu", "cores", "metal", "opencl"]
            .into_iter()
            .chain(streamlog_devices::cuda_devices())
            .filter(|name| streamlog_devices::probe(name).is_ok())
            .map(str::to_string)
            .collect()
    } else {
        options.devices.clone()
    }
}

fn bottom_up(options: &Options) -> Result<(), String> {
    let rules = closure(options.nodes, options.edges, options.closures);
    let devices = devices(options);
    let (nodes, edges) = (grouped(options.nodes as u64), grouped(options.edges as u64));
    if options.closures == 1 {
        println!(
            "bottom-up: ext(path), the transitive closure of a random graph of {nodes} nodes and {edges} edges; semi-naive, on a device"
        );
    } else {
        println!(
            "bottom-up: the transitive closures of {} random graphs of {nodes} nodes and {edges} edges each, independent of each other; semi-naive, on a device",
            options.closures
        );
    }
    println!(
        "  {:<8} {:>12} {:>7} {:>16} {:>10} {:>12}",
        "device", "rows", "rounds", "inferences", "seconds", "LIPS"
    );
    let mut reference = None;
    let mut matrices = false;
    for device in &devices {
        let what = streamlog_devices::probe(device).map_err(|why| format!("the device `{device}`: {why}"))?;
        let mut times = Vec::new();
        let mut shape = (0, 0, 0);
        for _ in 0..options.runs {
            let started = Instant::now();
            let found = streamlog_devices::extensions(device, &rules)?;
            times.push(started.elapsed().as_secs_f64());
            matrices |= found.components.iter().any(|c| c.dense.is_some());
            shape = (found.ext.values().map(Tuples::len).sum::<usize>(), found.rounds, found.inferences);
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
    if matrices {
        println!(
            "  (from some round on by products of bit matrices, which count the inferences of the joins but do not make them one by one)"
        );
    }
    Ok(())
}

/// The dense part's relation `edge` over `n` constants: the ring of `parts` parts, or random
/// with `density` percent of the pairs; and the linear closure `path` over it.
fn dense_rules(n: usize, ring: Option<usize>, density: usize) -> Rules {
    let mut rows = Vec::new();
    match ring {
        Some(parts) => {
            let size = n.div_ceil(parts);
            for x in 0..n {
                let next = (x / size + 1) % parts;
                rows.extend(
                    (next * size..((next + 1) * size).min(n)).map(|y| vec![constant(x), constant(y)]),
                );
            }
        }
        None => {
            let rng = &mut Rng::new(0xde45e + n as u64);
            for x in 0..n {
                rows.extend((0..n).filter(|_| rng.chance(density)).map(|y| vec![constant(x), constant(y)]));
            }
        }
    }
    let (edge, path) = (Symbol::new("edge"), Symbol::new("path"));
    let mut rules = Rules::default();
    rules.tables.insert(edge.clone(), Table::from(rows).into());
    rules.arity.insert(edge.clone(), 2);
    rules.arity.insert(path.clone(), 2);
    let atom = |pred: &Symbol, a: usize, b: usize| Atom::new(pred, vec![Slot::Var(a), Slot::Var(b)]);
    rules.rules.push(Rule { head: atom(&path, 0, 1), body: vec![atom(&edge, 0, 1)] });
    rules.rules.push(Rule { head: atom(&path, 0, 2), body: vec![atom(&path, 0, 1), atom(&edge, 1, 2)] });
    rules
}

/// The devices of the dense part: those asked for, or `cores`, the GPUs and `ane`.
fn dense_devices(options: &Options) -> Vec<String> {
    if options.devices.is_empty() {
        ["cores", "metal", "opencl"]
            .into_iter()
            .chain(streamlog_devices::cuda_devices())
            .chain(["ane"])
            .filter(|name| streamlog_devices::probe(name).is_ok())
            .map(str::to_string)
            .collect()
    } else {
        options.devices.clone()
    }
}

fn dense(options: &Options) -> Result<(), String> {
    println!(
        "dense: ext(path), the linear closure of a dense relation over n constants; the joins on `cores` (with `--joins` on the GPUs too), then the dense \
         plan (products of bit matrices) on each device. seconds: the whole of ext(p); rounds s: its rounds alone"
    );
    println!(
        "  {:<7} {:>6} {:<12} {:>12} {:>7} {:>16} {:>9} {:>9} {:>11}",
        "graph", "n", "plan", "rows", "rounds", "inferences", "seconds", "rounds s", "LIPS"
    );
    let devices = dense_devices(options);
    for (graph, ring) in [("ring", Some(options.parts)), ("random", None)] {
        for &n in &options.dense {
            // The dense plan forced, so that every size compares the two plans (by default the
            // engine takes it from 256 constants on).
            let rules = Rules { dense: datalog::Dense::Always, ..dense_rules(n, ring, options.density) };
            let joins = Rules { dense: datalog::Dense::Never, ..rules.clone() };
            let apart = Rules { dense: datalog::Dense::Apart, ..rules.clone() };
            let mut reference: Option<datalog::Evaluation> = None;
            // `ane` joins on `cores`.
            let others = devices.iter().filter(|d| options.joins && *d != "cores" && *d != "ane");
            let plans = std::iter::once(("joins".to_string(), "cores".to_string(), &joins))
                .chain(others.map(|d| (format!("joins {d}"), d.clone(), &joins)))
                .chain([("each value".to_string(), "cores".to_string(), &apart)])
                .chain(devices.iter().map(|d| (format!("dense {d}"), d.clone(), &rules)));
            for (plan, device, rules) in plans {
                let (mut times, mut rounds_times) = (Vec::new(), Vec::new());
                let mut found = None;
                for _ in 0..options.runs {
                    let started = Instant::now();
                    match streamlog_devices::extensions(&device, rules) {
                        Ok(e) => {
                            times.push(started.elapsed().as_secs_f64());
                            rounds_times.push(
                                e.components
                                    .iter()
                                    .flat_map(|c| &c.rounds)
                                    .map(|r| r.time.as_secs_f64())
                                    .sum(),
                            );
                            found = Some(e);
                        }
                        // The joins of a dense relation may exceed the rows a table may have.
                        Err(why)
                            if plan == "joins"
                                && (why.contains("too large") || why.contains("does not fit")) =>
                        {
                            found = None;
                            println!(
                                "  {graph:<7} {n:>6} {plan:<12} the joins exceed the engine's limit on rows: {why}"
                            );
                            break;
                        }
                        // A GPU has less memory.
                        Err(why) if plan.starts_with("joins ") => {
                            found = None;
                            println!("  {graph:<7} {n:>6} {plan:<12} not computed: {why}");
                            break;
                        }
                        Err(why) => return Err(format!("{graph}, n = {n}, {plan}: {why}")),
                    }
                }
                let Some(found) = found else { continue };
                let took = found.components.iter().find_map(|c| c.dense.as_ref());
                if plan.starts_with("dense") && took.is_none() {
                    return Err(format!("{graph}, n = {n}: the dense plan was not taken on `{device}`"));
                }
                match &reference {
                    None => reference = Some(found.clone()),
                    Some(first) if *first != found => {
                        return Err(format!(
                            "{graph}, n = {n}: {plan} gives another relation, rounds or inferences"
                        ));
                    }
                    Some(_) => {}
                }
                let (seconds, rounds_seconds) = (median(times), median(rounds_times));
                let products = took.map(|d| format!("   products on {}", d.products)).unwrap_or_default();
                println!(
                    "  {graph:<7} {n:>6} {plan:<12} {:>12} {:>7} {:>16} {seconds:>9.3} {rounds_seconds:>9.3} {:>11}{products}",
                    grouped(found.ext.values().map(Tuples::len).sum::<usize>() as u64),
                    found.rounds,
                    grouped(found.inferences),
                    rate(found.inferences, seconds),
                );
            }
        }
    }
    Ok(())
}

/// The requests of a batch.
const BATCH: usize = 256;

fn batches(options: &Options) -> Result<(), String> {
    let found = datalog::evaluate(&streamlog_devices::cores(), &closure(options.nodes, options.edges, 1))?;
    let path = Symbol::new("path");
    let rows = found.ext[&path].len();
    let ext = found.ext;
    let rng = &mut Rng::new(0xba7c);
    let request = |k: usize| Request {
        pred: path.clone(),
        args: vec![Arg::Const(constant(k)), Arg::Var(1)],
        project: vec![1],
        template: None,
    };
    let batches: Vec<Vec<Request>> = (0..options.batches)
        .map(|_| (0..BATCH).map(|_| request(rng.below(options.nodes))).collect())
        .collect();
    println!(
        "batches: {} batches of {BATCH} requests `path(k, y)` on ext(path) of {} rows, {} at a time; on a device",
        options.batches,
        grouped(rows as u64),
        options.in_flight
    );
    println!("  {:<8} {:>14} {:>10} {:>14}", "device", "answer rows", "seconds", "requests/s");
    let mut reference: Option<Vec<usize>> = None;
    for device in &devices(options) {
        let engine = streamlog_devices::engine(device, &ext, None)?;
        let (mut times, mut counts) = (Vec::new(), Vec::new());
        for _ in 0..options.runs {
            let started = Instant::now();
            counts = in_flight(engine.as_ref(), &batches, options.in_flight)?;
            times.push(started.elapsed().as_secs_f64());
        }
        // Every device must answer every request with as many rows.
        match &reference {
            None => reference = Some(counts.clone()),
            Some(first) if *first != counts => {
                return Err(format!("`{device}` answers otherwise than `{}`", devices(options)[0]));
            }
            Some(_) => {}
        }
        let seconds = median(times);
        let requests = (options.batches * BATCH) as f64;
        println!(
            "  {device:<8} {:>14} {seconds:>10.3} {:>14}",
            grouped(counts.iter().sum::<usize>() as u64),
            grouped((requests / seconds) as u64)
        );
    }
    Ok(())
}

/// Reads an answer as the task that asked for it does; how many rows it has.
fn read(answer: &Answer) -> usize {
    for i in 0..answer.len() {
        for w in 0..answer.width(i) {
            std::hint::black_box(answer.constant(i, w).into_owned());
        }
    }
    answer.len()
}

/// The batches a thread evaluated: each by its number, with the rows of each answer.
type Done = Vec<(usize, Vec<usize>)>;

/// Evaluates the batches on `n` threads, so that up to `n` are in flight at a time: per
/// request, in the order of the batches, the number of rows of its answer.
fn in_flight(engine: &dyn Engine, batches: &[Vec<Request>], n: usize) -> Result<Vec<usize>, String> {
    let next = AtomicUsize::new(0);
    let parts: Vec<Result<Done, String>> = std::thread::scope(|s| {
        let threads: Vec<_> = (0..n.max(1))
            .map(|_| {
                s.spawn(|| {
                    let mut done = Vec::new();
                    loop {
                        let i = next.fetch_add(1, Ordering::Relaxed);
                        let Some(batch) = batches.get(i) else { return Ok(done) };
                        let answers = engine.evaluate(batch)?;
                        done.push((i, answers.iter().map(read).collect()));
                    }
                })
            })
            .collect();
        threads.into_iter().map(|t| t.join().unwrap_or_else(|p| std::panic::resume_unwind(p))).collect()
    });
    let mut all: Vec<(usize, Vec<usize>)> = Vec::new();
    for part in parts {
        all.extend(part?);
    }
    all.sort_unstable_by_key(|(i, _)| *i);
    Ok(all.into_iter().flat_map(|(_, counts)| counts).collect())
}

/// What rounds and batches take on the members of `xpu`, measured now if `xpu` is to be
/// measured, so that their measurement is not in the time of its first run.
fn xpu_fits(options: &Options) {
    if !devices(options).iter().any(|d| d == "xpu") {
        return;
    }
    for (what, fit) in
        [("a round", streamlog_devices::xpu_rounds()), ("a batch", streamlog_devices::xpu_batches())]
    {
        let sizes: Vec<String> = fit
            .members
            .first()
            .map_or(&[][..], |m| &m.points)
            .iter()
            .map(|(rows, _)| grouped(*rows as u64))
            .collect();
        println!(
            "xpu: milliseconds of {what} of {} rows on its members; measured in {:.3} s",
            sizes.join(", "),
            fit.seconds
        );
        for member in &fit.members {
            let took: Vec<String> = member.points.iter().map(|(_, s)| format!("{:>9.3}", s * 1e3)).collect();
            println!("  {:<8} {}", member.name, took.join(" "));
        }
    }
}

/// Runs the four parts. Status 0; 69 if a device that was named is not on this machine, before
/// anything is measured; 70 if a run did not do what it must.
pub fn bench(options: &Options) -> ExitCode {
    for device in &options.devices {
        if let Err(why) = streamlog_devices::probe(device) {
            eprintln!("streamlog: the device `{device}` cannot be used: {why}");
            return ExitCode::from(crate::EX_UNAVAILABLE);
        }
    }
    println!("StreamLog inference rates; every time is the median of {} runs", options.runs);
    if !options.dense.is_empty() {
        if let Err(why) = dense(options) {
            eprintln!("streamlog: bench: {why}");
            return ExitCode::from(70);
        }
        return ExitCode::SUCCESS;
    }
    xpu_fits(options);
    for part in [top_down, or_parallel, arithmetic, bottom_up, batches] {
        if let Err(why) = part(options) {
            eprintln!("streamlog: bench: {why}");
            return ExitCode::from(70);
        }
    }
    ExitCode::SUCCESS
}
