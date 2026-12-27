//! Relation instances that the bulk engine computes on a device (specification v0.12, §3.6;
//! `docs/device-abi.md`, *Instances*): what one computes, another one over the same sets reads
//! on the device, as columns of codes, and it goes with the sets. Every answer here is compared
//! with the one of the engine over rows, whose extensions `relations.rs` computes by terms, on
//! its own and for this request alone.

use std::collections::BTreeSet;
use std::sync::Arc;
use std::sync::atomic::{AtomicBool, AtomicUsize, Ordering::SeqCst};
use streamlog_core::{Program, Symbol, Term};
use streamlog_delta::conformance::Rng;
use streamlog_delta::datalog::Dense;
use streamlog_delta::{
    Arg, ColumnEngine, Cores, Cpu, Demand, Device, Engine, Host, Instance, InstanceRules, Instances,
    Parallel, Request, RowEngine, Rows,
};
use streamlog_pim::relations::Relations;

/// Closures over a set of arcs between names, and questions about them: with a second set,
/// aggregated, negated, joined with tables of the program, `zone` and what it derives, with the
/// closure of a second set of arcs, and with a set of numbers. The names are ranks on the
/// device, so the sets of an instance decide its codes; the numbers stand for themselves.
const SOURCE: &str = "
    :- data arc = arc(string, string).
    :- table zone(-string, -int) = {(\"b\", 1), (\"d\", 2), (\"f\", 1), (\"x9\", 3)}.
    :- table next(-int, -int) = {(1, 2), (2, 3)}.
    :- pred above(-int, -int).
    above(X, Y) :- next(X, Y).
    above(X, Z) :- next(X, Y), above(Y, Z).
    :- pred link(+set(arc), -string, -string).
    link(S, X, Y) :- member(arc(X, Y), S).
    :- pred reach(+set(arc), -string, -string).
    reach(S, X, Y) :- link(S, X, Y).
    reach(S, X, Z) :- link(S, X, Y), reach(S, Y, Z).
    :- pred size(+set(arc), -int).
    size(S, N) :- N = count{X, Y | reach(S, X, Y)}.
    :- pred from(+set(arc), +set(string), -string).
    from(S, Q, Y) :- member(X, Q), reach(S, X, Y).
    :- pred lost(+set(arc), +set(string), -string).
    lost(S, Q, X) :- member(X, Q), not from(S, Q, X).
    :- pred zoned(+set(arc), -string, -int).
    zoned(S, X, U) :- reach(S, X, Y), zone(Y, Z), above(Z, U).
    :- pred both(+set(arc), +set(arc), -string, -string).
    both(S, T, X, Z) :- reach(S, X, Y), reach(T, Y, Z).
    :- pred level(+set(arc), +set(int), -string, -int).
    level(S, L, X, Z) :- member(Z, L), zone(Y, Z), reach(S, X, Y).
    :- ext out : ch(int).
    main :- A = @gpu all(N : size({}, N)), B = @gpu all(Y : from({}, {}, Y)),
        C = @gpu all(Y : lost({}, {}, Y)), D = @gpu all(pair(X, U) : zoned({}, X, U)),
        E = @gpu all(pair(X, Y) : reach({}, X, Y)), F = @gpu all(pair(X, Y) : both({}, {}, X, Y)),
        G = @gpu all(pair(X, Z) : level({}, {}, X, Z)), out ! 0.
";

const QUERIED: [&str; 7] = ["size", "from", "lost", "zoned", "reach", "both", "level"];

fn program(src: &str) -> Program {
    let mut prog = streamlog_syntax::load_kl1(src).unwrap_or_else(|d| panic!("{d:?}"));
    streamlog_check::elaborate(&mut prog).unwrap_or_else(|e| panic!("{e:?}"));
    prog
}

fn relations(prog: &Program) -> Relations {
    let roots: Vec<Symbol> = QUERIED.iter().map(|q| Symbol::new(q)).collect();
    Relations::new(prog, &roots)
}

/// The instances of a program, counting how many were asked for as rules, how many of those
/// read an instance that was there, and how many were computed on the CPU.
struct Counted {
    relations: Relations,
    /// The plan of the rules.
    dense: Dense,
    ruled: AtomicUsize,
    shared: AtomicUsize,
    rows: AtomicUsize,
}

impl Counted {
    fn new(prog: &Program) -> Arc<Counted> {
        let zero = || AtomicUsize::new(0);
        let relations = relations(prog);
        Arc::new(Counted { relations, dense: Dense::Auto, ruled: zero(), shared: zero(), rows: zero() })
    }
}

impl Instances for Counted {
    fn inputs(&self, p: &Symbol) -> Option<Vec<usize>> {
        Instances::inputs(&self.relations, p)
    }
    fn rows(&self, p: &Symbol, vs: &[Term]) -> Result<Rows, String> {
        self.rows.fetch_add(1, SeqCst);
        Instances::rows(&self.relations, p, vs)
    }
    fn rules(
        &self,
        inst: &Instance,
        known: &mut dyn FnMut(&Instance) -> bool,
    ) -> Result<Option<InstanceRules>, String> {
        let mut rules = Instances::rules(&self.relations, inst, known)?;
        rules.iter_mut().for_each(|made| made.rules.dense = self.dense);
        self.ruled.fetch_add(1, SeqCst);
        let given = rules.as_ref().is_some_and(|r| r.given.iter().any(|(_, i)| i.0.as_str() == "reach"));
        self.shared.fetch_add(given as usize, SeqCst);
        Ok(rules)
    }
}

/// A set of names, or of arcs between them; the names are `a` to `h`, so different sets have
/// different names, and the codes of one are not those of another.
fn name(rng: &mut Rng) -> String {
    char::from(b'a' + rng.below(8) as u8).to_string()
}

fn string(s: &str) -> Term {
    Term::Str(s.into())
}

fn arcs(prog: &Program, pairs: &[(String, String)]) -> Term {
    let arc = |(x, y): &(String, String)| {
        streamlog_syntax::parse_value(prog, &format!("arc({x:?}, {y:?})")).unwrap_or_else(|e| panic!("{e:?}"))
    };
    Term::set(pairs.iter().map(arc).collect())
}

/// A request on one of the predicates at the sets, some of its columns constants: `s` and `t`
/// are sets of arcs, `q` one of names and `l` one of numbers.
fn request(rng: &mut Rng, pred: &str, [s, t, q, l]: [&Term; 4]) -> Request {
    let set = |t: &Term| Arg::Const(t.clone());
    let twice = rng.below(3) == 0;
    let mut column = |j: usize, int: bool| match rng.below(4) {
        0 if int => Arg::Const(Term::Int((rng.below(6) as i64).into())),
        0 => Arg::Const(string(&name(rng))),
        _ => Arg::Var(j),
    };
    let args = match pred {
        "size" => vec![set(s), column(1, true)],
        "from" | "lost" => vec![set(s), set(q), column(2, false)],
        "zoned" => vec![set(s), column(1, false), column(2, true)],
        "both" => vec![set(s), set(t), column(2, false), column(3, false)],
        "level" => vec![set(s), set(l), column(2, false), column(3, true)],
        _ => {
            let x = column(1, false);
            // `reach(S, X, X)`, now and then.
            let y = if x == Arg::Var(1) && twice { x.clone() } else { column(2, false) };
            vec![set(s), x, y]
        }
    };
    let project = (0..args.len()).filter(|j| args[*j] == Arg::Var(*j)).collect();
    Request { pred: Symbol::new(pred), args, project }
}

fn compared<D: Device>(device: D, seed: u64, demand: Demand) -> [usize; 5] {
    let prog = program(SOURCE);
    let rng = &mut Rng::new(seed);
    let counted = Counted::new(&prog);
    let engine = ColumnEngine::new(device, &Default::default())
        .unwrap()
        .with_instances(Some(counted.clone()))
        .computing_instances()
        .by_demand(demand);
    let graph = |rng: &mut Rng| {
        let pairs: Vec<_> = (0..rng.below(9)).map(|_| (name(rng), name(rng))).collect();
        arcs(&prog, &pairs)
    };
    let few = |rng: &mut Rng| Term::set((0..rng.below(4)).map(|_| string(&name(rng))).collect());
    let mut graphs: Vec<Term> = (0..2).map(|_| graph(rng)).collect();
    let mut names: Vec<Term> = (0..2).map(|_| few(rng)).collect();
    let few_numbers = |rng: &mut Rng| {
        Term::set((0..rng.below(4)).map(|_| Term::Int((rng.below(5) as i64).into())).collect())
    };
    let mut numbers: Vec<Term> = (0..2).map(|_| few_numbers(rng)).collect();
    let mut nonempty = 0;
    for step in 0..60 {
        // The knowledge changes: a set goes, another one comes.
        match rng.below(8) {
            0 => graphs[rng.below(2)] = graph(rng),
            // Parts are of closures that are not there yet.
            3..6 if demand == Demand::Always => graphs[rng.below(2)] = graph(rng),
            1 => names[rng.below(2)] = few(rng),
            2 => numbers[rng.below(2)] = few_numbers(rng),
            _ => {}
        }
        let batch: Vec<Request> = (0..1 + rng.below(3))
            .map(|_| {
                let closure = demand == Demand::Always && rng.chance(60);
                let pred = if closure { "reach" } else { QUERIED[rng.below(QUERIED.len())] };
                let [s, t, q, l] = [0; 4].map(|_| rng.below(2));
                request(rng, pred, [&graphs[s], &graphs[t], &names[q], &numbers[l]])
            })
            .collect();
        let answers = engine.evaluate(&batch).unwrap_or_else(|e| panic!("seed {seed}, step {step}: {e}"));
        for (request, answer) in batch.iter().zip(&answers) {
            let alone = RowEngine::new(Default::default()).with_instances(Some(Arc::new(relations(&prog))));
            let expected = alone.evaluate(std::slice::from_ref(request)).unwrap().remove(0);
            assert_eq!(*answer, expected, "seed {seed}, step {step}: {request:?}");
            nonempty += usize::from(!answer.is_empty());
        }
        // Two graphs, alone (3) and with two graphs, two sets of names and two of numbers each
        // (2 · (2 + 4 + 2)), and what belongs to a set that went since the last instance was
        // computed; `zone` and `above` are the program's.
        assert!(engine.instances_kept() <= 50, "{} instances kept", engine.instances_kept());
    }
    // With all sets gone, the next instance finds none of them.
    drop((graphs, names, numbers));
    let last = arcs(&prog, &[("x".into(), "y".into())]);
    let ask = request(&mut Rng::new(0), "reach", [&last; 4]);
    engine.evaluate(&[ask]).unwrap();
    let kept = engine.instances_kept();
    assert!(kept <= 3, "{kept} instances kept: more than `reach`, `zone` and `above`");
    assert_eq!(counted.rows.load(SeqCst), 0, "an instance was computed on the CPU");
    let in_part = engine.instances_computed().in_part;
    [counted.ruled.load(SeqCst), counted.shared.load(SeqCst), nonempty, kept, in_part]
}

/// Requests on instances that share sets, in any order, while the sets change: each answer is
/// what the definition gives, whatever was computed before and kept, by whichever codes.
#[test]
fn an_answer_does_not_depend_on_what_other_instances_left_on_the_device() {
    // Whole instances as such small ones always are, and then only what is asked for, wherever that is possible.
    for demand in [Demand::Auto, Demand::Always] {
        let mut total = [0; 5];
        for seed in 0..12 {
            let on_cpu = compared(Cpu, seed, demand);
            // What is computed and what is read is the same on every device.
            assert_eq!(compared(Cores::with(3, 1), seed, demand), on_cpu, "seed {seed}");
            assert_eq!(compared(Parallel(Host), seed, demand), on_cpu, "seed {seed}");
            total.iter_mut().zip(on_cpu).for_each(|(t, n)| *t += n);
        }
        let [ruled, shared, nonempty, _, in_part] = total;
        eprintln!(
            "{ruled} instances computed, {shared} of them from a closure that was there, {in_part} in part"
        );
        assert!(ruled > shared && nonempty > 200, "{total:?}");
        match demand {
            Demand::Always => assert!(in_part > 50 && shared > 100, "{total:?}"),
            _ => assert!(in_part == 0 && shared * 3 > ruled, "{total:?}"),
        }
    }
}

fn engine_on<D: Device>(device: D, prog: &Program) -> (ColumnEngine<D>, Arc<Counted>) {
    let counted = Counted::new(prog);
    let engine = ColumnEngine::new(device, &Default::default()).unwrap();
    (engine.with_instances(Some(counted.clone())).computing_instances(), counted)
}

fn ask(engine: &dyn Engine, pred: &str, sets: &[&Term], columns: usize) -> Vec<Vec<Term>> {
    let n = sets.len();
    let args = sets.iter().map(|s| Arg::Const((*s).clone())).chain((n..n + columns).map(Arg::Var)).collect();
    let request = Request { pred: Symbol::new(pred), args, project: (n..n + columns).collect() };
    engine.evaluate(&[request]).unwrap()[0].rows()
}

fn chain(prog: &Program, names: &[&str]) -> Term {
    let pairs: Vec<_> = names.windows(2).map(|w| (w[0].to_string(), w[1].to_string())).collect();
    arcs(prog, &pairs)
}

/// The closure is computed once for every question about one set of arcs, and what only one of
/// them uses is not kept: `link`, which the closure alone reads.
#[test]
fn a_closure_is_computed_once_for_the_questions_about_it() {
    let prog = program(SOURCE);
    let (engine, counted) = engine_on(Cpu, &prog);
    let s = chain(&prog, &["b", "d", "f"]);
    assert_eq!(ask(&engine, "size", &[&s], 1), [[Term::Int(3.into())]]);
    assert_eq!(engine.instances_kept(), 2, "`size` and `reach`");
    // `a` and `z` are in no arc: they shift the ranks of `b`, `d` and `f`.
    let q = Term::set(["a", "b", "z"].map(string).to_vec());
    assert_eq!(ask(&engine, "from", &[&s, &q], 1), [[string("d")], [string("f")]]);
    assert_eq!(ask(&engine, "lost", &[&s, &q], 1), [[string("a")], [string("b")], [string("z")]]);
    assert_eq!(counted.shared.load(SeqCst), 1, "`lost` reads `from`, and `from` reads `reach`");
    assert_eq!(engine.instances_kept(), 4, "with `from` and `lost`");
    // `reach` itself, which the engine has, is only read.
    let ruled = counted.ruled.load(SeqCst);
    assert_eq!(ask(&engine, "reach", &[&s], 2).len(), 3);
    assert_eq!(counted.ruled.load(SeqCst), ruled);
    let zoned = ask(&engine, "zoned", &[&s], 2);
    let row = |x: &str, u: i64| vec![string(x), Term::Int(u.into())];
    assert_eq!(zoned, [row("b", 2), row("b", 3), row("d", 2), row("d", 3)]);
    assert_eq!(counted.shared.load(SeqCst), 2);
    assert_eq!(engine.instances_kept(), 7, "with `zoned`, and `zone` and `above` of the program");
    // The table and what the program derives of it stay for every set.
    let t = chain(&prog, &["x9", "b"]);
    assert_eq!(ask(&engine, "zoned", &[&t], 2), [row("x9", 2), row("x9", 3)]);
    assert_eq!(engine.instances_kept(), 9, "with `zoned` and `reach` of the second set");
}

/// What is kept for a set holds nothing of another set: the closure of `S`, computed for a
/// question that also names `Q`, does not keep the names that only `Q` has when `Q` is gone.
/// (A name that both have is kept once, by whichever copy, until `S` is gone too.)
#[test]
fn a_kept_instance_keeps_no_constants_of_a_set_that_is_gone() {
    let prog = program(SOURCE);
    let (engine, _) = engine_on(Cpu, &prog);
    let s = chain(&prog, &["b", "d", "f"]);
    let (only_q, both): (Arc<str>, Arc<str>) = ("c".into(), "b".into());
    let (weak_q, weak_both) = (Arc::downgrade(&only_q), Arc::downgrade(&both));
    let q = Term::set(vec![Term::Str(both), Term::Str(only_q)]);
    assert_eq!(ask(&engine, "from", &[&s, &q], 1), [[string("d")], [string("f")]]);
    drop(q);
    // The next instance releases those of `q`.
    assert_eq!(ask(&engine, "size", &[&s], 1), [[Term::Int(3.into())]]);
    assert_eq!(engine.instances_kept(), 2, "`reach` and `size`");
    assert_eq!(weak_q.strong_count(), 0, "a name that only `q` had is still kept");
    assert_eq!(ask(&engine, "reach", &[&s], 2).len(), 3);
    drop(s);
    let t = chain(&prog, &["x", "y"]);
    assert_eq!(ask(&engine, "size", &[&t], 1), [[Term::Int(1.into())]]);
    assert_eq!((weak_both.strong_count(), engine.instances_kept()), (0, 2), "something of `s` is still kept");
}

/// The closures that nobody asked for by name take a bounded room, however many sets a program
/// holds: the ones read last stay, and one that had to go is computed again.
#[test]
fn what_no_request_asked_for_takes_a_bounded_room() {
    let prog = program(SOURCE);
    let counted = Counted::new(&prog);
    let engine = ColumnEngine::new(Cpu, &Default::default()).unwrap();
    // A closure of three arcs in a row has six rows of two columns, after the zeros: 18.
    let engine = engine.with_instances(Some(counted.clone())).computing_instances().keeping_aside(2 * 18);
    let names = ["a", "b", "c", "d", "e", "f", "g", "h"];
    let graphs: Vec<Term> = (0..5).map(|i| chain(&prog, &names[i..i + 4])).collect();
    for s in &graphs {
        assert_eq!(ask(&engine, "size", &[s], 1), [[Term::Int(6.into())]]);
    }
    assert_eq!(engine.instances_kept(), 5 + 2, "every `size`, and two closures");
    let q = Term::set(names.map(string).to_vec());
    let ends = |i: usize| -> Vec<Vec<Term>> { names[i + 1..i + 4].iter().map(|x| vec![string(x)]).collect() };
    // The last closure is there, the first one is not.
    assert_eq!(ask(&engine, "from", &[&graphs[4], &q], 1), ends(4));
    assert_eq!(counted.shared.load(SeqCst), 1);
    assert_eq!(ask(&engine, "from", &[&graphs[0], &q], 1), ends(0));
    assert_eq!(counted.shared.load(SeqCst), 1);
    // Now the closures of the first and the last set are there. One that a request reads by name
    // counts no longer, so another one has room.
    assert_eq!(ask(&engine, "reach", &[&graphs[4]], 2).len(), 6);
    assert_eq!(ask(&engine, "from", &[&graphs[1], &q], 1), ends(1));
    assert_eq!(engine.instances_kept(), 5 + 3 + 3, "`size` and `from`, and three closures");
}

/// A device that fails while `on` is set, at the first join.
struct Failing {
    on: Arc<AtomicBool>,
}

macro_rules! as_cpu {
    ($($name:ident($($arg:ident: $ty:ty),*) -> $out:ty;)*) => {
        $(fn $name(&self, $($arg: $ty),*) -> Result<$out, String> { Cpu.$name($($arg),*) })*
    };
}

type Buffer = Vec<u32>;

impl Device for Failing {
    type Buffer = Buffer;
    fn name(&self) -> &str {
        "failing"
    }
    fn join(
        &self,
        a: &Buffer,
        n: usize,
        b: &Buffer,
        m: usize,
        cols: usize,
    ) -> Result<(Buffer, Buffer, usize), String> {
        if self.on.load(SeqCst) { Err("no join today".into()) } else { Cpu.join(a, n, b, m, cols) }
    }
    as_cpu! {
        upload(data: &[u32]) -> Buffer;
        download(buffer: &Buffer, len: usize) -> Vec<u32>;
        assemble(parts: &[(&Buffer, usize, usize)]) -> Buffer;
        matches(store: &Buffer, plan: &Buffer, pairs: usize) -> Buffer;
        scan(x: &Buffer, n: usize) -> (Buffer, usize);
        compact(flags: &Buffer, positions: &Buffer, n: usize, total: usize) -> Buffer;
        project(store: &Buffer, plan: &Buffer, pairs: &Buffer, found: usize, width: usize) -> Buffer;
        gather(table: &Buffer, rows: usize, cols: usize, index: &Buffer, m: usize) -> Buffer;
        sort(table: &Buffer, rows: usize, cols: usize) -> Buffer;
        unique(table: &Buffer, rows: usize, cols: usize) -> Buffer;
        difference(a: &Buffer, n: usize, b: &Buffer, m: usize, cols: usize) -> Buffer;
        merge(a: &Buffer, n: usize, b: &Buffer, m: usize, cols: usize) -> Buffer;
        filter(table: &Buffer, rows: usize, cols: usize, tests: &[u32]) -> Buffer;
        reduce(table: &Buffer, rows: usize, cols: usize, keys: usize, op: u32, value: usize) -> (Buffer, usize);
        arith(table: &Buffer, rows: usize, cols: usize, op: u32, operands: &[u32]) -> (Buffer, Buffer);
        product(a: &Buffer, b: &Buffer, n: usize) -> Buffer;
    }
}

/// An evaluation that fails is an error of its batch, and the next one computes the instance:
/// nobody waits for what the failed one had claimed, and nothing of it is kept.
#[test]
fn a_failed_evaluation_leaves_nothing_behind() {
    let prog = program(SOURCE);
    let on = Arc::new(AtomicBool::new(true));
    let (engine, _) = engine_on(Failing { on: on.clone() }, &prog);
    let s = chain(&prog, &["b", "d", "f", "a"]);
    let request = |pred: &str| Request {
        pred: Symbol::new(pred),
        args: vec![Arg::Const(s.clone()), Arg::Var(1)],
        project: vec![1],
    };
    for _ in 0..2 {
        let why = engine.evaluate(&[request("size")]).unwrap_err();
        assert!(why.contains("no join today"), "{why}");
        assert_eq!(engine.instances_kept(), 0);
    }
    on.store(false, SeqCst);
    assert_eq!(ask(&engine, "size", &[&s], 1), [[Term::Int(6.into())]]);
}

/// Several threads ask at once about sets they share: each gets its own answer, and every
/// instance is computed once.
#[test]
fn threads_that_ask_at_once_get_their_answers() {
    let prog = program(SOURCE);
    let names = ["a", "b", "c", "d", "e", "f", "g", "h"];
    for round in 0..20 {
        let (engine, counted) = engine_on(Cpu, &prog);
        let graphs: Vec<Term> = (3..7).map(|n| chain(&prog, &names[..n])).collect();
        let q = Term::set(vec![string("b")]);
        std::thread::scope(|scope| {
            for t in 0..8usize {
                let (engine, graphs, q) = (&engine, &graphs, &q);
                scope.spawn(move || {
                    for k in 0..graphs.len() {
                        let i = (k + t + round) % graphs.len();
                        let n = i + 3;
                        if t % 2 == 0 {
                            let pairs = (n * (n - 1) / 2) as i64;
                            assert_eq!(ask(engine, "size", &[&graphs[i]], 1), [[Term::Int(pairs.into())]]);
                        } else {
                            let expected: Vec<Vec<Term>> =
                                names[2..n].iter().map(|x| vec![string(x)]).collect();
                            assert_eq!(ask(engine, "from", &[&graphs[i], q], 1), expected);
                        }
                    }
                });
            }
        });
        // `size`, `from` and `reach` of each graph. Which of the first two computed the closure
        // is a matter of time; that one of them did and the other read it is not.
        assert_eq!(engine.instances_kept(), 3 * graphs.len());
        assert_eq!(engine.instances_computed().on_device, 2 * graphs.len());
        assert!(counted.shared.load(SeqCst) >= graphs.len(), "a closure was computed twice");
    }
}

/// The rules of an instance say which of the instances they compute are worth keeping: those
/// that another one may use. (`size` is asked for; `link` serves `reach` alone; a table is of
/// use to every set.)
#[test]
fn only_what_others_may_use_is_kept_aside() {
    let prog = program(SOURCE);
    let relations = relations(&prog);
    let s = chain(&prog, &["b", "d"]);
    let made = |pred: &str, sets: &[&Term], known: &str| -> (BTreeSet<String>, BTreeSet<String>) {
        let inst = (Symbol::new(pred), sets.iter().map(|s| (*s).clone()).collect());
        let rules = relations.instance_rules(&inst, &mut |i| i.0.as_str() == known).expect("rules");
        assert_eq!(rules.made[0].1, inst, "the instance asked for comes first");
        let names = |of: &[(Symbol, Instance)]| of.iter().map(|(_, i)| i.0.to_string()).collect();
        (names(&rules.made), names(&rules.given))
    };
    let set = |names: &[&str]| names.iter().map(|n| n.to_string()).collect::<BTreeSet<_>>();
    assert_eq!(made("size", &[&s], ""), (set(&["size", "reach"]), set(&[])));
    assert_eq!(made("size", &[&s], "reach"), (set(&["size"]), set(&["reach"])));
    assert_eq!(made("zoned", &[&s], ""), (set(&["zoned", "reach", "zone", "above"]), set(&[])));
    let q = Term::set(vec![string("b")]);
    assert_eq!(made("lost", &[&s, &q], ""), (set(&["lost", "from", "reach"]), set(&[])));
    assert_eq!(made("lost", &[&s, &q], "from"), (set(&["lost"]), set(&["from"])));
}

/// Calls of `member` that ask one set by the same pattern read one table, whatever their variables are
/// called and in whichever order the clause goes on with them; another pattern has a table of its own.
#[test]
fn calls_with_one_pattern_read_one_table() {
    let prog = program(
        "
        :- data arc = arc(int, int).
        :- pred reach(+set(arc), -int, -int).
        reach(S, X, Y) :- member(arc(X, Y), S).
        reach(S, X, Z) :- member(arc(X, Y), S), reach(S, Y, Z).
        reach(S, X, Y) :- member(arc(Y, X), S), not member(arc(X, X), S).
        :- pred loop(+set(arc), +set(arc), -int).
        loop(S, T, X) :- member(arc(X, X), S), member(arc(X, _), T), not member(arc(X, X), T).
        :- ext out : ch(int).
        main :- _A = @gpu all(Y : reach({arc(1, 2)}, 1, Y)),
            _B = @gpu all(X : loop({arc(1, 2)}, {arc(2, 2)}, X)), out ! 0.
        ",
    );
    let relations = Relations::new(&prog, &["reach", "loop"].map(Symbol::new));
    let arcs = |text: &str| streamlog_syntax::parse_value(&prog, text).unwrap();
    let tables = |pred: &str, sets: &[&Term]| {
        let inst = (Symbol::new(pred), sets.iter().map(|s| (*s).clone()).collect());
        let rules = relations.instance_rules(&inst, &mut |_| false).expect("rules").rules;
        let mut rows: Vec<usize> = rules.tables.values().map(|rows| rows.len()).collect();
        rows.sort_unstable();
        rows
    };
    let (s, t) = (arcs("{arc(1, 2), arc(2, 1), arc(2, 3), arc(3, 3)}"), arcs("{arc(1, 1), arc(3, 1)}"));
    assert_eq!(tables("reach", &[&s]), [1, 4], "`arc(X, Y)` and `arc(X, X)` in `S`");
    assert_eq!(tables("loop", &[&s, &t]), [1, 1, 2], "`arc(X, X)` in each set, and `arc(X, _)` in `T`");
    assert_eq!(tables("loop", &[&s, &s]), [1, 4], "one set twice");
}

/// The names of a chain that is long enough for parts of its closure to pay.
fn long() -> Vec<String> {
    (0..200).map(|i| format!("n{i:03}")).collect()
}

fn long_chain(prog: &Program) -> Term {
    let names = long();
    chain(prog, &names.iter().map(String::as_str).collect::<Vec<_>>())
}

/// `reach` at a set, from one name or to one.
fn one(s: &Term, name: &str, argument: usize) -> Request {
    let constant = Arg::Const(string(name));
    let args = if argument == 0 { [constant, Arg::Var(2)] } else { [Arg::Var(1), constant] };
    let args = [Arg::Const(s.clone())].into_iter().chain(args).collect();
    Request { pred: Symbol::new("reach"), args, project: vec![2 - argument] }
}

/// What is computed for one constant is read for it again, and never for another one or for all; and with
/// the set it goes.
#[test]
fn a_part_is_never_taken_for_the_whole() {
    let prog = program(SOURCE);
    let (engine, _) = engine_on(Cpu, &prog);
    let (s, names) = (long_chain(&prog), long());
    let computed = || {
        let computed = engine.instances_computed();
        (computed.on_device, computed.in_part)
    };
    let row = |name: &String| vec![string(name)];
    let from = |i: usize| -> Vec<Vec<Term>> { names[i + 1..].iter().map(row).collect() };
    let to = |i: usize| -> Vec<Vec<Term>> { names[..i].iter().map(row).collect() };
    let answers = |batch: &[Request]| -> Vec<Vec<Vec<Term>>> {
        engine.evaluate(batch).unwrap().iter().map(|answer| answer.rows()).collect()
    };
    assert_eq!(answers(&[one(&s, "n150", 0)]), [from(150)]);
    assert_eq!((computed(), engine.instances_kept(), engine.instances_in_part()), ((1, 1), 0, 1));
    assert_eq!(answers(&[one(&s, "n150", 0), one(&s, "n150", 0)]), [from(150), from(150)]);
    assert_eq!(computed(), (1, 1), "it is there");
    // Another name, one that is in no arc, and the same name at the other argument.
    assert_eq!(answers(&[one(&s, "n150", 0), one(&s, "n199", 0)]), [from(150), vec![]]);
    assert_eq!(answers(&[one(&s, "nobody", 0)]), [Vec::<Vec<Term>>::new()]);
    assert_eq!(answers(&[one(&s, "n150", 1)]), [to(150)]);
    assert_eq!((computed(), engine.instances_kept(), engine.instances_in_part()), ((4, 4), 0, 1));
    // An equal set that another task made is asked about on its own.
    let equal = long_chain(&prog);
    assert_eq!(answers(&[one(&equal, "n150", 0)]), [from(150)]);
    assert_eq!((computed(), engine.instances_in_part()), ((5, 5), 2));
    // All of them, which is then read for every question.
    assert_eq!(ask(&engine, "reach", &[&s], 2).len(), 199 * 200 / 2);
    assert_eq!((computed(), engine.instances_kept()), ((6, 5), 1));
    assert_eq!(answers(&[one(&s, "n020", 0), one(&s, "n020", 1)]), [from(20), to(20)]);
    assert_eq!(answers(&[one(&equal, "n021", 0)]), [from(21)]);
    assert_eq!(computed(), (6, 5));
    // What was asked with a void argument, or for no constant at the same place, is no part.
    let t = long_chain(&prog);
    let nothing = Request { args: vec![Arg::Const(t.clone()), Arg::Void, Arg::Var(2)], ..one(&t, "n001", 0) };
    assert_eq!(answers(&[nothing]), [Vec::<Vec<Term>>::new()]);
    assert_eq!(computed(), (6, 5));
    drop((s, equal, t));
    let t = chain(&prog, &names[..150].iter().map(String::as_str).collect::<Vec<_>>());
    assert_eq!(answers(&[one(&t, "n147", 0)]), [names[148..150].iter().map(row).collect::<Vec<_>>()]);
    assert_eq!(
        (engine.instances_kept(), engine.instances_in_part()),
        (0, 1),
        "of the sets that are gone nothing is"
    );
}

/// From the second question about a set on, its facts stay on the device: nothing is asked of the machine for a further one, also
/// for one about a name that is in no fact, which shifts the ranks of the others.
#[test]
fn further_questions_read_the_facts_on_the_device() {
    let prog = program(SOURCE);
    let names = long();
    for argument in [0, 1] {
        let (engine, counted) = engine_on(Cores::with(3, 1), &prog);
        let engine = engine.by_demand(Demand::Always);
        let s = long_chain(&prog);
        for (k, i) in [150, 20, 199, 0, 77].into_iter().enumerate() {
            let rows = engine.evaluate(&[one(&s, &names[i], argument)]).unwrap()[0].rows();
            let expected = if argument == 0 { &names[i + 1..] } else { &names[..i] };
            assert_eq!(rows, expected.iter().map(|name| vec![string(name)]).collect::<Vec<_>>());
            assert_eq!(counted.ruled.load(SeqCst), 2.min(k + 1), "question {k}");
            assert_eq!(engine.instances_computed().in_part, k + 1);
        }
        for (nobody, k) in [("a", 6), ("n0775", 7), ("z", 8)] {
            assert!(engine.evaluate(&[one(&s, nobody, argument)]).unwrap()[0].is_empty());
            assert_eq!((counted.ruled.load(SeqCst), engine.instances_computed().in_part), (2, k));
        }
        let found = engine.evaluate(&[one(&s, &names[78], argument)]).unwrap()[0].len();
        assert_eq!(found, if argument == 0 { 121 } else { 78 });
    }
}

/// A recursion over a closure that others may use: the closure is kept aside as long as there is room, and the parts of the
/// recursion read it there or compute it again.
#[test]
fn parts_read_another_instance_that_is_there() {
    let prog = program(
        "
        :- data arc = arc(int, int).
        :- pred reach(+set(arc), -int, -int).
        reach(S, X, Y) :- member(arc(X, Y), S).
        reach(S, X, Z) :- member(arc(X, Y), S), reach(S, Y, Z).
        :- pred twice(+set(arc), +set(arc), -int, -int).
        twice(S, T, X, Y) :- member(arc(X, Y), T).
        twice(S, T, X, Z) :- twice(S, T, X, Y), reach(S, Y, Z).
        :- ext out : ch(int).
        main :- _A = @gpu all(Y : reach({arc(1, 2)}, 1, Y)),
            _B = @gpu all(Y : twice({arc(1, 2)}, {arc(1, 2)}, 1, Y)), out ! 0.
        ",
    );
    let relations = Arc::new(Relations::new(&prog, &["reach", "twice"].map(Symbol::new)));
    let set = |pairs: &mut dyn Iterator<Item = (usize, usize)>| {
        let arcs: Vec<String> = pairs.map(|(x, y)| format!("arc({x}, {y})")).collect();
        streamlog_syntax::parse_value(&prog, &format!("{{{}}}", arcs.join(", "))).unwrap()
    };
    // A chain of 40, whose closure has 780 rows, and an arc into it from each of 200 others.
    let s = set(&mut (0..39).map(|i| (i, i + 1)));
    let t = set(&mut (0..200).map(|i| (1000 + i, i % 40)));
    let ask = |engine: &dyn Engine, x: usize| {
        let args = [&s, &t].map(|set| Arg::Const(set.clone())).into_iter();
        let args = args.chain([Arg::Const(Term::int(x as i64)), Arg::Var(3)]).collect();
        let request = Request { pred: Symbol::new("twice"), args, project: vec![3] };
        engine.evaluate(&[request]).unwrap()[0].len()
    };
    for (room, kept) in [(1 << 20, 1), (100, 0)] {
        let engine = ColumnEngine::new(Cpu, &Default::default()).unwrap().keeping_aside(room);
        let engine = engine.with_instances(Some(relations.clone())).computing_instances();
        let engine = engine.by_demand(Demand::Always);
        for i in [3, 17, 39, 85] {
            assert_eq!(ask(&engine, 1000 + i), 40 - i % 40, "{room}");
            assert_eq!(engine.instances_kept(), kept, "the closure of `S`, if there is room for it");
        }
        assert_eq!(engine.instances_computed().in_part, 4);
    }
}

/// The parts of an instance take a bounded room: with more the ones before are forgotten, but not before the batch that needs
/// them is answered.
#[test]
fn a_batch_keeps_the_parts_that_it_needs() {
    let prog = program(SOURCE);
    let (engine, _) = engine_on(Cpu, &prog);
    // Room for one part of 189 rows of two columns, not for a second one.
    let engine = engine.keeping_aside(400);
    let (s, names) = (long_chain(&prog), long());
    let asked = |of: &[usize], in_part: usize| {
        let batch: Vec<Request> = of.iter().map(|i| one(&s, &names[*i], 0)).collect();
        let found: Vec<usize> = engine.evaluate(&batch).unwrap().iter().map(|answer| answer.len()).collect();
        assert_eq!(found, of.iter().map(|i| 199 - i).collect::<Vec<_>>());
        assert_eq!((engine.instances_computed().in_part, engine.instances_kept()), (in_part, 0));
    };
    asked(&[10], 1);
    asked(&[10, 100], 2);
    asked(&[100, 100], 2);
    asked(&[10], 3);
}

/// A program that goes on asking about one set gets the whole at some time: after so many parts as take as long. One that
/// asks for many constants at once gets it then.
#[test]
fn many_questions_about_a_set_are_answered_from_the_whole() {
    let prog = program(SOURCE);
    let names = long();
    for argument in [0, 1] {
        let (engine, _) = engine_on(Cores::with(3, 1), &prog);
        let s = long_chain(&prog);
        for (i, name) in names.iter().enumerate() {
            let rows = engine.evaluate(&[one(&s, name, argument)]).unwrap()[0].len();
            assert_eq!(rows, if argument == 0 { 199 - i } else { i }, "{name}, argument {argument}");
        }
        let computed = engine.instances_computed();
        assert!((2..100).contains(&computed.in_part), "{computed:?}");
        assert_eq!((computed.on_device, engine.instances_kept()), (computed.in_part + 1, 1), "{computed:?}");
        assert_eq!(engine.instances_in_part(), 0, "the parts are not needed any more");

        let (engine, _) = engine_on(Cores::with(3, 1), &prog);
        let batch: Vec<Request> = names[..20].iter().map(|name| one(&s, name, argument)).collect();
        let found: Vec<usize> = engine.evaluate(&batch).unwrap().iter().map(|answer| answer.len()).collect();
        let expected = (0..20).map(|i| if argument == 0 { 199 - i } else { i });
        assert_eq!(found, expected.collect::<Vec<_>>());
        assert_eq!((engine.instances_computed().in_part, engine.instances_kept()), (0, 1));
    }
}

/// `cpu` with room for so many bytes.
struct Cramped(usize);

impl Device for Cramped {
    type Buffer = Buffer;
    fn name(&self) -> &str {
        "cramped"
    }
    fn room(&self) -> Option<usize> {
        Some(self.0)
    }
    as_cpu! {
        upload(data: &[u32]) -> Buffer;
        download(buffer: &Buffer, len: usize) -> Vec<u32>;
        assemble(parts: &[(&Buffer, usize, usize)]) -> Buffer;
        matches(store: &Buffer, plan: &Buffer, pairs: usize) -> Buffer;
        scan(x: &Buffer, n: usize) -> (Buffer, usize);
        compact(flags: &Buffer, positions: &Buffer, n: usize, total: usize) -> Buffer;
        project(store: &Buffer, plan: &Buffer, pairs: &Buffer, found: usize, width: usize) -> Buffer;
        gather(table: &Buffer, rows: usize, cols: usize, index: &Buffer, m: usize) -> Buffer;
        sort(table: &Buffer, rows: usize, cols: usize) -> Buffer;
        unique(table: &Buffer, rows: usize, cols: usize) -> Buffer;
        join(a: &Buffer, n: usize, b: &Buffer, m: usize, cols: usize) -> (Buffer, Buffer, usize);
        difference(a: &Buffer, n: usize, b: &Buffer, m: usize, cols: usize) -> Buffer;
        merge(a: &Buffer, n: usize, b: &Buffer, m: usize, cols: usize) -> Buffer;
        filter(table: &Buffer, rows: usize, cols: usize, tests: &[u32]) -> Buffer;
        reduce(table: &Buffer, rows: usize, cols: usize, keys: usize, op: u32, value: usize) -> (Buffer, usize);
        arith(table: &Buffer, rows: usize, cols: usize, op: u32, operands: &[u32]) -> (Buffer, Buffer);
        product(a: &Buffer, b: &Buffer, n: usize) -> Buffer;
    }
}

/// The rows of a few constants are computed where those of all do not fit on the device, also if they are more than
/// a part is computed for otherwise.
#[test]
fn a_part_that_fits_answers_where_the_whole_does_not() {
    let prog = program(SOURCE);
    let names = long();
    // The closure has 19,900 rows, a table of which takes 20 bytes a row. (The joins ask for the room
    // that is left with far more rows only, and with many threads they are chosen for so few links.)
    let mut counted = Arc::into_inner(Counted::new(&prog)).expect("the only one");
    counted.dense = Dense::Apart;
    let engine = ColumnEngine::new(Cramped(200 << 10), &Default::default()).unwrap();
    let engine = engine.with_instances(Some(Arc::new(counted))).computing_instances();
    let s = long_chain(&prog);
    let batch: Vec<Request> = (0..10).map(|i| one(&s, &names[19 * i], 0)).collect();
    let rows = |engine: &dyn Engine, batch: &[Request]| -> Vec<usize> {
        engine.evaluate(batch).unwrap().iter().map(|answer| answer.len()).collect()
    };
    assert_eq!(rows(&engine, &batch), (0..10).map(|i| 199 - 19 * i).collect::<Vec<_>>());
    assert_eq!((engine.instances_computed().in_part, engine.instances_kept()), (1, 0));
    // It is not tried again.
    for (i, name) in names.iter().enumerate() {
        assert_eq!(rows(&engine, &[one(&s, name, 0)]), [199 - i]);
    }
    assert_eq!((engine.instances_computed().in_part, engine.instances_kept()), (191, 0));
    // All of them were asked for, and that is an error: the engine that stands in computes them.
    let all = Request { args: vec![Arg::Const(s.clone()), Arg::Var(1), Arg::Var(2)], ..one(&s, "n000", 0) };
    let why = engine.evaluate(&[all]).unwrap_err();
    assert!(streamlog_delta::engine::is_a_limit(&why), "{why}");
}

/// Random graphs that are large enough for parts of their closures: one question after the other, alone and several in a
/// batch, from a name, to one, or both, or about all; each answer is that of the engine over rows.
#[test]
fn an_answer_does_not_depend_on_which_parts_are_there() {
    let prog = program(SOURCE);
    let mut in_part = 0;
    for seed in 0..6 {
        let rng = &mut Rng::new(seed);
        let (on_cpu, _) = engine_on(Cpu, &prog);
        let (on_cores, _) = engine_on(Cores::with(3, 1), &prog);
        let (on_host, _) = engine_on(Parallel(Host), &prog);
        let engines: [&dyn Engine; 3] = [&on_cpu, &on_cores, &on_host];
        let reference = RowEngine::new(Default::default()).with_instances(Some(Arc::new(relations(&prog))));
        let of = [60, 90, 150][rng.below(3)];
        let name = |rng: &mut Rng| format!("n{:03}", rng.below(of));
        let graphs: Vec<Term> = (0..3)
            .map(|_| {
                let pairs: Vec<_> = (0..130 + rng.below(100)).map(|_| (name(rng), name(rng))).collect();
                arcs(&prog, &pairs)
            })
            .collect();
        for step in 0..40 {
            let batch: Vec<Request> = (0..1 + rng.below(3) / 2)
                .map(|_| {
                    let mut request = one(&graphs[rng.below(3)], &name(rng), rng.below(2));
                    match rng.below(40) {
                        0 => request.args[1..].clone_from_slice(&[Arg::Var(1), Arg::Var(2)]),
                        1..5 => request.args[1..].fill(Arg::Const(string(&name(rng)))),
                        _ => {}
                    }
                    request.project = (0..3).filter(|j| request.args[*j] == Arg::Var(*j)).collect();
                    request
                })
                .collect();
            let expected = reference.evaluate(&batch).unwrap();
            for engine in engines {
                assert_eq!(engine.evaluate(&batch).unwrap(), expected, "seed {seed}, step {step}: {batch:?}");
            }
        }
        in_part += engines.map(|engine| engine.instances_computed().in_part).iter().sum::<usize>();
    }
    eprintln!("{in_part} parts computed");
    assert!(in_part > 100, "{in_part}");
}

/// Several threads ask at once about one set, for constants and for all.
#[test]
fn threads_that_ask_for_parts_at_once_get_their_answers() {
    let prog = program(SOURCE);
    let names = long();
    for round in 0..5 {
        let (engine, _) = engine_on(Cores::with(3, 1), &prog);
        let s = long_chain(&prog);
        std::thread::scope(|scope| {
            for t in 0..6usize {
                let (engine, s, names) = (&engine, &s, &names);
                scope.spawn(move || {
                    for k in 0..12 {
                        let i = (37 * k + 11 * t + round) % 199;
                        if t == 5 && k == 6 {
                            assert_eq!(ask(engine, "reach", &[s], 2).len(), 19_900);
                        }
                        let found = engine.evaluate(&[one(s, &names[i], t % 2)]).unwrap();
                        assert_eq!(found[0].len(), if t % 2 == 0 { 199 - i } else { i });
                    }
                });
            }
        });
        assert_eq!(engine.instances_kept(), 1, "the whole one");
    }
}
