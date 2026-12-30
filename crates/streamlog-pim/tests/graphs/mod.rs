//! Closures over sets of arcs, and an engine that counts what it asks of the machine: for the tests of relation instances.
#![allow(dead_code)]

use std::sync::Arc;
use std::sync::atomic::{AtomicUsize, Ordering::SeqCst};
use streamlog_core::{Program, Symbol, Term};
use streamlog_delta::conformance::Rng;
use streamlog_delta::datalog::Dense;
use streamlog_delta::{
    Arg, ColumnEngine, Device, Engine, Follow, Instance, InstanceRules, Instances, Request, Rows,
};
use streamlog_pim::relations::Relations;

/// Closures over a set of arcs between names, and questions about them: with a second set,
/// aggregated, negated, joined with tables of the program, `zone` and what it derives, with the
/// closure of a second set of arcs, and with a set of numbers. The names are ranks on the
/// device, so the sets of an instance decide its codes; the numbers stand for themselves.
pub const SOURCE: &str = "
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

pub const QUERIED: [&str; 7] = ["size", "from", "lost", "zoned", "reach", "both", "level"];

pub fn program(src: &str) -> Program {
    let mut prog = streamlog_syntax::load_kl1(src).unwrap_or_else(|d| panic!("{d:?}"));
    streamlog_check::elaborate(&mut prog).unwrap_or_else(|e| panic!("{e:?}"));
    prog
}

pub fn relations(prog: &Program) -> Relations {
    let roots: Vec<Symbol> = QUERIED.iter().map(|q| Symbol::new(q)).collect();
    Relations::new(prog, &roots)
}

/// The instances of a program, counting how many were asked for as rules, how many of those
/// read an instance that was there, and how many were computed on the CPU.
pub struct Counted {
    pub relations: Relations,
    /// The plan of the rules.
    pub dense: Dense,
    pub ruled: AtomicUsize,
    pub shared: AtomicUsize,
    pub rows: AtomicUsize,
}

impl Counted {
    pub fn new(prog: &Program) -> Arc<Counted> {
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
pub fn name(rng: &mut Rng) -> String {
    char::from(b'a' + rng.below(8) as u8).to_string()
}

pub fn string(s: &str) -> Term {
    Term::Str(s.into())
}

pub fn arcs(prog: &Program, pairs: &[(String, String)]) -> Term {
    let arc = |(x, y): &(String, String)| {
        streamlog_syntax::parse_value(prog, &format!("arc({x:?}, {y:?})")).unwrap_or_else(|e| panic!("{e:?}"))
    };
    Term::set(pairs.iter().map(arc).collect())
}

/// A request on one of the predicates at the sets, some of its columns constants: `s` and `t`
/// are sets of arcs, `q` one of names and `l` one of numbers.
pub fn request(rng: &mut Rng, pred: &str, [s, t, q, l]: [&Term; 4]) -> Request {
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
    Request { pred: Symbol::new(pred), args, project, template: None }
}

pub fn engine_on<D: Device>(device: D, prog: &Program) -> (ColumnEngine<D>, Arc<Counted>) {
    let counted = Counted::new(prog);
    let engine = ColumnEngine::new(device, &Default::default()).unwrap();
    // Sets that follow each other are the matter of tests of their own.
    (engine.with_instances(Some(counted.clone())).computing_instances().following(Follow::Never), counted)
}

pub fn ask(engine: &dyn Engine, pred: &str, sets: &[&Term], columns: usize) -> Vec<Vec<Term>> {
    let n = sets.len();
    let args = sets.iter().map(|s| Arg::Const((*s).clone())).chain((n..n + columns).map(Arg::Var)).collect();
    let request =
        Request { pred: Symbol::new(pred), args, project: (n..n + columns).collect(), template: None };
    engine.evaluate(&[request]).unwrap()[0].rows()
}

pub fn chain(prog: &Program, names: &[&str]) -> Term {
    let pairs: Vec<_> = names.windows(2).map(|w| (w[0].to_string(), w[1].to_string())).collect();
    arcs(prog, &pairs)
}

/// The names of a chain that is long enough for parts of its closure to pay.
pub fn long() -> Vec<String> {
    (0..200).map(|i| format!("n{i:03}")).collect()
}

pub fn long_chain(prog: &Program) -> Term {
    let names = long();
    chain(prog, &names.iter().map(String::as_str).collect::<Vec<_>>())
}

/// `reach` at a set, from one name or to one.
pub fn one(s: &Term, name: &str, argument: usize) -> Request {
    let constant = Arg::Const(string(name));
    let args = if argument == 0 { [constant, Arg::Var(2)] } else { [Arg::Var(1), constant] };
    let args = [Arg::Const(s.clone())].into_iter().chain(args).collect();
    Request { pred: Symbol::new("reach"), args, project: vec![2 - argument], template: None }
}
