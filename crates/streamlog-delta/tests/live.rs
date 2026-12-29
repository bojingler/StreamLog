//! Relations that follow their facts (`streamlog_delta::live`): after every change each of them has the rows that the definition gives
//! for the tables as they are.

use std::collections::{BTreeMap, BTreeSet};
use streamlog_core::{Symbol, Term, Ty};
use streamlog_delta::conformance::Rng;
use streamlog_delta::datalog::{Aggregate, Atom, Rule, Rules, Slot, naive};
use streamlog_delta::device::{COUNT, LEAST, SUM};
use streamlog_delta::live::{Change, Live};
use streamlog_delta::{Arg, Request};

mod random;
use random::*;

/// All rows of a predicate, as the module gives them.
fn all(live: &mut Live, p: &Symbol, columns: usize) -> Vec<Vec<Term>> {
    let every = || 0..columns;
    let request =
        Request { pred: p.clone(), args: every().map(Arg::Var).collect(), project: every().collect() };
    live.answer(p, &request).rows()
}

/// `program` with `m` and `r` above the recursion.
fn rules(rng: &mut Rng, constants: &[Term], typed: bool) -> Rules {
    let mut rules = program(rng, constants, typed);
    if rules.arity[&Symbol::new("p")] == 3 {
        return rules;
    }
    for p in ["m", "r"] {
        rules.arity.insert(Symbol::new(p), 2);
        if typed {
            rules.types.insert(Symbol::new(p), vec![Ty::Int; 2]);
        }
    }
    let templates = if typed { 21 } else { 17 };
    for head in ["m", "r"] {
        for _ in 0..1 + rng.below(3) {
            let mut i = rng.below(templates);
            while head == "m" && matches!(i, 7 | 8 | 9 | 15 | 18) {
                i = rng.below(templates);
            }
            rules.rules.push(reading(head, i, &constants[rng.below(constants.len())]));
        }
    }
    let c = constants[rng.below(constants.len())].clone();
    further(rng, &mut rules, c, typed);
    rules
}

/// Some of the forms that the other templates lack: aggregates over everything, over a constant and over nothing else, sums, two atoms on
/// one relation and its negation, predicates that call each other, and rules that hold without any row.
fn further(rng: &mut Rng, rules: &mut Rules, c: Term, typed: bool) {
    let of = |op: u32, atom: Atom, result: usize, tuple: &[usize]| Atom {
        aggregate: Some(Aggregate { op, result: Slot::Var(result), tuple: tuple.to_vec() }),
        ..atom
    };
    let with = |p: &str, args: [Slot; 2]| Atom::new(&Symbol::new(p), args.to_vec());
    let is = |c: &Term| Slot::Const(c.clone());
    let mut add = |p: &str, columns: &[Option<Ty>], bodies: Vec<(Vec<Slot>, Vec<Atom>)>| {
        let p = Symbol::new(p);
        rules.arity.insert(p.clone(), columns.len());
        if typed {
            let types = columns.iter().map(|ty| ty.clone().unwrap_or(Ty::Int)).collect();
            rules.types.insert(p.clone(), types);
        }
        rules.rules.extend(bodies.into_iter().map(|(args, body)| Rule { head: Atom::new(&p, args), body }));
    };
    let v = |vars: &[usize]| -> Vec<Slot> { vars.iter().map(|v| Slot::Var(*v)).collect() };
    if rng.below(2) == 0 {
        add(
            "both",
            &[None, None],
            vec![
                (v(&[X, Y]), vec![atom("p", &[X, Y]), atom("p", &[Y, X])]),
                (v(&[X, Z]), vec![atom("e", &[X, Y]), atom("e", &[Y, Z]), not("e", &[X, Z])]),
            ],
        );
        add(
            "one",
            &[None, None],
            vec![(v(&[X, Y]), vec![atom("both", &[X, Y]), not("both", &[Y, Y]), not("b", &[Y, X])])],
        );
    }
    if rng.below(2) == 0 {
        // One row at two atoms, and a third atom whose row comes or goes at another time: each derivation counts once.
        add(
            "beside",
            &[None, None],
            vec![
                (v(&[X, Z]), vec![atom("u", &[X]), atom("e", &[X, Y]), atom("e", &[Y, Z])]),
                (v(&[X, Y]), vec![atom("u", &[X]), atom("u", &[Y]), not("e", &[X, Y]), not("e", &[Y, X])]),
            ],
        );
    }
    if rng.below(2) == 0 {
        // Two predicates that call each other, and one of them itself.
        add(
            "odd",
            &[None, None],
            vec![
                (v(&[X, Y]), vec![atom("e", &[X, Y])]),
                (v(&[X, Z]), vec![atom("even", &[X, Y]), atom("e", &[Y, Z])]),
                (v(&[X, Z]), vec![atom("odd", &[X, Y]), atom("f", &[Y, Z]), not("u", &[Z])]),
            ],
        );
        add(
            "even",
            &[None, None],
            vec![
                (v(&[X, Z]), vec![atom("odd", &[X, Y]), atom("e", &[Y, Z]), atom("ord::ne", &[X, Z])]),
                (vec![is(&c), Slot::Var(X)], vec![atom("u", &[X]), atom("odd", &[X, X])]),
            ],
        );
    }
    add(
        "none",
        &[None],
        vec![
            (vec![is(&c)], vec![Atom { negated: true, ..Atom::new(&Symbol::new("u"), vec![is(&c)]) }]),
            (v(&[X]), vec![atom("f", &[X, Y]), atom("none", &[Y])]),
        ],
    );
    if !typed {
        return;
    }
    add(
        "total",
        &[None],
        vec![
            (v(&[W]), vec![of(COUNT, atom("p", &[X, Y]), W, &[X, Y])]),
            (v(&[W]), vec![of(LEAST, atom("p", &[X, Y]), W, &[Y, X])]),
            (v(&[W]), vec![of(COUNT, with("e", [is(&c), Slot::Var(Y)]), W, &[Y])]),
        ],
    );
    add(
        "sums",
        &[None, None],
        vec![
            (v(&[X, W]), vec![atom("u", &[X]), of(SUM, atom("p", &[X, Y]), W, &[Y])]),
            (v(&[X, W]), vec![atom("e", &[X, Z]), of(SUM, atom("p", &[Y, X]), W, &[Y]), atom("total", &[W])]),
            (v(&[X, W]), vec![atom("f", &[Z, X]), of(LEAST, atom("q", &[X, Y]), W, &[Y]), not("u", &[W])]),
            (v(&[X, X]), vec![atom("u", &[X]), of(COUNT, atom("e", &[X, X]), W, &[]), atom("total", &[W])]),
        ],
    );
}

/// Random programs whose tables change; how many rows were compared, how many changes, how many steps these took, and how many of the
/// programs had a closure of the form of its own.
fn followed(programs: usize, seed: u64) -> [u64; 4] {
    let rng = &mut Rng::new(seed);
    let mut seen = [0; 4];
    for k in 0..programs {
        let n = 2 + rng.below(6);
        let typed = rng.below(2) == 0;
        let constants: Vec<Term> = if typed {
            (0..n as i64).map(|i| Term::int(i - 2)).collect()
        } else {
            (0..n).map(|i| Term::constant(&format!("k{i}"), i as u32)).collect()
        };
        let mut rules = rules(rng, &constants, typed);
        rules.check().unwrap_or_else(|e| panic!("{e}: {:#?}", rules.rules));
        let mut live = Live::new(&rules, u64::MAX).expect("rules that it takes").expect("no limit");
        seen[3] += u64::from(live.closures() > 0);
        for step in 0..12 {
            let expected = naive(&rules).expect("the definition");
            for (p, rows) in &expected {
                let found = all(&mut live, p, rules.arity[p]);
                assert_eq!(found, *rows, "`{p}`, seed {seed}, program {k}, step {step}: {rules:#?}");
                assert_eq!(live.count_of(p), rows.len());
                seen[0] += rows.len() as u64;
            }
            let mut changes = Vec::new();
            let mut tables: BTreeMap<Symbol, Vec<Vec<Term>>> =
                rules.tables.iter().map(|(p, rows)| (p.clone(), rows.to_vec())).collect();
            for (table, rows) in &mut tables {
                let mut there: BTreeSet<Vec<Term>> = rows.iter().cloned().collect();
                for _ in 0..[0, 0, 1, 1, 2, 5][rng.below(6)] {
                    let row: Vec<Term> =
                        (0..rules.arity[table]).map(|_| constants[rng.below(n)].clone()).collect();
                    if !there.remove(&row) {
                        there.insert(row);
                    }
                }
                let before: BTreeSet<Vec<Term>> = rows.iter().cloned().collect();
                let gone = before.difference(&there).cloned().collect();
                let come = there.difference(&before).cloned().collect();
                changes.push(Change { table: table.clone(), gone, come });
                *rows = there.into_iter().collect();
                rows.sort_by(|a, b| streamlog_delta::tuple_cmp(a, b));
            }
            rules.tables = tables.into_iter().map(|(p, rows)| (p, rows.into())).collect();
            live.change(&changes, u64::MAX).expect("no limit");
            seen[1] += 1;
            seen[2] += live.steps();
        }
    }
    seen
}

/// `STREAMLOG_DEVICE_RUNS` times ten programs from each of four seeds, each with twelve changes.
#[test]
fn every_relation_follows_its_facts() {
    let runs = std::env::var("STREAMLOG_DEVICE_RUNS").ok().and_then(|n| n.parse().ok()).unwrap_or(15);
    let mut seen = [0; 4];
    std::thread::scope(|scope| {
        let threads: Vec<_> = (0..4).map(|seed| scope.spawn(move || followed(10 * runs, seed))).collect();
        for thread in threads {
            let found = thread.join().unwrap_or_else(|e| std::panic::resume_unwind(e));
            seen.iter_mut().zip(found).for_each(|(sum, n)| *sum += n);
        }
    });
    let [rows, changes, steps, closures] = seen;
    eprintln!(
        "{rows} rows compared after {changes} changes of {steps} steps; {closures} programs with a closure"
    );
    assert!(rows > 2000 * runs as u64 && closures > 5 * runs as u64, "{seen:?}");
}
