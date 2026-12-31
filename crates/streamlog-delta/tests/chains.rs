//! Components of binary predicates that are evaluated row by row (`streamlog_delta::chains`): the rows, the rounds and the inferences are those of the
//! joins, and the rows those of the definition, for random rules whose bodies are chains, and for some that are not quite.

use std::collections::BTreeMap;
use streamlog_core::{Symbol, Table, Term, Ty};
use streamlog_delta::conformance::Rng;
use streamlog_delta::datalog::{
    Aggregate, Atom, Dense, Evaluation, Rule, Rules, Slot, evaluate, evaluate_within, naive,
};
use streamlog_delta::device::LEAST;
use streamlog_delta::{Cores, Cpu, TOO_LARGE, tuple_cmp};

/// What is wrong with a rule for being a chain, if something is.
const FLAWS: usize = 10;

fn program(rng: &mut Rng, n: usize, preds: usize, flawed: bool) -> Rules {
    let typed = rng.below(2) == 0;
    let constant = |i: usize| match typed {
        true => Term::int(3 * i as i64 - 4),
        false => Term::constant(&format!("k{i:03}"), i as u32),
    };
    let mut rules = Rules::default();
    let mut declare = |p: &str, columns: usize, rows: Option<Vec<Vec<Term>>>| {
        let p = Symbol::new(p);
        rules.arity.insert(p.clone(), columns);
        if typed {
            rules.types.insert(p.clone(), vec![Ty::Int; columns]);
        }
        if let Some(mut rows) = rows {
            rows.sort_by(|a, b| tuple_cmp(a, b));
            rows.dedup();
            rules.tables.insert(p, Table::from(rows).into());
        }
    };
    let some = |rng: &mut Rng, columns: usize, most: usize| -> Vec<Vec<Term>> {
        let row = |rng: &mut Rng| (0..columns).map(|_| constant(rng.below(n))).collect();
        (0..rng.below(most + 1)).map(|_| row(rng)).collect()
    };
    for (p, columns) in [("e", 2), ("f", 2), ("t", 3), ("u", 1)] {
        // The joins take half a minute for some program with as many rows as constants, if those are many.
        let rows = some(rng, columns, if n > 20 { n / 2 } else { n });
        declare(p, columns, Some(rows));
    }
    let names: Vec<String> = (0..preds).map(|p| format!("p{p}")).collect();
    names.iter().for_each(|p| declare(p, 2, None));
    let atom = |p: &str, args: Vec<Slot>| Atom::new(&Symbol::new(p), args);
    let v = Slot::Var;
    // How each predicate begins.
    for p in &names {
        let body = match rng.below(4) {
            0 => vec![atom("e", vec![v(0), v(1)])],
            1 => vec![atom("f", vec![v(1), v(0)]), atom("u", vec![v(0)])],
            2 => vec![atom("t", vec![v(0), v(2), v(1)])],
            _ => vec![atom("e", vec![v(0), v(2)]), atom("e", vec![v(1), v(2)])],
        };
        rules.rules.push(Rule { head: atom(p, vec![v(0), v(1)]), body });
        if rng.below(4) == 0 {
            rules.rules.push(Rule { head: atom(p, vec![v(0), v(0)]), body: vec![atom("u", vec![v(0)])] });
        }
    }
    let count = preds + rng.below(3);
    let flaw = if flawed { Some((rng.below(count), rng.below(FLAWS))) } else { None };
    for r in 0..count {
        // From the variable 0 over 10, 11, ... to 1; further variables from 20 on.
        let length = 1 + rng.below(4);
        let at = |i: usize| {
            if i == 0 {
                0
            } else if i == length {
                1
            } else {
                9 + i
            }
        };
        // Each predicate calls the next one somewhere, so that they are one component.
        let call = rng.below(length);
        let mut body: Vec<Atom> = Vec::new();
        for i in 0..length {
            let (a, b) = (v(at(i)), v(at(i + 1)));
            let ends =
                if rng.below(3) == 0 { vec![b.clone(), a.clone()] } else { vec![a.clone(), b.clone()] };
            if i == call || rng.below(3) == 0 {
                let p = if i == call { (r + 1) % preds } else { rng.below(preds) };
                body.push(atom(&names[p], ends));
                continue;
            }
            match rng.below(6) {
                0 | 1 => body.push(atom("e", ends)),
                2 => body.push(atom("f", ends)),
                3 => {
                    body.push(atom("e", vec![a.clone(), b.clone()]));
                    body.push(atom("ord::lt", vec![a, b]));
                }
                4 => body.push(atom("t", vec![b, v(20 + i), a])),
                _ => body.push(atom("t", vec![a, Slot::Const(constant(rng.below(n))), b])),
            }
        }
        if rng.below(4) == 0 {
            body.push(atom("ord::ne", vec![v(0), v(1)]));
        }
        let mut head = vec![v(0), v(1)];
        if let Some((_, flaw)) = flaw.filter(|(of, _)| *of == r) {
            let own = body.iter().position(|a| a.pred.as_str().starts_with('p')).expect("the call");
            match flaw {
                0 => head = vec![v(0), v(0)],
                1 => head[1] = Slot::Const(constant(0)),
                2 => body.push(atom("u", vec![v(0)])),
                3 => body.push(Atom { negated: true, ..atom("f", vec![v(0), v(1)]) }),
                4 => body.push(atom("ord::le", vec![v(0), v(1)])),
                // A part that has nothing to do with the chain, and one that hangs on it.
                5 => body.push(atom("e", vec![v(30), v(31)])),
                6 => body.push(atom("t", vec![v(0), v(30), v(31)])),
                7 => body[own].args[0] = Slot::Const(constant(0)),
                8 => body.push(atom("e", vec![v(1), v(0)])),
                // The end is no constant of the last atom, but the least of them.
                _ => {
                    body.retain(|a| a.args.iter().all(|s| *s != v(1)));
                    let from = body
                        .iter()
                        .flat_map(|a| &a.args)
                        .filter(|s| matches!(s, Slot::Var(10..=19)))
                        .max_by_key(|s| format!("{s:?}"));
                    let from = from.cloned().unwrap_or(v(0));
                    let aggregate = Some(Aggregate { op: LEAST, result: v(1), tuple: vec![40] });
                    body.push(Atom { aggregate, ..atom("e", vec![from, v(40)]) });
                }
            }
            // A constant or an aggregate may have left a variable of the head without an atom.
            let binds = |a: &Atom, w: &Slot| match &a.aggregate {
                Some(aggregate) => aggregate.result == *w,
                None => !a.negated && !a.pred.as_str().starts_with("ord") && a.args.contains(w),
            };
            for w in [v(0), v(1)] {
                if head.contains(&w) && !body.iter().any(|a| binds(a, &w)) {
                    body.push(atom("u", vec![w]));
                }
            }
        }
        // The order of the atoms says nothing; the tests stay behind them.
        let (tests, mut atoms): (Vec<Atom>, Vec<Atom>) = body
            .into_iter()
            .partition(|a| a.negated || a.aggregate.is_some() || a.pred.as_str().starts_with("ord"));
        for i in (1..atoms.len()).rev() {
            atoms.swap(i, rng.below(i + 1));
        }
        atoms.extend(tests);
        rules.rules.push(Rule { head: atom(&names[r % preds], head), body: atoms });
    }
    rules
}

/// The rows that a round added to each predicate, and its inferences.
type Round = (Vec<(Symbol, usize)>, u64);

/// What each component did in each round.
fn rounds(found: &Evaluation) -> Vec<(Vec<Symbol>, Vec<Round>)> {
    let of = |c: &streamlog_delta::datalog::ComponentReport| {
        (c.preds.clone(), c.rounds.iter().map(|round| (round.added.clone(), round.inferences)).collect())
    };
    found.components.iter().map(of).collect()
}

/// `STREAMLOG_DEVICE_RUNS` times thirty programs.
#[test]
fn chains_give_the_rows_the_rounds_and_the_inferences_of_the_joins() {
    let runs = std::env::var("STREAMLOG_DEVICE_RUNS").ok().and_then(|n| n.parse().ok()).unwrap_or(15);
    let several = Cores::with(4, 1);
    // By the number of predicates of a component that went row by row; how many flawed ones did, and how many went on with the joins.
    let mut taken: BTreeMap<usize, usize> = BTreeMap::new();
    let (mut rows, mut flawed_taken, mut joined) = (0, 0, 0);
    for seed in 0..30 * runs {
        let rng = &mut Rng::new(seed);
        // A flaw may be a product of all rows: with few constants only.
        let flawed = rng.below(3) == 0;
        let n = [3, 6, 6, 12, 12, if flawed { 12 } else { 70 }][rng.below(6)];
        let preds = 1 + rng.below(3);
        let rules = program(rng, n, preds, flawed);
        rules.check().unwrap_or_else(|e| panic!("seed {seed}: {e}: {:#?}", rules.rules));
        let joins = evaluate(&Cpu, &Rules { dense: Dense::Never, ..rules.clone() }).expect("the joins");
        if n < 10 {
            let definition = naive(&rules).expect("the definition");
            joins.rows().iter().for_each(|(p, rows)| assert_eq!(*rows, definition[p], "seed {seed}, `{p}`"));
        }
        for dense in [Dense::Chains, Dense::Auto] {
            let by_rows = Rules { dense, ..rules.clone() };
            for (device, found) in
                [("cpu", evaluate(&Cpu, &by_rows)), ("cores", evaluate(&several, &by_rows))]
            {
                let what = || format!("seed {seed}, {device}, {dense:?}: {:#?}", rules.rules);
                let found = found.unwrap_or_else(|e| panic!("{e}: {}", what()));
                assert_eq!(found, joins, "{}", what());
                assert_eq!(rounds(&found), rounds(&joins), "{}", what());
                if dense == Dense::Auto || device == "cores" {
                    continue;
                }
                for component in &found.components {
                    let size = component.preds.len();
                    let went_on = component.rounds.len() > 1;
                    match (component.by_rows, flawed) {
                        (true, false) => *taken.entry(size).or_default() += 1,
                        (true, true) => flawed_taken += 1,
                        // Without a flaw every component that has a second round goes row by row.
                        (false, false) => assert!(!went_on, "{}", what()),
                        (false, true) => joined += usize::from(went_on),
                    }
                }
                rows += found.rows().values().map(Vec::len).sum::<usize>();
            }
        }
    }
    eprintln!(
        "row by row, by the predicates: {taken:?}; flawed {flawed_taken}, with joins {joined}; {rows} rows"
    );
    let runs = runs as usize;
    assert!((1..=3).all(|size| taken.get(&size).is_some_and(|n| *n > runs)), "{taken:?}");
    assert!(joined > 2 * runs && rows > 500 * runs, "{joined} {rows}");
}

/// A round whose joins find most rows many times over may be too large for the device although the rows are not. Then it begins again row by row.
#[test]
fn a_round_that_is_too_large_for_the_joins_goes_row_by_row() {
    // p(x, z) :- q(x, y), q(y, z). q is p, p is q, and q is first the pairs of numbers with a difference below `span`, on a line or on a ring:
    // so many that the second round is too large, before it can take too long.
    let near = |n: usize, span: usize, ring: bool| {
        let mut rules = Rules::default();
        let of =
            |p: &str, args: [u32; 2]| Atom::new(&Symbol::new(p), args.map(|v| Slot::Var(v as _)).to_vec());
        for p in ["e", "p", "q"] {
            rules.arity.insert(Symbol::new(p), 2);
        }
        let constant = |i: usize| Term::constant(&format!("k{i:03}"), i as u32);
        let pairs = (0..n).flat_map(|i| {
            (i..i + span).filter(move |j| ring || *j < n).map(move |j| vec![constant(i), constant(j % n)])
        });
        let mut pairs: Vec<Vec<Term>> = pairs.collect();
        pairs.sort_by(|a, b| tuple_cmp(a, b));
        rules.tables.insert(Symbol::new("e"), Table::from(pairs).into());
        for (head, body) in [
            (of("q", [0, 1]), vec![of("e", [0, 1])]),
            (of("q", [0, 1]), vec![of("p", [0, 1])]),
            // What this one derives does not count twice if the next one is too large.
            (of("p", [0, 1]), vec![of("q", [0, 1])]),
            (of("p", [0, 1]), vec![of("q", [0, 2]), of("q", [2, 1])]),
        ] {
            rules.rules.push(Rule { head, body });
        }
        rules
    };
    let ways = |rules: &Rules, limit| {
        [Dense::Never, Dense::Auto]
            .map(|dense| evaluate_within(&Cores::with(3, 1), &Rules { dense, ..rules.clone() }, limit))
    };
    let rows = 100 * 101 / 2;
    // As many rows as there are: the joins would hold each pair several times before they sort them. With 50 one join is too large, with 6 it
    // is what all of them have found.
    for span in [6, 50] {
        let rules = near(100, span, false);
        let whole = evaluate(&Cpu, &Rules { dense: Dense::Never, ..rules.clone() }).expect("no limit");
        assert_eq!(whole.rows()[&Symbol::new("p")].len(), rows);
        let [joins, auto] = ways(&rules, rows);
        assert!(joins.expect_err("the joins").contains(TOO_LARGE));
        let auto = auto.expect("row by row");
        assert!(auto == whole && rounds(&auto) == rounds(&whole), "{span}");
        assert!(auto.components.iter().any(|component| component.by_rows));
        // One less is too few for either way.
        let refused = ways(&rules, rows - 1).map(|way| way.expect_err("a row more"));
        assert!(refused.iter().all(|why| why.contains(TOO_LARGE)));
    }
    // With few constants there is only one way, and it may have as many pairs as it takes.
    assert!(
        ways(&near(30, 50, false), 30 * 31 / 2)
            .into_iter()
            .all(|way| way.expect_err("joins").contains(TOO_LARGE))
    );
    for (n, by_rows) in [(60, false), (100, true)] {
        let [joins, auto] = ways(&near(n, 50, true), usize::MAX).map(|way| way.expect("no limit"));
        assert!(
            auto == joins && rounds(&auto) == rounds(&joins) && auto.rows()[&Symbol::new("p")].len() == n * n
        );
        assert_eq!(auto.components.iter().any(|component| component.by_rows), by_rows);
    }
}
