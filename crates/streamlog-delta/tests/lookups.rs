//! Components that are evaluated by indices (`streamlog_delta::lookups`): the rows, the rounds and the inferences are those of the joins, and the rows
//! those of the definition, for random rules of any form over predicates with one to four arguments.

use std::collections::BTreeMap;
use streamlog_core::{Symbol, Table, Term, Ty};
use streamlog_delta::conformance::Rng;
use streamlog_delta::datalog::{
    Aggregate, Atom, Dense, Evaluation, Rule, Rules, Slot, evaluate, evaluate_within, naive,
};
use streamlog_delta::device::LEAST;
use streamlog_delta::{Cores, Cpu, TOO_LARGE, tuple_cmp};

fn table(rules: &mut Rules, p: &str, columns: usize, typed: bool, rows: Option<Vec<Vec<Term>>>) {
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
}

/// Its square is beyond the numbers of a device, and so may be a sum with it.
const HUGE: i64 = 2_000_000_000;

/// Whether a rule computes with that, so that the joins may be the only way: they know which rows it comes to.
fn huge(rule: &Rule) -> bool {
    rule.body.iter().any(|atom| atom.args.contains(&Slot::Const(Term::int(HUGE))))
}

fn computes(rule: &Rule) -> bool {
    rule.body.iter().any(|atom| {
        ["int::add", "int::sub", "int::mul", "int::div", "int::mod"].contains(&atom.pred.as_str())
    })
}

fn program(rng: &mut Rng, n: usize, recursive: bool) -> Rules {
    let typed = rng.below(2) == 0;
    let constant = |i: usize| match typed {
        true => Term::int(3 * i as i64 - 4),
        false => Term::constant(&format!("k{i:03}"), i as u32),
    };
    let mut rules = Rules::default();
    // Few columns where there are many constants: a product of three columns would have a third of a million rows.
    let most = if n > 20 { 2 } else { 4 };
    let tables: Vec<(String, usize)> =
        (0..3).map(|e| (format!("e{e}"), 1 + rng.below(most + usize::from(n > 20)))).collect();
    let own: Vec<(String, usize)> =
        (0..1 + rng.below(3)).map(|p| (format!("p{p}"), 1 + rng.below(most))).collect();
    for (e, columns) in &tables {
        let rows = (0..if n > 20 { n + rng.below(n) } else { rng.below(4 * n) })
            .map(|_| (0..*columns).map(|_| constant(rng.below(n))).collect());
        table(&mut rules, e, *columns, typed, Some(rows.collect()));
    }
    own.iter().for_each(|(p, columns)| table(&mut rules, p, *columns, typed, None));
    let args = |rng: &mut Rng, columns: usize, variables: usize| -> Vec<Slot> {
        // Mostly each column has a variable of its own.
        let from = rng.below(variables);
        let one = |rng: &mut Rng, j: usize| match rng.below(24) {
            0 => Slot::Const(constant(rng.below(n))),
            1 | 2 => Slot::Var(rng.below(variables)),
            _ => Slot::Var((from + j) % variables),
        };
        (0..columns).map(|j| one(rng, j)).collect()
    };
    let count = own.len();
    for r in 0..2 * count + rng.below(3) {
        let (head, columns) = &own[r % count];
        // Each predicate begins with tables; then each calls the next one, so that they are one component.
        let begins = r < count || !recursive;
        let variables = 2 + rng.below(3);
        let mut body: Vec<Atom> = (0..1 + rng.below(if r < count { 2 } else { 3 }))
            .map(|i| {
                let of = |rng: &mut Rng| {
                    if begins || rng.below(3) > 0 { &tables[rng.below(3)] } else { &own[rng.below(count)] }
                };
                let (p, columns) = if i == 0 && !begins { &own[(r + 1) % count] } else { of(rng) };
                Atom::new(&Symbol::new(p), args(rng, *columns, variables))
            })
            .collect();
        let at = rng.below(body.len());
        body.swap(0, at);
        let bound: Vec<Slot> =
            (body.iter().flat_map(|a| &a.args)).filter(|s| matches!(s, Slot::Var(_))).cloned().collect();
        let some = |rng: &mut Rng, others: usize| match rng.below(others) {
            0 => Slot::Const(constant(rng.below(n))),
            _ if bound.is_empty() => Slot::Const(constant(rng.below(n))),
            _ => bound[rng.below(bound.len())].clone(),
        };
        if rng.below(4) == 0 {
            let (e, columns) = &tables[rng.below(3)];
            let args = (0..*columns).map(|_| some(rng, 9)).collect();
            body.push(Atom { negated: true, ..Atom::new(&Symbol::new(e), args) });
        }
        if rng.below(3) == 0 && !bound.is_empty() {
            let test = ["ord::lt", "ord::le", "ord::eq", "ord::ne"][rng.below(4)];
            body.push(Atom::new(
                &Symbol::new(test),
                vec![bound[rng.below(bound.len())].clone(), some(rng, 4)],
            ));
        }
        let mut head = Atom::new(&Symbol::new(head), (0..*columns).map(|_| some(rng, 30)).collect());
        // Computations, where no recursion is: their result goes to the head, to the next one, or is compared.
        if typed && !recursive && rng.below(2) == 0 {
            let mut operands = bound.clone();
            for k in 0..1 + rng.below(2) {
                let operand = |rng: &mut Rng| match rng.below(6) {
                    0 => Slot::Const(Term::int([0, 0, 1, -2, 7, HUGE][rng.below(6)])),
                    _ if operands.is_empty() => Slot::Const(constant(rng.below(n))),
                    _ => operands[rng.below(operands.len())].clone(),
                };
                let (left, right) = (operand(rng), operand(rng));
                let new = Slot::Var(60 + k);
                let out = match rng.below(5) {
                    0 => operand(rng),
                    1 => Slot::Const(constant(rng.below(n))),
                    _ => new.clone(),
                };
                let op = ["int::add", "int::sub", "int::mul", "int::div", "int::mod"][rng.below(5)];
                if out == new {
                    operands.push(new.clone());
                    head.args[rng.below(*columns)] = new;
                }
                body.push(Atom::new(&Symbol::new(op), vec![left, right, out]));
            }
        }
        // The least value that the last column of a table has beside values known: the joins evaluate that.
        let (e, wide) = &tables[rng.below(3)];
        if r >= count && rng.below(9) == 0 && *wide > 1 && !bound.is_empty() {
            let mut args: Vec<Slot> = (1..*wide).map(|_| some(rng, 30)).collect();
            args.push(Slot::Var(40));
            let aggregate = Some(Aggregate { op: LEAST, result: Slot::Var(50), tuple: vec![40] });
            body.push(Atom { aggregate, ..Atom::new(&Symbol::new(e), args) });
            head.args[rng.below(*columns)] = Slot::Var(50);
        }
        rules.rules.push(Rule { head, body });
    }
    rules
}

/// The rows that a round added to each predicate, and its inferences.
type Round = (Vec<(Symbol, usize)>, u64);

fn rounds(found: &Evaluation) -> Vec<(Vec<Symbol>, Vec<Round>)> {
    let of = |c: &streamlog_delta::datalog::ComponentReport| {
        (c.preds.clone(), c.rounds.iter().map(|round| (round.added.clone(), round.inferences)).collect())
    };
    found.components.iter().map(of).collect()
}

/// `STREAMLOG_DEVICE_RUNS` times forty programs.
#[test]
fn indices_give_the_rows_the_rounds_and_the_inferences_of_the_joins() {
    let runs = std::env::var("STREAMLOG_DEVICE_RUNS").ok().and_then(|n| n.parse().ok()).unwrap_or(15);
    let several = Cores::with(4, 1);
    // By the way that a component with a second round took by itself: joins, row by row, for each value, by matrices or by indices.
    let mut ways: BTreeMap<&str, usize> = BTreeMap::new();
    let (mut taken, mut aggregated, mut first, mut computed, mut beyond, mut rows) = (0, 0, 0, 0, 0, 0);
    for seed in 0..40 * runs {
        let rng = &mut Rng::new(seed);
        let n = [3, 5, 9, 70, 70][rng.below(5)];
        let recursive = rng.below(3) > 0;
        let rules = program(rng, n, recursive);
        rules.check().unwrap_or_else(|e| panic!("seed {seed}: {e}: {:#?}", rules.rules));
        // What would take the joins long is no question of these tests.
        let joins = match evaluate_within(&Cpu, &Rules { dense: Dense::Never, ..rules.clone() }, 60_000) {
            Ok(joins) => joins,
            // A result that no device can hold is never left out: every way says so, and the rows are computed from terms.
            Err(why) if why.contains("32 bits") => {
                for dense in [Dense::Lookups, Dense::Auto] {
                    let found = evaluate(&several, &Rules { dense, ..rules.clone() });
                    let same = found.as_ref().is_err_and(|why| why.contains("32 bits"));
                    assert!(same, "seed {seed}, {dense:?}: {:#?}", rules.rules);
                }
                beyond += 1;
                continue;
            }
            Err(_) => continue,
        };
        if n < 9 {
            let definition = naive(&rules).expect("the definition");
            joins.rows().iter().for_each(|(p, rows)| assert_eq!(*rows, definition[p], "seed {seed}, `{p}`"));
        }
        rows += joins.rows().values().map(Vec::len).sum::<usize>();
        for dense in [Dense::Lookups, Dense::Auto] {
            let rules = Rules { dense, ..rules.clone() };
            for (device, found) in [("cpu", evaluate(&Cpu, &rules)), ("cores", evaluate(&several, &rules))] {
                let what = || format!("seed {seed}, {device}, {dense:?}: {:#?}", rules.rules);
                let found = found.unwrap_or_else(|e| panic!("{e}: {}", what()));
                assert_eq!(found, joins, "{}", what());
                assert_eq!(rounds(&found), rounds(&joins), "{}", what());
                for component in found.components.iter().filter(|c| c.rounds.len() > 1 && device == "cpu") {
                    if !recursive {
                        // An atom beside another one, and nothing aggregated.
                        let heads =
                            rules.rules.iter().filter(|rule| component.preds.contains(&rule.head.pred));
                        let positive = |rule: &&Rule| {
                            let atoms = rule.body.iter().filter(|a| rules.arity.contains_key(&a.pred));
                            atoms.filter(|a| !a.negated && a.aggregate.is_none()).count()
                        };
                        let joins = heads.clone().any(|rule| positive(&rule) > 1);
                        let plain = heads.clone().all(|rule| rule.body.iter().all(|a| a.aggregate.is_none()));
                        // With small pieces the engine asks its sample early, and may find that the indices pay.
                        if dense == Dense::Lookups || !cfg!(small_pieces) {
                            let forced = dense == Dense::Lookups;
                            let expected = forced && joins && plain;
                            if !(expected && heads.clone().any(huge)) {
                                assert_eq!(component.by_index, expected, "{}", what());
                            }
                        }
                        first += usize::from(component.by_index);
                        computed += usize::from(component.by_index && heads.clone().any(computes));
                    } else if dense == Dense::Lookups {
                        // Every recursion of these programs has the form, unless something is aggregated in it.
                        let of = |a: &Atom| component.preds.contains(&a.pred);
                        let aggregates = rules.rules.iter().any(|rule| {
                            of(&rule.head)
                                && rule.body.iter().any(of)
                                && rule.body.iter().any(|a| a.aggregate.is_some())
                        });
                        assert_eq!(component.by_index, !aggregates, "{}", what());
                        taken += usize::from(!aggregates);
                        aggregated += usize::from(aggregates);
                    } else if n > 20 {
                        let way = match () {
                            () if component.by_index => "indices",
                            () if component.by_rows => "row by row",
                            () if component.apart.is_some() => "for each value",
                            () if component.dense.is_some() => "matrices",
                            () => "joins",
                        };
                        *ways.entry(way).or_default() += 1;
                    }
                }
            }
        }
    }
    eprintln!(
        "{taken} recursions by indices, {aggregated} with an aggregate, {first} without recursion, {computed} of them with computations, {beyond} programs beyond 32 bits, {rows} rows; with many constants {ways:?}"
    );
    let runs = runs as usize;
    assert!(
        taken > 10 * runs && aggregated > runs && first > 5 * runs && computed > runs && rows > 1000 * runs
    );
    assert!(ways.get("indices").is_some_and(|n| *n > runs), "{ways:?}");
}

/// The points-to analysis of `examples/knowledge/points-to.kl1` over a program of some size, so that several threads find the same rows, and the
/// order of the atoms changes while the relations grow.
#[test]
fn several_threads_find_each_row_once() {
    let rng = &mut Rng::new(3);
    let (variables, objects, fields) = (3000, 800, 6);
    let mut rules = Rules::default();
    let near = |rng: &mut Rng, x: usize| (x + rng.below(41)).saturating_sub(20).min(variables - 1);
    let row = |values: &[usize]| values.iter().map(|x| Term::int(*x as i64)).collect::<Vec<Term>>();
    let (object, field) = (|i: usize| variables + i, |i: usize| 1_000_000 + i);
    let alloc = (0..objects).map(|i| row(&[rng.below(variables), object(i)])).collect();
    let assign = (0..3300).map(|_| rng.below(variables)).collect::<Vec<_>>();
    let assign = assign.into_iter().map(|x| row(&[x, x.saturating_sub(1 + rng.below(20))])).collect();
    let mut heap = |loads: bool| -> Vec<Vec<Term>> {
        let one = |rng: &mut Rng| {
            let (x, f) = (rng.below(variables), field(rng.below(fields)));
            let y = near(rng, x);
            if loads { row(&[x, y, f]) } else { row(&[x, f, y]) }
        };
        (0..900).map(|_| one(rng)).collect()
    };
    let (load, store) = (heap(true), heap(false));
    for (p, columns, rows) in
        [("alloc", 2, alloc), ("assign", 2, assign), ("load", 3, load), ("store", 3, store)]
    {
        table(&mut rules, p, columns, true, Some(rows));
    }
    table(&mut rules, "pt", 2, true, None);
    table(&mut rules, "hpt", 3, true, None);
    let atom =
        |p: &str, args: &[usize]| Atom::new(&Symbol::new(p), args.iter().map(|v| Slot::Var(*v)).collect());
    rules.rules = vec![
        Rule { head: atom("pt", &[0, 1]), body: vec![atom("alloc", &[0, 1])] },
        Rule { head: atom("pt", &[0, 1]), body: vec![atom("assign", &[0, 2]), atom("pt", &[2, 1])] },
        Rule {
            head: atom("pt", &[0, 1]),
            body: vec![atom("load", &[0, 2, 3]), atom("pt", &[2, 4]), atom("hpt", &[4, 3, 1])],
        },
        Rule {
            head: atom("hpt", &[0, 1, 2]),
            body: vec![atom("store", &[3, 1, 4]), atom("pt", &[3, 0]), atom("pt", &[4, 2])],
        },
    ];
    let joins = evaluate(&Cores::new(), &Rules { dense: Dense::Never, ..rules.clone() }).expect("the joins");
    let rules = Rules { dense: Dense::Lookups, ..rules };
    let found = evaluate(&Cores::new(), &rules).expect("by indices");
    let component = found.components.iter().find(|c| c.preds.len() == 2).expect("both");
    eprintln!(
        "{} rounds, {} inferences, {:?}",
        component.rounds.len(),
        found.inferences,
        component.rounds.iter().map(|r| r.inferences).max()
    );
    assert!(component.by_index && found.inferences > 1_000_000, "{}", found.inferences);
    assert_eq!(found, joins);
    assert_eq!(rounds(&found), rounds(&joins));
    // One row fewer than there are is too few.
    let most = joins.rows().values().map(Vec::len).max().expect("rows");
    assert!(evaluate_within(&Cores::new(), &rules, most - 1).is_err());
}

/// Four columns of seventy thousand constants take 68 bits, so a row is a number of 128: the paths of 14,000 chains with five nodes each, with a
/// start that is named three times.
#[test]
fn rows_wider_than_a_word_are_told_apart() {
    const NODES: usize = 70_000;
    let mut rules = Rules::default();
    let links = (0..NODES).filter(|i| i % 5 != 4).map(|i| vec![Term::int(i as i64), Term::int(i as i64 + 1)]);
    table(&mut rules, "link", 2, true, Some(links.collect()));
    table(&mut rules, "path", 4, true, None);
    let atom =
        |p: &str, args: &[usize]| Atom::new(&Symbol::new(p), args.iter().map(|v| Slot::Var(*v)).collect());
    rules.rules = vec![
        Rule { head: atom("path", &[0, 0, 0, 1]), body: vec![atom("link", &[0, 1])] },
        Rule {
            head: atom("path", &[0, 1, 2, 4]),
            body: vec![atom("path", &[0, 1, 2, 3]), atom("link", &[3, 4])],
        },
    ];
    let joins = evaluate(&Cores::new(), &Rules { dense: Dense::Never, ..rules.clone() }).expect("the joins");
    let rules = Rules { dense: Dense::Lookups, ..rules };
    let found = evaluate(&Cores::new(), &rules).expect("by indices");
    assert!(found.components[0].by_index);
    assert_eq!(joins.rows()[&Symbol::new("path")].len(), NODES / 5 * (4 + 3 + 2 + 1));
    assert_eq!(found, joins);
    assert_eq!(rounds(&found), rounds(&joins));
}

/// A round whose joins find most rows many times over may be too large for the device although the rows are not. Then it begins again by indices.
#[test]
fn a_round_that_is_too_large_for_the_joins_goes_by_indices() {
    // The pairs of numbers with a difference below fifty, for one name, and all that they lead to by squares: so many that the second round is too
    // large, before it can take too long.
    const NODES: usize = 100;
    let mut rules = Rules::default();
    let near = (0..NODES).flat_map(|i| (i..NODES.min(i + 50)).map(move |j| [7, i, j]));
    let row = |row: [usize; 3]| row.map(|i| Term::int(i as i64)).to_vec();
    table(&mut rules, "link", 3, true, Some(near.map(row).collect()));
    table(&mut rules, "path", 3, true, None);
    let atom =
        |p: &str, args: &[usize]| Atom::new(&Symbol::new(p), args.iter().map(|v| Slot::Var(*v)).collect());
    rules.rules = vec![
        Rule { head: atom("path", &[0, 1, 2]), body: vec![atom("link", &[0, 1, 2])] },
        Rule {
            head: atom("path", &[0, 1, 3]),
            body: vec![atom("path", &[0, 1, 2]), atom("path", &[0, 2, 3])],
        },
    ];
    let joining = Rules { dense: Dense::Never, ..rules.clone() };
    let whole = evaluate(&Cpu, &joining).expect("no limit");
    let rows = whole.rows()[&Symbol::new("path")].len();
    assert_eq!(rows, NODES * (NODES + 1) / 2);
    let cores = Cores::with(3, 1);
    // As many rows as there are: the joins would hold each of them several times before they sort them.
    let refused = |found: Result<Evaluation, String>| found.is_err_and(|why| why.contains(TOO_LARGE));
    assert!(refused(evaluate_within(&cores, &joining, rows)));
    let found = evaluate_within(&cores, &rules, rows).expect("by indices");
    assert!(found == whole && rounds(&found) == rounds(&whole) && found.components[0].by_index);
    assert!(refused(evaluate_within(&cores, &rules, rows - 1)));
}

/// Who has a label in common with whom, without recursion: by indices if most pairs have many labels in common, which a sample tells, or if the joins have no memory.
#[test]
fn a_first_round_goes_by_indices_where_most_rows_come_many_times() {
    let atom =
        |p: &str, args: &[usize]| Atom::new(&Symbol::new(p), args.iter().map(|v| Slot::Var(*v)).collect());
    let shared = Rule { head: atom("pair", &[0, 2]), body: vec![atom("has", &[0, 1]), atom("has", &[2, 1])] };
    let program = |nodes: usize, labels: usize, links: usize, recursive: bool| {
        let rng = &mut Rng::new(5);
        let mut rules = Rules::default();
        let has =
            (0..links).map(|_| [rng.below(nodes), rng.below(labels)].map(|i| Term::int(i as i64)).to_vec());
        table(&mut rules, "has", 2, true, Some(has.collect()));
        table(&mut rules, "pair", 2, true, None);
        // Some pairs of their own, whose second name is a node only here: a rule before the one that is too large, whose inferences count once.
        let next = (0..40).map(|i| [i, nodes + i].map(|i| Term::int(i as i64)).to_vec());
        table(&mut rules, "next", 2, true, Some(next.collect()));
        rules.rules.push(Rule { head: atom("pair", &[0, 1]), body: vec![atom("next", &[0, 1])] });
        rules.rules.push(shared.clone());
        if recursive {
            let body = vec![atom("pair", &[0, 1]), atom("next", &[1, 2])];
            rules.rules.push(Rule { head: atom("pair", &[0, 2]), body });
        }
        rules
    };
    let cores = Cores::with(4, 1);
    let mut counts = Vec::new();
    for (nodes, labels, links, by_index) in [(300, 16, 12_000, true), (1500, 1500, 45_000, false)] {
        for recursive in [false, true] {
            let rules = program(nodes, labels, links, recursive);
            let joining = Rules { dense: Dense::Never, ..rules.clone() };
            let joins = evaluate(&cores, &joining).expect("the joins");
            let found = evaluate(&cores, &rules).expect("by itself");
            assert!(found == joins && rounds(&found) == rounds(&joins), "{nodes} {recursive}");
            if recursive {
                continue;
            }
            let rows = joins.rows()[&Symbol::new("pair")].len();
            counts.push((joins.inferences, rows));
            // More pairs than are looked at without asking, whatever the way.
            assert!(joins.inferences > 1 << 20);
            assert_eq!(found.components[0].by_index, by_index, "{counts:?}");
            // As many rows as there are: too few for the joins, and enough for the indices.
            assert!(evaluate_within(&cores, &joining, rows).is_err_and(|why| why.contains(TOO_LARGE)));
            let found = evaluate_within(&cores, &rules, rows).expect("by indices");
            assert!(found == joins && found.components[0].by_index);
            assert!(evaluate_within(&cores, &rules, rows - 1).is_err_and(|why| why.contains(TOO_LARGE)));
        }
    }
    eprintln!("inferences and rows: {counts:?}");
    // What anybody sees: each beginning leads to other rows, and only all together to the same ones again and again.
    let mut rules = Rules::default();
    let ints = |row: [usize; 2]| row.map(|i| Term::int(i as i64)).to_vec();
    table(&mut rules, "at", 2, true, Some((0..150_000).map(|x| ints([x, x % 5000])).collect()));
    let near = (0..5000).flat_map(|y| (0..10).map(move |k| ints([y, (y * 2 + k * 997) % 10_000])));
    table(&mut rules, "near", 2, true, Some(near.collect()));
    table(&mut rules, "seen", 1, true, None);
    rules.rules =
        vec![Rule { head: atom("seen", &[2]), body: vec![atom("at", &[0, 1]), atom("near", &[1, 2])] }];
    let joins = evaluate(&cores, &Rules { dense: Dense::Never, ..rules.clone() }).expect("the joins");
    let found = evaluate(&cores, &rules).expect("by itself");
    assert_eq!((joins.inferences, joins.rows()[&Symbol::new("seen")].len()), (1_500_000, 10_000));
    assert!(found == joins && rounds(&found) == rounds(&joins) && found.components[0].by_index);
}

/// Who shares a label with whom, and the sum of what the label weighs for both: `both(x, z, c) :- has(x, l, a), has(z, l, b), int::add(a, b, c)`. The sum is an atom of
/// a table with a row for each two weights. That most rows come many times shows only if all rows of some `x` are looked at.
#[test]
fn a_computed_value_is_looked_up_where_most_rows_come_many_times() {
    let atom = |p: &str, args: &[usize]| {
        Atom::new(&Symbol::new(p), args.iter().map(|v| Slot::Var(*v)).collect::<Vec<_>>())
    };
    let program = |op: &str, nodes: usize, labels: usize, links: usize, weights: usize| {
        let rng = &mut Rng::new(11);
        let mut rules = Rules::default();
        let row = |rng: &mut Rng| {
            [rng.below(nodes), nodes + rng.below(labels), rng.below(weights)].map(|i| Term::int(i as i64))
        };
        table(&mut rules, "has", 3, true, Some((0..links).map(|_| row(rng).to_vec()).collect()));
        table(&mut rules, "both", 3, true, None);
        let body = vec![atom("has", &[0, 1, 3]), atom("has", &[2, 1, 4]), atom(op, &[3, 4, 5])];
        rules.rules.push(Rule { head: atom("both", &[0, 2, 5]), body });
        rules
    };
    let cores = Cores::with(4, 1);
    // Many times each; about once, since there are many labels; and many times, with more pairs of weights than a table may have.
    for (op, nodes, labels, links, weights, by_index) in [
        ("int::add", 200, 16, 8_000, 3, true),
        ("int::add", 1_500, 1_500, 45_000, 3, false),
        ("int::div", 60, 4, 4_000, 3_000, false),
    ] {
        let rules = program(op, nodes, labels, links, weights);
        let joins = evaluate(&cores, &Rules { dense: Dense::Never, ..rules.clone() }).expect("the joins");
        let found = evaluate(&cores, &rules).expect("by itself");
        let rows = joins.rows()[&Symbol::new("both")].len();
        eprintln!(
            "{} inferences, {rows} rows, by indices: {}",
            joins.inferences, found.components[0].by_index
        );
        assert!(joins.inferences > 1 << 20);
        assert!(found == joins && rounds(&found) == rounds(&joins));
        assert_eq!(found.components[0].by_index, by_index, "{} inferences, {rows} rows", joins.inferences);
        if by_index {
            // Too few rows for the joins are enough for the indices.
            assert!(evaluate_within(&cores, &Rules { dense: Dense::Never, ..rules.clone() }, rows).is_err());
            assert!(evaluate_within(&cores, &rules, rows).expect("by indices") == joins);
        }
    }
}

/// A sum that no device can hold is never left out, or rows would be missing: whoever computes says so, and the rows are then computed from terms. Only what a rule
/// comes to counts, and only the joins know that, so a sum of two weights that never meet changes nothing but the way.
#[test]
fn a_number_beyond_a_device_is_told_and_not_left_out() {
    let atom = |p: &str, args: &[usize]| {
        Atom::new(&Symbol::new(p), args.iter().map(|v| Slot::Var(*v)).collect::<Vec<_>>())
    };
    let cores = Cores::with(4, 1);
    let program = |meet: Option<bool>| {
        let rng = &mut Rng::new(12);
        let mut rules = Rules::default();
        for (p, label) in [("left", 0), ("right", usize::from(meet == Some(false)))] {
            let row = |rng: &mut Rng| [rng.below(200), 1000 + rng.below(16), rng.below(3)];
            let some = (0..8_000).map(|_| row(rng));
            let one = meet.map(|_| [7, 1000 + label, HUGE as usize]);
            let rows = some.chain(one).map(|row| row.map(|i| Term::int(i as i64)).to_vec());
            table(&mut rules, p, 3, true, Some(rows.collect()));
        }
        table(&mut rules, "both", 3, true, None);
        let body = vec![atom("left", &[0, 1, 3]), atom("right", &[2, 1, 4]), atom("int::add", &[3, 4, 5])];
        rules.rules.push(Rule { head: atom("both", &[0, 2, 5]), body });
        rules
    };
    for dense in [Dense::Never, Dense::Lookups, Dense::Auto] {
        let of = |meet| evaluate(&cores, &Rules { dense, ..program(meet) });
        let small = of(None).expect("small sums");
        assert_eq!(small.components[0].by_index, dense != Dense::Never, "{dense:?}");
        let apart = of(Some(false)).expect("two weights that never meet");
        assert!(!apart.components[0].by_index && apart.rows() != small.rows(), "{dense:?}");
        let joins =
            evaluate(&cores, &Rules { dense: Dense::Never, ..program(Some(false)) }).expect("the joins");
        assert!(apart == joins, "{dense:?}");
        let why = of(Some(true)).expect_err("a sum of four thousand million");
        assert!(why.contains("32 bits"), "{dense:?}: {why}");
    }
}
