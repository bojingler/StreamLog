//! A recursion restricted to the constants that are asked for (`streamlog_delta::demand`): the rows of the part are
//! those that the definition gives for these constants, for random recursions and on every plan.

use std::collections::BTreeMap;
use streamlog_core::{Symbol, Term, Ty};
use streamlog_delta::conformance::Rng;
use streamlog_delta::datalog::{Atom, Dense, Rule, Rules, Slot, evaluate, naive};
use streamlog_delta::demand::{How, restrict};
use streamlog_delta::{Cores, Cpu, tuple_cmp};

const X: usize = 0;
const Y: usize = 1;
const Z: usize = 2;
const W: usize = 3;
const N: usize = 4;

fn atom(p: &str, vars: &[usize]) -> Atom {
    Atom::new(&Symbol::new(p), vars.iter().map(|v| Slot::Var(*v)).collect())
}

fn not(p: &str, vars: &[usize]) -> Atom {
    Atom { negated: true, ..atom(p, vars) }
}

fn rule(head: &[usize], body: Vec<Atom>) -> Rule {
    Rule { head: atom("p", head), body }
}

/// The recursive rules over two columns; whether each may be restricted at its first and at its second argument.
fn recursive(i: usize) -> Rule {
    match i {
        0 => rule(&[X, Z], vec![atom("p", &[X, Y]), atom("e", &[Y, Z])]),
        1 => rule(&[X, Y], vec![atom("e", &[X, Z]), atom("p", &[Z, Y])]),
        2 => rule(&[X, Y], vec![atom("f", &[Z, X]), atom("p", &[Z, Y])]),
        3 => rule(&[X, Y], vec![atom("e", &[X, W]), atom("f", &[W, Z]), atom("p", &[Z, Y])]),
        4 => rule(&[X, Y], vec![atom("e", &[X, Z]), atom("ord::ne", &[X, Z]), atom("p", &[Z, Y])]),
        5 => rule(&[X, Z], vec![atom("p", &[X, Y]), atom("e", &[Y, Z]), atom("ord::ne", &[X, Z])]),
        6 => rule(&[X, Z], vec![atom("p", &[X, Y]), atom("p", &[Y, Z])]),
        7 => rule(&[X, Y], vec![atom("e", &[Z, X]), atom("p", &[Z, W]), atom("f", &[W, Y])]),
        8 => rule(&[X, Z], vec![atom("p", &[X, Y]), atom("e", &[Y, Z]), atom("u", &[X])]),
        9 => rule(&[X, Z], vec![atom("p", &[X, Y]), atom("e", &[Y, Z]), not("b", &[Y, Z])]),
        10 => rule(&[X, Z], vec![atom("p", &[X, Y]), atom("p", &[X, W]), atom("t", &[Y, W, Z])]),
        11 => rule(&[X, Y], vec![atom("p", &[Y, X])]),
        12 => rule(&[X, Y], vec![atom("e", &[X, Z]), atom("p", &[Z, Y]), atom("u", &[Y])]),
        13 => rule(&[X, Y], vec![atom("q", &[X, Z]), atom("p", &[Z, Y])]),
        14 => rule(&[X, Z], vec![atom("p", &[X, Y]), atom("q", &[Y, Z])]),
        15 => rule(&[X, Y], vec![atom("p", &[Z, Y]), atom("f", &[X, Z]), not("u", &[Z])]),
        16 => rule(&[X, Y], vec![atom("e", &[X, Z]), atom("p", &[Z, Y]), atom("ord::ne", &[X, Y])]),
        _ => rule(&[X, Y], vec![atom("u", &[X]), atom("p", &[Z, Y])]),
    }
}

fn base(i: usize, c: Term) -> Rule {
    match i {
        0 => rule(&[X, Y], vec![atom("b", &[X, Y])]),
        1 => rule(&[X, Y], vec![atom("e", &[X, Y])]),
        2 => rule(&[X, Y], vec![atom("b", &[X, Y]), atom("u", &[X])]),
        3 => rule(&[X, Y], vec![atom("e", &[X, Z]), atom("f", &[Z, Y])]),
        4 => rule(&[X, X], vec![atom("u", &[X])]),
        5 => rule(&[X, Y], vec![atom("same", &[X, Y])]),
        6 => rule(&[Y, X], vec![atom("e", &[X, Y])]),
        7 => Rule {
            head: Atom::new(&Symbol::new("p"), vec![Slot::Const(c), Slot::Var(Y)]),
            body: vec![atom("u", &[Y])],
        },
        _ => Rule {
            head: Atom::new(&Symbol::new("p"), vec![Slot::Var(Y), Slot::Const(c)]),
            body: vec![atom("u", &[Y])],
        },
    }
}

/// The same with a third column.
fn wide(i: usize) -> Rule {
    match i {
        0 => rule(&[X, Y, N], vec![atom("e", &[X, Z]), atom("p", &[Z, Y, N])]),
        1 => rule(&[X, Y, N], vec![atom("p", &[X, Z, N]), atom("e", &[Z, Y])]),
        2 => rule(&[X, Y, N], vec![atom("p", &[X, Y, Z]), atom("f", &[Z, N])]),
        3 => rule(&[X, Y, N], vec![atom("e", &[X, Z]), atom("p", &[Z, Y, N]), atom("u", &[N])]),
        _ => rule(&[X, Y, N], vec![atom("p", &[X, Z, N]), atom("e", &[Z, Y]), atom("ord::ne", &[X, Y])]),
    }
}

fn program(rng: &mut Rng, constants: &[Term], typed: bool) -> Rules {
    let mut rules = Rules::default();
    let some = |rng: &mut Rng, columns: usize, most: usize| -> Vec<Vec<Term>> {
        let mut rows: Vec<Vec<Term>> = (0..rng.below(most + 1))
            .map(|_| (0..columns).map(|_| constants[rng.below(constants.len())].clone()).collect())
            .collect();
        rows.sort_by(|a, b| tuple_cmp(a, b));
        rows.dedup();
        rows
    };
    let n = constants.len();
    let mut add = |p: &str, columns: usize, rows: Option<Vec<Vec<Term>>>| {
        let p = Symbol::new(p);
        rules.arity.insert(p.clone(), columns);
        if typed {
            rules.types.insert(p.clone(), vec![Ty::Int; columns]);
        }
        if let Some(rows) = rows {
            rules.tables.insert(p, rows.into());
        }
    };
    let e = some(rng, 2, 2 * n);
    // The rows of `e` once more, as a second call of `member` has them, or nearly.
    let mut twice = e.clone();
    if rng.below(3) == 0 {
        twice.pop();
    }
    add("e", 2, Some(e));
    add("same", 2, Some(twice));
    add("f", 2, Some(some(rng, 2, n)));
    add("b", 2, Some(some(rng, 2, n)));
    add("u", 1, Some(some(rng, 1, n)));
    add("t", 3, Some(some(rng, 3, 2 * n)));
    add("q", 2, None);
    let columns = if rng.below(4) == 0 { 3 } else { 2 };
    add("p", columns, None);
    rules.rules.push(Rule { head: atom("q", &[X, Z]), body: vec![atom("e", &[X, Y]), atom("f", &[Y, Z])] });
    // Now and then the closure of `e`, as programs mostly have it.
    if columns == 2 && rng.below(6) == 0 {
        rules.rules.extend([base(1, constants[0].clone()), recursive(rng.below(2))]);
        return rules;
    }
    for _ in 0..1 + rng.below(2) {
        rules.rules.push(if columns == 3 {
            rule(&[X, Y, N], vec![atom("t", &[X, Y, N])])
        } else {
            base(rng.below(9), constants[rng.below(n)].clone())
        });
    }
    for _ in 0..1 + rng.below(2) {
        rules.rules.push(if columns == 3 { wide(rng.below(5)) } else { recursive(rng.below(18)) });
    }
    // The order of the rules says nothing.
    if rng.below(2) == 0 {
        rules.rules.reverse();
    }
    rules
}

/// What came of the random programs from `seed` on.
#[derive(Default)]
struct Seen {
    /// How the recursions were restricted, and how many were not.
    ways: BTreeMap<Option<How>, usize>,
    with_rows: usize,
}

fn compared(programs: usize, seed: u64) -> Seen {
    let rng = &mut Rng::new(seed);
    let p = Symbol::new("p");
    let cores = Cores::with(4, 8);
    let mut seen = Seen::default();
    for k in 0..programs {
        let n = 2 + rng.below(7);
        let typed = rng.below(2) == 0;
        let constants: Vec<Term> = if typed || rng.below(2) == 0 {
            (0..n as i64).map(|i| Term::int(i - 2)).collect()
        } else {
            (0..n).map(|i| Term::constant(&format!("k{i}"), i as u32)).collect()
        };
        let rules = program(rng, &constants, typed);
        rules.check().expect("a program");
        let whole = naive(&rules).expect("the definition").remove(&p).expect("p");
        for g in 0..rules.arity[&p] {
            let mut asked: Vec<Term> =
                (0..1 + rng.below(3)).map(|_| constants[rng.below(n)].clone()).collect();
            if rng.below(4) == 0 {
                // In no fact; and a number that a column of numbers does not hold.
                asked.push(Term::int(if rng.below(2) == 0 { 77 } else { 1_i64 << 40 }));
            }
            let part = restrict(&rules, &p, g, &asked);
            *seen.ways.entry(part.as_ref().map(|part| part.how)).or_default() += 1;
            let Some(part) = part else { continue };
            part.rules.check().expect("rules");
            let what =
                || format!("seed {seed}, program {k}, argument {g}, asked {asked:?}: {:#?}", rules.rules);
            let expected: Vec<Vec<Term>> = whole.iter().filter(|r| asked.contains(&r[g])).cloned().collect();
            seen.with_rows += usize::from(!expected.is_empty());
            let found = naive(&part.rules).expect("the definition").remove(&part.pred);
            assert_eq!(found.as_ref(), Some(&expected), "{:?}, the definition: {}", part.how, what());
            for dense in [Dense::Auto, Dense::Never, Dense::Always, Dense::Apart] {
                let mut rules = part.rules.clone();
                (rules.dense, rules.weigh) = (dense, rng.below(2) == 0);
                rules.wanted = Some([part.pred.clone()].into());
                for (device, found) in [("cpu", evaluate(&Cpu, &rules)), ("cores", evaluate(&cores, &rules))]
                {
                    let found = found.expect("an evaluation").rows().remove(&part.pred);
                    assert_eq!(
                        found.as_ref(),
                        Some(&expected),
                        "{:?}, {device}, {dense:?}: {}",
                        part.how,
                        what()
                    );
                }
            }
        }
    }
    seen
}

/// `STREAMLOG_DEVICE_RUNS` times ten programs from each of four seeds.
#[test]
fn a_part_has_the_rows_that_the_definition_gives_for_the_constants() {
    let runs = std::env::var("STREAMLOG_DEVICE_RUNS").ok().and_then(|n| n.parse().ok()).unwrap_or(15);
    let mut ways: BTreeMap<Option<How>, usize> = BTreeMap::new();
    let mut with_rows = 0;
    let found: Vec<Seen> = std::thread::scope(|scope| {
        let threads: Vec<_> = (0..4).map(|seed| scope.spawn(move || compared(10 * runs, seed))).collect();
        threads
            .into_iter()
            .map(|thread| thread.join().unwrap_or_else(|e| std::panic::resume_unwind(e)))
            .collect()
    });
    for seen in found {
        with_rows += seen.with_rows;
        seen.ways.into_iter().for_each(|(way, n)| *ways.entry(way).or_default() += n);
    }
    eprintln!("{ways:?}, {with_rows} parts with rows");
    for way in [None, Some(How::Keeps), Some(How::Changes), Some(How::Both), Some(How::Closure)] {
        assert!(ways.get(&way).is_some_and(|n| *n > 2 * runs / 3), "{way:?}: {ways:?}");
    }
    assert!(with_rows > 20 * runs, "{with_rows} parts with rows");
}

/// Rules that are no recursion of the forms are left to the whole.
#[test]
fn what_has_another_form_is_computed_whole() {
    let mut rules = Rules::default();
    for (p, columns) in [("e", 2), ("p", 2), ("q", 2)] {
        rules.arity.insert(Symbol::new(p), columns);
    }
    rules.tables.insert(Symbol::new("e"), vec![vec![Term::int(1), Term::int(2)]].into());
    let refused = |body: Vec<Vec<Atom>>, g: usize| {
        let mut rules = rules.clone();
        rules.rules.push(rule(&[X, Y], vec![atom("e", &[X, Y])]));
        rules.rules.extend(body.into_iter().map(|body| rule(&[X, Y], body)));
        rules.rules.push(Rule { head: atom("q", &[X, Y]), body: vec![atom("p", &[X, Y])] });
        restrict(&rules, &Symbol::new("p"), g, &[Term::int(1)]).is_none()
    };
    assert!(refused(vec![], 0), "no recursion");
    assert!(refused(vec![vec![atom("e", &[X, Z]), atom("q", &[Z, Y])]], 0), "through another predicate");
    assert!(
        refused(vec![vec![atom("e", &[X, Z]), atom("p", &[Z, W]), atom("e", &[W, Y])]], 0),
        "both change"
    );
    assert!(refused(vec![vec![atom("p", &[X, Z]), atom("p", &[Z, Y])]], 0), "twice");
    assert!(refused(vec![vec![atom("e", &[X, X]), atom("p", &[Z, Y])]], 0), "to every constant");
    // The one keeps the argument and reads it, so the steps of the other cannot go first.
    let reading = vec![atom("p", &[X, Z]), atom("e", &[Z, Y]), atom("e", &[X, X])];
    assert!(refused(vec![reading, vec![atom("e", &[X, Z]), atom("p", &[Z, Y])]], 0), "they do not commute");
    assert!(refused(vec![vec![atom("p", &[X, Z]), atom("e", &[Z, Y])]], 2), "there is no such argument");
    assert!(!refused(vec![vec![atom("p", &[X, Z]), atom("e", &[Z, Y])]], 0));
    assert!(!refused(vec![vec![atom("p", &[X, Z]), atom("e", &[Z, Y])]], 1));
}
