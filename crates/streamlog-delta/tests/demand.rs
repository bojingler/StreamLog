//! A recursion restricted to the constants that are asked for (`streamlog_delta::demand`): the rows of the part are
//! those that the definition gives for these constants, for random recursions and on every plan.

use std::collections::BTreeMap;
use streamlog_core::{Symbol, Term, Ty};
use streamlog_delta::conformance::Rng;
use streamlog_delta::datalog::{Aggregate, Atom, Dense, Rule, Rules, Slot, evaluate, naive};
use streamlog_delta::device::{COUNT, GREATEST};
use streamlog_delta::restrict::{How, Part, Whole, restrict};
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

/// The rules for the rows of `p` that have one of the constants at the argument.
fn part_of(rules: &Rules, p: &Symbol, g: usize, asked: &[Term]) -> Option<Part> {
    restrict(rules, p, Some((g, asked)), &mut |_, _| true).ok()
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
            let part = part_of(&rules, &p, g, &asked);
            let how = part.as_ref().and_then(|part| part.restricted[&p].how);
            *seen.ways.entry(how).or_default() += 1;
            let Some(part) = part else { continue };
            part.rules.check().expect("rules");
            let what =
                || format!("seed {seed}, program {k}, argument {g}, asked {asked:?}: {:#?}", rules.rules);
            let expected: Vec<Vec<Term>> = whole.iter().filter(|r| asked.contains(&r[g])).cloned().collect();
            seen.with_rows += usize::from(!expected.is_empty());
            let found = naive(&part.rules).expect("the definition").remove(&part.pred);
            assert_eq!(found.as_ref(), Some(&expected), "{how:?}, the definition: {}", what());
            for dense in [Dense::Auto, Dense::Never, Dense::Always, Dense::Apart] {
                let mut rules = part.rules.clone();
                (rules.dense, rules.weigh) = (dense, rng.below(2) == 0);
                rules.wanted = Some([part.pred.clone()].into());
                for (device, found) in [("cpu", evaluate(&Cpu, &rules)), ("cores", evaluate(&cores, &rules))]
                {
                    let found = found.expect("an evaluation").rows().remove(&part.pred);
                    assert_eq!(found.as_ref(), Some(&expected), "{how:?}, {device}, {dense:?}: {}", what());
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
        part_of(&rules, &Symbol::new("p"), g, &[Term::int(1)]).is_none()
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

/// The rows of `r` are asked for by constants. These restrict the recursion below if they are fewer than what the rule says itself;
/// otherwise all of `r` is to be computed, this time or always.
#[test]
fn a_part_by_constants_needs_a_recursion_that_reads_them() {
    let mut rules = Rules::default();
    for (p, columns) in [("e", 2), ("u", 1), ("p", 2), ("r", 2)] {
        rules.arity.insert(Symbol::new(p), columns);
    }
    let table = |rows: &[&[i64]]| -> Vec<Vec<Term>> {
        rows.iter().map(|row| row.iter().map(|n| Term::int(*n)).collect()).collect()
    };
    rules.tables.insert(Symbol::new("e"), table(&[&[1, 2], &[2, 3], &[3, 4]]).into());
    rules.tables.insert(Symbol::new("u"), table(&[&[3], &[4]]).into());
    rules.rules.push(rule(&[X, Y], vec![atom("e", &[X, Y])]));
    rules.rules.push(rule(&[X, Y], vec![atom("e", &[X, Z]), atom("p", &[Z, Y])]));
    let with = |body: Vec<Atom>| {
        let mut rules = rules.clone();
        rules.rules.push(Rule { head: atom("r", &[X, Y]), body });
        rules
    };
    let ask = |rules: &Rules, asked: Option<(usize, &[Term])>, may: bool| {
        let part = restrict(rules, &Symbol::new("r"), asked, &mut |_, _| may);
        part.map(|part| {
            let p = part.restricted[&Symbol::new("p")];
            (p.argument, p.most, part.restricted.contains_key(&Symbol::new("r")))
        })
    };
    let numbers: Vec<Term> = (1..4).map(Term::int).collect();
    let above = with(vec![atom("p", &[X, Y]), atom("u", &[Y])]);
    assert_eq!(ask(&above, Some((0, &numbers[..1])), true), Ok((0, 1, true)), "one constant");
    assert_eq!(ask(&above, None, true), Ok((1, 2, false)), "two rows of `u`");
    assert_eq!(ask(&above, Some((0, &numbers)), true), Err(Whole::Now), "three constants, two rows of `u`");
    assert_eq!(ask(&above, Some((1, &numbers[..1])), true), Ok((1, 1, true)));
    assert_eq!(ask(&above, Some((0, &numbers[..1])), false), Err(Whole::Now), "it is not to be restricted");
    assert_eq!(ask(&above, Some((2, &numbers[..1])), true), Err(Whole::Always), "there is no such argument");
    // Also if it is a predicate between that is not to be restricted, and nobody looks further down.
    let mut between = above.clone();
    between.arity.insert(Symbol::new("m"), 2);
    between.rules.last_mut().expect("the rule of `r`").head.pred = Symbol::new("m");
    between.rules.push(Rule { head: atom("r", &[X, Y]), body: vec![atom("m", &[X, Y])] });
    assert_eq!(ask(&between, Some((0, &numbers[..1])), true), Ok((0, 1, true)));
    assert_eq!(ask(&between, Some((0, &numbers[..1])), false), Err(Whole::Now));
    // The constants say nothing about the recursion here.
    let apart = with(vec![atom("e", &[X, Y]), atom("u", &[Z]), atom("p", &[Z, Z])]);
    assert_eq!(ask(&apart, Some((0, &numbers[..1])), true), Err(Whole::Always));
    assert_eq!(ask(&apart, None, true), Ok((0, 2, false)));
    let none = with(vec![atom("e", &[X, Y])]);
    assert_eq!(ask(&none, Some((0, &numbers[..1])), true), Err(Whole::Always), "no recursion");
    // An instance that is there is read, and next time it may not be.
    let mut given = above.clone();
    given.rules.retain(|r| r.head.pred.as_str() == "r");
    given.given.insert(Symbol::new("p"));
    assert_eq!(ask(&given, Some((0, &numbers[..1])), true), Err(Whole::Now));
}

/// A rule for `head` that reads the recursion `p`, or `m`, which may read it too. The numbers above 16 need columns of numbers.
fn reading(head: &str, i: usize, c: &Term) -> Rule {
    let rule = |vars: &[usize], body: Vec<Atom>| Rule { head: atom(head, vars), body };
    let slots = |p: &str, args: [Slot; 2]| Atom::new(&Symbol::new(p), args.to_vec());
    let constant = || Slot::Const(c.clone());
    let aggregate = |op: u32, atom: Atom, tuple: &[usize]| Atom {
        aggregate: Some(Aggregate { op, result: Slot::Var(W), tuple: tuple.to_vec() }),
        ..atom
    };
    match i {
        0 => rule(&[X, Z], vec![atom("u", &[X]), atom("p", &[X, Z])]),
        1 => rule(&[X, Z], vec![atom("p", &[X, Z]), atom("u", &[Z])]),
        2 => rule(&[X, Z], vec![atom("p", &[X, Y]), atom("e", &[Y, Z])]),
        3 => rule(&[X, Z], vec![atom("e", &[X, Y]), atom("p", &[Y, Z])]),
        4 => rule(&[X, Z], vec![atom("u", &[X]), atom("f", &[X, Z]), not("p", &[X, Z])]),
        5 => rule(&[X, Z], vec![slots("p", [constant(), Slot::Var(X)]), atom("p", &[X, Z])]),
        6 => rule(&[X, Z], vec![atom("e", &[X, Y]), atom("ord::ne", &[X, Y]), atom("p", &[Y, Z])]),
        7 => rule(&[X, Z], vec![atom("m", &[Y, X]), atom("p", &[Y, Z])]),
        8 => rule(&[X, Z], vec![atom("u", &[X]), atom("m", &[X, Z])]),
        9 => rule(&[X, Z], vec![atom("m", &[X, Y]), atom("f", &[Y, Z]), not("b", &[Y, Z])]),
        10 => rule(&[X, Z], vec![atom("p", &[X, Z])]),
        11 => Rule {
            head: slots(head, [constant(), Slot::Var(Z)]),
            body: vec![slots("p", [Slot::Var(Z), constant()])],
        },
        12 => rule(&[X, Z], vec![atom("q", &[X, Y]), atom("p", &[Y, Z])]),
        13 => rule(&[X, Z], vec![atom("u", &[W]), atom("p", &[X, Z])]),
        14 => rule(&[X, Z], vec![atom("p", &[X, Y]), atom("t", &[Y, X, Z]), atom("ord::lt", &[Y, Z])]),
        15 => rule(&[X, Z], vec![atom("u", &[X]), atom("e", &[X, Y]), atom("f", &[Y, Z]), not("m", &[Y, Z])]),
        16 => rule(&[X, W], vec![atom("u", &[X]), aggregate(GREATEST, atom("p", &[X, Y]), &[Y])]),
        17 => rule(&[X, W], vec![atom("u", &[X]), aggregate(COUNT, atom("p", &[X, Y]), &[Y])]),
        18 => rule(&[X, W], vec![atom("u", &[X]), aggregate(COUNT, atom("m", &[Y, Z]), &[Y, Z])]),
        19 => rule(&[X, W], vec![aggregate(COUNT, atom("e", &[Y, Z]), &[Y, Z]), atom("p", &[W, X])]),
        _ => rule(
            &[X, Z],
            vec![
                atom("u", &[X]),
                Atom::new(
                    &Symbol::new("int::add"),
                    vec![Slot::Var(X), Slot::Const(Term::int(1)), Slot::Var(Y)],
                ),
                atom("p", &[Y, Z]),
            ],
        ),
    }
}

/// `r` with rules above the recursion, asked for whole or for some constants: the rows are those of the definition, whichever
/// of the predicates below may be restricted. How often a recursion was, by the constants and by the rules above, and how often not.
fn through(programs: usize, seed: u64) -> [usize; 4] {
    let rng = &mut Rng::new(1000 + seed);
    let r = Symbol::new("r");
    let cores = Cores::with(4, 8);
    let mut seen = [0; 4];
    for k in 0..programs {
        let n = 3 + rng.below(6);
        let typed = rng.below(2) == 0;
        let constants: Vec<Term> = if typed {
            (0..n as i64).map(|i| Term::int(i - 2)).collect()
        } else {
            (0..n).map(|i| Term::constant(&format!("k{i}"), i as u32)).collect()
        };
        let mut rules = program(rng, &constants, typed);
        if rules.arity[&Symbol::new("p")] == 3 {
            continue;
        }
        for p in ["m", "r"] {
            rules.arity.insert(Symbol::new(p), 2);
            if typed {
                rules.types.insert(Symbol::new(p), vec![Ty::Int; 2]);
            }
        }
        let templates = if typed { 21 } else { 17 };
        for (head, most) in [("m", 2), ("r", 2)] {
            for _ in 0..1 + rng.below(most) {
                let mut i = rng.below(templates);
                // `m` reads no `m`.
                while head == "m" && matches!(i, 7 | 8 | 9 | 15 | 18) {
                    i = rng.below(templates);
                }
                rules.rules.push(reading(head, i, &constants[rng.below(n)]));
            }
        }
        rules.check().unwrap_or_else(|e| panic!("{e}: {:#?}", rules.rules));
        let whole = naive(&rules).expect("the definition").remove(&r).expect("r");
        for g in [None, Some(0), Some(1)] {
            let asked: Vec<Term> = (0..1 + rng.below(2)).map(|_| constants[rng.below(n)].clone()).collect();
            // Which predicates may be restricted, all in most cases.
            let mask = if rng.below(4) == 0 { rng.below(8) } else { 7 };
            let mut told = BTreeMap::new();
            let mut may = |p: &Symbol, most: usize| {
                told.insert(p.clone(), most);
                mask & (1 << ["p", "m", "q"].iter().position(|q| *q == p.as_str()).expect("a predicate")) != 0
            };
            let part = restrict(&rules, &r, g.map(|g| (g, &asked[..])), &mut may);
            let what = || format!("seed {seed}, program {k}, {g:?} of {asked:?}: {:#?}", rules.rules);
            let part = match part {
                Ok(part) => part,
                Err(why) => {
                    seen[2 + usize::from(why == Whole::Now)] += 1;
                    continue;
                }
            };
            seen[usize::from(g.is_none())] += 1;
            assert!(part.restricted.values().any(|r| r.how.is_some()), "{}", what());
            let fits = |row: &&Vec<Term>| g.is_none_or(|g| asked.contains(&row[g]));
            let expected: Vec<Vec<Term>> = whole.iter().filter(fits).cloned().collect();
            let mut found = naive(&part.rules).unwrap_or_else(|e| panic!("{e}: {}", what()));
            // As many values as it says at most.
            for (p, restricted) in &part.restricted {
                let asked = Symbol::new(&format!("{p}={}", restricted.argument));
                let values = part.rules.tables.get(&asked).map(|rows| rows.len());
                let values = values.or(found.get(&asked).map(Vec::len)).unwrap_or(0);
                assert!(values <= restricted.most, "{values} values, {restricted:?}: {}", what());
            }
            let rows = found.remove(&part.pred);
            assert_eq!(rows.as_ref(), Some(&expected), "the definition: {}, {:#?}", what(), part.rules.rules);
            for dense in [Dense::Auto, Dense::Apart] {
                let mut rules = part.rules.clone();
                rules.dense = dense;
                rules.wanted = Some([part.pred.clone()].into());
                for (device, found) in [("cpu", evaluate(&Cpu, &rules)), ("cores", evaluate(&cores, &rules))]
                {
                    let found = found.expect("an evaluation").rows().remove(&part.pred);
                    assert_eq!(found.as_ref(), Some(&expected), "{device}, {dense:?}: {}", what());
                }
            }
        }
    }
    seen
}

/// `STREAMLOG_DEVICE_RUNS` times twenty programs from each of four seeds.
#[test]
fn a_recursion_is_restricted_by_the_rules_above_it() {
    let runs = std::env::var("STREAMLOG_DEVICE_RUNS").ok().and_then(|n| n.parse().ok()).unwrap_or(15);
    let mut seen = [0; 4];
    std::thread::scope(|scope| {
        let threads: Vec<_> = (0..4).map(|seed| scope.spawn(move || through(20 * runs, seed))).collect();
        for thread in threads {
            let found = thread.join().unwrap_or_else(|e| std::panic::resume_unwind(e));
            seen.iter_mut().zip(found).for_each(|(sum, n)| *sum += n);
        }
    });
    eprintln!(
        "restricted by constants {}, by the rules {}; never {}, not now {}",
        seen[0], seen[1], seen[2], seen[3]
    );
    assert!(seen[0] > 5 * runs && seen[1] > 5 * runs, "{seen:?}");
}

/// Thousands of predicates above a recursion are gone through in no time to speak of.
#[test]
fn a_long_chain_of_rules_is_gone_through_quickly() {
    let mut rules = Rules::default();
    let name = |i: usize| format!("q{i:05}");
    let n = 3000;
    for (p, columns) in [("e".into(), 2), ("p".into(), 2)].into_iter().chain((0..n).map(|i| (name(i), 2))) {
        rules.arity.insert(Symbol::new(&p), columns);
    }
    rules.tables.insert(Symbol::new("e"), vec![vec![Term::int(1), Term::int(2)]].into());
    rules.rules.push(rule(&[X, Y], vec![atom("e", &[X, Y])]));
    rules.rules.push(rule(&[X, Y], vec![atom("e", &[X, Z]), atom("p", &[Z, Y])]));
    for i in 0..n {
        let below = if i == 0 { "p".into() } else { name(i - 1) };
        rules.rules.push(Rule { head: atom(&name(i), &[X, Y]), body: vec![atom(&below, &[X, Y])] });
    }
    let root = Symbol::new(&name(n - 1));
    let started = std::time::Instant::now();
    let part = restrict(&rules, &root, Some((0, &[Term::int(1)])), &mut |_, _| true).expect("a part");
    let took = started.elapsed();
    assert_eq!(part.restricted.len(), n + 1);
    eprintln!("{took:?}");
    assert!(took.as_millis() < 1500, "{took:?}");
}
