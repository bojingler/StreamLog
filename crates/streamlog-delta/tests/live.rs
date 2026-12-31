//! Relations that follow their facts (`streamlog_delta::live`): after every change each of them has the rows that the definition gives
//! for the tables as they are.

use std::collections::{BTreeMap, BTreeSet};
use std::sync::Arc;
use streamlog_core::{Ctor, Elems, Symbol, Table, Term, Ty, changed};
use streamlog_delta::conformance::Rng;
use streamlog_delta::datalog::{Aggregate, Atom, Rule, Rules, Slot, naive};
use streamlog_delta::device::{COUNT, LEAST, SUM};
use streamlog_delta::live::{Change, Live};
use streamlog_delta::{Answer, Arg, Request, Template, answer, tuple_cmp};

mod random;
use random::*;

/// All rows of a predicate, as the module gives them.
fn all(live: &mut Live, p: &Symbol, columns: usize) -> Vec<Vec<Term>> {
    let every = || 0..columns;
    let request = Request {
        pred: p.clone(),
        args: every().map(Arg::Var).collect(),
        project: every().collect(),
        template: None,
    };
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
            let c = &constants[rng.below(constants.len())];
            rules.rules.push(match rng.below(4) {
                0 => match rng.below(if typed { ASKING } else { ASKING - 2 }) {
                    13 | 14 | 20 if head == "m" => asking(head, 0, c),
                    i => asking(head, i, c),
                },
                _ => reading(head, i, c),
            });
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

/// A question about a relation: a column is asked for, free, known, or the same as another one. Mostly it says what is to be made of the rows.
fn question(rng: &mut Rng, p: &Symbol, columns: usize, constants: &[Term]) -> Request {
    let any = |rng: &mut Rng| constants[rng.below(constants.len())].clone();
    let asked = rng.below(columns.max(1));
    let args: Vec<Arg> = (0..columns)
        .map(|j| match rng.below(6) {
            0 if j != asked => Arg::Const(any(rng)),
            1 if j > asked => Arg::Var(asked),
            _ => Arg::Var(j),
        })
        .collect();
    let all = rng.below(3) > 0;
    let project: Vec<usize> =
        (0..columns).filter(|j| args[*j] == Arg::Var(*j) && (all || *j == asked)).collect();
    let template = template(rng.below(5), project.len(), any(rng));
    Request { pred: p.clone(), args, project, template }
}

/// Something that is made of rows with so many columns.
fn template(form: usize, width: usize, c: Term) -> Option<Arc<Template>> {
    let ctor = |name: &str, idx| Ctor { name: name.into(), idx };
    let columns = || (0..width).map(Template::Column);
    Some(Arc::new(match (form, width) {
        (0, _) | (_, 0) => return None,
        (1, 1) => Template::Column(0),
        (1 | 2, _) => Template::Of(ctor("row", 0), columns().collect()),
        (3, _) => Template::Of(ctor("back", 1), columns().rev().collect()),
        _ => {
            let row = Template::Of(ctor("row", 0), columns().skip(1).collect());
            Template::Of(
                ctor("in", 2),
                vec![row, Template::Is(c), Template::Column(0), Template::Column(width - 1)],
            )
        }
    }))
}

/// Whether these are the rows that the definition gives, and the set, if it is one, what is to be made of them.
fn is_the_answer(found: &Answer, request: &Request, rows: &[Vec<Term>]) {
    let expected = answer(request, rows);
    assert_eq!(*found, expected, "{request:?}");
    assert_eq!(found.len(), expected.len(), "{request:?}");
    let plain = Arc::new(Template::Column(0));
    if let Some(row) = expected.rows().first().filter(|row| !row.is_empty()) {
        // The rows with a constant in the last column.
        let last = row.len() - 1;
        let some: Vec<usize> = found.matching(vec![(last, row[last].clone())]).expect("constants").collect();
        let all = (0..found.len()).filter(|i| *found.constant(*i, last) == row[last]);
        assert!(all.eq(some), "{request:?}");
        let first: Vec<usize> = found.matching(vec![(0, row[0].clone())]).expect("constants").collect();
        assert!((0..found.len()).filter(|i| *found.constant(*i, 0) == row[0]).eq(first), "{request:?}");
    }
    let other = Template::Of(Ctor { name: "other".into(), idx: 0 }, vec![Template::Column(0)]);
    assert!(found.as_set(&other).is_none());
    if let Some(set) = found.as_set(request.template.as_ref().unwrap_or(&plain)) {
        let by = request.template.as_ref().unwrap_or(&plain);
        let made = expected.rows().iter().map(|row| by.under(&|w| row[w].clone())).collect();
        assert!(matches!(&Term::set(made), Term::Set(expected) if set == expected), "{request:?}: {set:?}");
    }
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
                for _ in 0..4 {
                    let request = question(rng, p, rules.arity[p], &constants);
                    let found = live.answer(p, &request);
                    is_the_answer(&found, &request, rows);
                }
            }
            let mut changes = Vec::new();
            let mut tables: BTreeMap<Symbol, Vec<Vec<Term>>> =
                rules.tables.iter().map(|(p, rows)| (p.clone(), rows.to_rows())).collect();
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
            rules.tables = tables.into_iter().map(|(p, rows)| (p, Table::from(rows).into())).collect();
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

/// What a node reaches by these links, or by them backwards.
fn reached(links: &BTreeSet<(usize, usize)>, from: usize, backwards: bool) -> BTreeSet<usize> {
    let (mut found, mut todo) = (BTreeSet::new(), vec![from]);
    while let Some(x) = todo.pop() {
        for (a, b) in links.iter().map(|(a, b)| if backwards { (*b, *a) } else { (*a, *b) }) {
            if a == x && found.insert(b) {
                todo.push(b);
            }
        }
    }
    found
}

/// Answers with some hundred rows, of which each changes the last one: a closure from both ends, for one node after the other and for the
/// same one, all of a small closure, and relations above it and beside it. New nodes come between the old ones, the sets that were given are
/// held and changed, and none of them sees the others.
#[test]
fn large_answers_follow_too() {
    let rules = |links: &BTreeSet<(usize, usize)>, name: &dyn Fn(usize) -> Term| {
        let mut rows: Vec<Vec<Term>> = links.iter().map(|(a, b)| vec![name(*a), name(*b)]).collect();
        rows.sort_by(|a, b| tuple_cmp(a, b));
        let to_one = Atom::new(&Symbol::new("p"), vec![Slot::Var(X), Slot::Const(name(1))]);
        Rules {
            arity: [("e", 2), ("p", 2), ("r", 1), ("h", 2)].map(|(p, n)| (Symbol::new(p), n)).into(),
            tables: [(Symbol::new("e"), Table::from(rows).into())].into(),
            rules: vec![
                rule(&[X, Y], vec![atom("e", &[X, Y])]),
                rule(&[X, Y], vec![atom("e", &[X, Z]), atom("p", &[Z, Y])]),
                Rule { head: atom("r", &[X]), body: vec![to_one] },
                Rule { head: atom("h", &[X, Y]), body: vec![atom("e", &[X, Z]), atom("e", &[Z, Y])] },
            ],
            ..Rules::default()
        }
    };
    let (mut shared, mut same, mut sets) = (0, 0, 0);
    for seed in 0..8 {
        let rng = &mut Rng::new(seed);
        // The order of the names is not the one in which they come.
        let name = |x: usize| Term::Str(format!("n{:03}", x * 389 % 997).into());
        let small = seed % 2 == 1;
        let nodes = if small { 40 } else { 420 };
        let mut links: BTreeSet<(usize, usize)> =
            (0..if small { 60 } else { 3 * nodes }).map(|_| (rng.below(nodes), rng.below(nodes))).collect();
        let mut live =
            Live::new(&rules(&links, &name), u64::MAX).expect("rules that it takes").expect("no limit");
        assert_eq!(live.closures(), 1);
        let mut held: Vec<(Elems, Elems)> = Vec::new();
        for step in 0..40 {
            // What the relations are to be.
            let row = |(a, b): (usize, usize)| vec![name(a), name(b)];
            let hops =
                || links.iter().flat_map(|(a, z)| links.range((*z, 0)..(*z + 1, 0)).map(|(_, b)| (*a, *b)));
            let of_all = |rng: &mut Rng, p: &str, columns: usize| {
                let (args, project) = ((0..columns).map(Arg::Var).collect(), (0..columns).collect());
                let template = template(1 + rng.below(4), columns, name(7));
                Request { pred: Symbol::new(p), args, project, template }
            };
            for _ in 0..5 {
                let x = [0, 1, 2, rng.below(nodes)][rng.below(4)];
                let by = template(1 + 3 * (x % 2), 1, name(7));
                let from = |backwards: bool| {
                    let (known, other) = if backwards { (1, 0) } else { (0, 1) };
                    let args =
                        (0..2).map(|j| if j == known { Arg::Const(name(x)) } else { Arg::Var(j) }).collect();
                    let found = reached(&links, x, backwards).into_iter();
                    let rows = found.map(|y| row(if backwards { (y, x) } else { (x, y) })).collect();
                    (
                        Request { pred: Symbol::new("p"), args, project: vec![other], template: by.clone() },
                        rows,
                    )
                };
                let (request, mut rows): (Request, Vec<Vec<Term>>) = match rng.below(6) {
                    0 | 1 => from(false),
                    2 => from(true),
                    3 => {
                        let rows = reached(&links, 1, true).into_iter().map(|x| vec![name(x)]).collect();
                        (of_all(rng, "r", 1), rows)
                    }
                    4 if small => {
                        let of = |x: usize| reached(&links, x, false).into_iter().map(move |y| (x, y));
                        (of_all(rng, "p", 2), (0..100).flat_map(of).map(row).collect())
                    }
                    _ => (of_all(rng, "h", 2), hops().map(row).collect()),
                };
                rows.sort_by(|a, b| tuple_cmp(a, b));
                rows.dedup();
                let found = live.answer(&request.pred, &request);
                is_the_answer(&found, &request, &rows);
                let by = request.template.clone().expect("it says so");
                let Some(set) = found.as_set(&by).cloned() else { continue };
                sets += 1;
                drop(found);
                // Nobody else holds a set that is given: only who got it before, if it is the same one.
                let same_ones = held.iter().filter(|(other, _)| other.same(&set)).count();
                assert_eq!(set.holders(), 1 + same_ones, "seed {seed}, step {step}");
                let again = live.answer(&request.pred, &request);
                same += usize::from(set.len() >= 256 && again.as_set(&by).expect("a set again").same(&set));
                for (last, _) in held.iter().rev().take(8) {
                    let pieces: BTreeSet<_> = last.stretches().map(<[Term]>::as_ptr).collect();
                    shared += set.stretches().filter(|piece| pieces.contains(&piece.as_ptr())).count();
                }
                // Somebody changes a set that was given.
                let copy: Elems = set.iter().cloned().collect::<Vec<_>>().into();
                let first: Vec<Term> = set.first().cloned().into_iter().collect();
                let size = set.len() + 1 - first.len();
                let mine = changed(set.clone(), first.into(), vec![Term::int(step)].into());
                assert!(mine.len() == size && set == copy);
                held.push((set, copy));
            }
            // Some links go and come back before the next question.
            let some: Vec<Vec<Term>> =
                links.iter().filter(|_| rng.below(links.len()) < 3).map(|link| row(*link)).collect();
            for (gone, come) in [(some.clone(), Vec::new()), (Vec::new(), some)] {
                live.change(&[Change { table: Symbol::new("e"), gone, come }], u64::MAX).expect("no limit");
            }
            let mut change = Change { table: Symbol::new("e"), gone: Vec::new(), come: Vec::new() };
            for _ in 0..rng.below(4) {
                // Now and then a node that was not there before.
                let mut node = || {
                    let all = nodes + if rng.below(8) == 0 { 60 } else { 0 };
                    rng.below(all)
                };
                let link = (node(), node());
                if links.insert(link) {
                    change.come.push(row(link));
                }
                let other = *links.iter().nth(rng.below(links.len())).expect("a link");
                if !change.come.contains(&row(other)) && links.remove(&other) {
                    change.gone.push(row(other));
                }
            }
            live.change(&[change], u64::MAX).expect("no limit");
        }
        assert!(held.iter().all(|(set, copy)| set == copy), "seed {seed}");
    }
    eprintln!("{sets} sets, {shared} pieces shared with those before, {same} the same as the one before");
    assert!(sets > 1400 && shared > 1000 && same > 850, "{sets} {shared} {same}");
}
