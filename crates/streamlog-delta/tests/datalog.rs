//! `ext(p)` through the primitives of a device, on cases worked by hand and on generated
//! rules, against the definition.

use std::collections::{BTreeMap, BTreeSet};
use std::sync::Arc;
use streamlog_core::{Symbol, Term, Ty};
use streamlog_delta::conformance::{self, Rng, constant};
use streamlog_delta::datalog::{
    Atom, Dense, MAX_ROWS, Multipliers, Rule, Rules, Site, Slot, evaluate, evaluate_placed, evaluate_spread,
    evaluate_within, naive,
};
use streamlog_delta::{Cores, Cpu, Device, Host, Multiplier, Pace, Parallel, Trials};

fn k(i: usize) -> Term {
    constant(i)
}

fn atom(pred: &str, args: &[Slot]) -> Atom {
    Atom { pred: Symbol::new(pred), args: args.to_vec(), negated: false, aggregate: None }
}

fn not(pred: &str, args: &[Slot]) -> Atom {
    Atom { negated: true, ..atom(pred, args) }
}

fn v(i: usize) -> Slot {
    Slot::Var(i)
}

fn c(i: usize) -> Slot {
    Slot::Const(k(i))
}

fn rows(rows: &[&[usize]]) -> Vec<Vec<Term>> {
    rows.iter().map(|row| row.iter().map(|i| k(*i)).collect()).collect()
}

fn program(tables: &[(&str, usize, &[&[usize]])], derived: &[(&str, usize)], rules: Vec<Rule>) -> Rules {
    let mut out = Rules { rules, ..Rules::default() };
    for (name, arity, facts) in tables {
        out.tables.insert(Symbol::new(name), rows(facts).into());
        out.arity.insert(Symbol::new(name), *arity);
    }
    for (name, arity) in derived {
        out.arity.insert(Symbol::new(name), *arity);
    }
    out
}

/// The extension with the components spread over `cpu`, `cores` and the kernels, as `xpu`
/// spreads them over its members.
fn spread(rules: &Rules) -> Result<streamlog_delta::datalog::Evaluation, String> {
    let (cores, host) = (Cores::with(3, 1), Parallel(Host));
    evaluate_spread(&[Site::on(&Cpu), Site::on(&cores), Site::on(&host)], rules)
}

/// The extension on `cpu`, checked against the definition and against the kernels.
fn ext(rules: &Rules) -> (BTreeMap<String, Vec<Vec<Term>>>, usize, u64) {
    let found = evaluate(&Cpu, rules).unwrap();
    assert_eq!(found.rows(), naive(rules).unwrap(), "the device differs from the definition");
    assert_eq!(evaluate(&Parallel(Host), rules).unwrap(), found, "the kernels differ from `cpu`");
    // Parts of one row: every boundary between parts is exercised on these small tables.
    assert_eq!(evaluate(&Cores::with(3, 1), rules).unwrap(), found, "`cores` differs from `cpu`");
    assert_eq!(spread(rules).unwrap(), found, "the components spread over three devices differ");
    (found.ext.iter().map(|(p, r)| (p.to_string(), r.rows())).collect(), found.rounds, found.inferences)
}

#[test]
fn the_transitive_closure_of_a_chain() {
    // edge: 0 → 1 → 2 → 3.  path(x,y) :- edge(x,y).  path(x,z) :- edge(x,y), path(y,z).
    let rules = program(
        &[("edge", 2, &[&[0, 1], &[1, 2], &[2, 3]])],
        &[("path", 2)],
        vec![
            Rule { head: atom("path", &[v(0), v(1)]), body: vec![atom("edge", &[v(0), v(1)])] },
            Rule {
                head: atom("path", &[v(0), v(2)]),
                body: vec![atom("edge", &[v(0), v(1)]), atom("path", &[v(1), v(2)])],
            },
        ],
    );
    let (ext, rounds, inferences) = ext(&rules);
    assert_eq!(ext["path"], rows(&[&[0, 1], &[0, 2], &[0, 3], &[1, 2], &[1, 3], &[2, 3]]));
    // Round 1: the three edges. Round 2: the two paths of length two. Round 3: the one of
    // length three. Round 4 derives nothing: no path of length three has an edge before it.
    // Semi-naive: each path is derived exactly once, so there are six inferences.
    assert_eq!((rounds, inferences), (4, 6));
}

#[test]
fn a_cycle_ends_and_derives_each_row_once_per_derivation() {
    // edge: 0 → 1 → 0. Every node reaches every node.
    let rules = program(
        &[("edge", 2, &[&[0, 1], &[1, 0]])],
        &[("path", 2)],
        vec![
            Rule { head: atom("path", &[v(0), v(1)]), body: vec![atom("edge", &[v(0), v(1)])] },
            Rule {
                head: atom("path", &[v(0), v(2)]),
                body: vec![atom("edge", &[v(0), v(1)]), atom("path", &[v(1), v(2)])],
            },
        ],
    );
    let (ext, rounds, inferences) = ext(&rules);
    assert_eq!(ext["path"], rows(&[&[0, 0], &[0, 1], &[1, 0], &[1, 1]]));
    // Round 1: (0,1), (1,0). Round 2: (0,0), (1,1) from them. Round 3: (0,1) and (1,0)
    // again, from the delta of round 2: two inferences that add nothing, and the end.
    assert_eq!((rounds, inferences), (3, 6));
}

#[test]
fn constants_repeated_variables_and_facts() {
    let rules = program(
        &[("t", 3, &[&[0, 0, 1], &[0, 1, 1], &[2, 2, 2], &[1, 2, 0], &[2, 2, 2]]), ("u", 1, &[&[1], &[2]])],
        &[("same", 1), ("fact", 2), ("tagged", 3), ("never", 1), ("product", 2), ("unit", 0), ("none", 0)],
        vec![
            // same(x) :- t(x, x, y).            The first two columns agree.
            Rule { head: atom("same", &[v(0)]), body: vec![atom("t", &[v(0), v(0), v(1)])] },
            // fact(1, 0).                       No body.
            Rule { head: atom("fact", &[c(1), c(0)]), body: vec![] },
            // tagged(7, x, x) :- t(x, 2, y).    A constant in the head that no table has; one
            //                                   variable twice in the head.
            Rule { head: atom("tagged", &[c(7), v(0), v(0)]), body: vec![atom("t", &[v(0), c(2), v(1)])] },
            // never(x) :- u(x), t(x, 9, x).     9 occurs nowhere else.
            Rule {
                head: atom("never", &[v(0)]),
                body: vec![atom("u", &[v(0)]), atom("t", &[v(0), c(9), v(0)])],
            },
            // product(x, y) :- u(x), u(y).      No shared variable.
            Rule { head: atom("product", &[v(0), v(1)]), body: vec![atom("u", &[v(0)]), atom("u", &[v(1)])] },
            // unit :- u(2).   none :- u(0).     Predicates without arguments.
            Rule { head: atom("unit", &[]), body: vec![atom("u", &[c(2)])] },
            Rule { head: atom("none", &[]), body: vec![atom("u", &[c(0)])] },
        ],
    );
    let (ext, _, _) = ext(&rules);
    assert_eq!(ext["same"], rows(&[&[0], &[2]]));
    assert_eq!(ext["fact"], rows(&[&[1, 0]]));
    assert_eq!(ext["tagged"], rows(&[&[7, 1, 1], &[7, 2, 2]]));
    assert_eq!(ext["never"], rows(&[]));
    assert_eq!(ext["product"], rows(&[&[1, 1], &[1, 2], &[2, 1], &[2, 2]]));
    assert_eq!(ext["unit"], vec![Vec::<Term>::new()]);
    assert_eq!(ext["none"], Vec::<Vec<Term>>::new());
}

#[test]
fn mutual_recursion_and_a_join_on_two_variables() {
    // succ: 0 → 1 → 2 → 3 → 4.  even(0).  odd(y) :- even(x), succ(x,y).  even(y) :- odd(x), succ(x,y).
    // both(x,y) :- succ(x,y), pair(x,y).  pair(x,y) :- even(x), odd(y).
    let rules = program(
        &[("succ", 2, &[&[0, 1], &[1, 2], &[2, 3], &[3, 4]])],
        &[("even", 1), ("odd", 1), ("pair", 2), ("both", 2)],
        vec![
            Rule { head: atom("even", &[c(0)]), body: vec![] },
            Rule {
                head: atom("odd", &[v(1)]),
                body: vec![atom("even", &[v(0)]), atom("succ", &[v(0), v(1)])],
            },
            Rule {
                head: atom("even", &[v(1)]),
                body: vec![atom("odd", &[v(0)]), atom("succ", &[v(0), v(1)])],
            },
            Rule {
                head: atom("pair", &[v(0), v(1)]),
                body: vec![atom("even", &[v(0)]), atom("odd", &[v(1)])],
            },
            Rule {
                head: atom("both", &[v(0), v(1)]),
                body: vec![atom("succ", &[v(0), v(1)]), atom("pair", &[v(0), v(1)])],
            },
        ],
    );
    let (ext, _, _) = ext(&rules);
    assert_eq!(ext["even"], rows(&[&[0], &[2], &[4]]));
    assert_eq!(ext["odd"], rows(&[&[1], &[3]]));
    assert_eq!(ext["pair"], rows(&[&[0, 1], &[0, 3], &[2, 1], &[2, 3], &[4, 1], &[4, 3]]));
    assert_eq!(ext["both"], rows(&[&[0, 1], &[2, 3]]));
}

#[test]
fn components_are_evaluated_each_after_the_ones_it_reads() {
    // Two components that do not depend on each other, and a third that reads both:
    // near(x,y) :- a(x,y).  near(x,z) :- a(x,y), near(y,z).     a: 0 → 1 → 2 → 3
    // loop(x,y) :- b(x,y).  loop(x,z) :- b(x,y), loop(y,z).     b: 0 → 1 → 0
    // both(x,y) :- near(x,y), loop(x,y).
    let closure = |path: &str, edge: &str| {
        vec![
            Rule { head: atom(path, &[v(0), v(1)]), body: vec![atom(edge, &[v(0), v(1)])] },
            Rule {
                head: atom(path, &[v(0), v(2)]),
                body: vec![atom(edge, &[v(0), v(1)]), atom(path, &[v(1), v(2)])],
            },
        ]
    };
    let mut rules = closure("near", "a");
    rules.extend(closure("loop", "b"));
    rules.push(Rule {
        head: atom("both", &[v(0), v(1)]),
        body: vec![atom("near", &[v(0), v(1)]), atom("loop", &[v(0), v(1)])],
    });
    let rules = program(
        &[("a", 2, &[&[0, 1], &[1, 2], &[2, 3]]), ("b", 2, &[&[0, 1], &[1, 0]])],
        &[("near", 2), ("loop", 2), ("both", 2)],
        rules,
    );
    let (ext, rounds, inferences) = ext(&rules);
    assert_eq!(ext["both"], rows(&[&[0, 1]]));
    // `near` takes 4 rounds and 6 inferences, as the chain above; `loop` 3 and 6, as the
    // cycle. `both` reads only complete relations: one round derives (0,1), and the
    // second has no atom on its own component to read a delta, so it adds nothing.
    assert_eq!((rounds, inferences), (4 + 3 + 2, 6 + 6 + 1));
}

#[test]
fn a_long_chain_of_predicates_is_evaluated_without_recursion() {
    // p0(x) :- t(x).  p{i+1}(x) :- p{i}(x).  One component per predicate, each reading the
    // one before: as deep as the dependency graph can be.
    let n = 30_000;
    let names: Vec<String> = (0..n).map(|i| format!("p{i}")).collect();
    let mut rules = vec![Rule { head: atom(&names[0], &[v(0)]), body: vec![atom("t", &[v(0)])] }];
    for i in 1..n {
        rules.push(Rule { head: atom(&names[i], &[v(0)]), body: vec![atom(&names[i - 1], &[v(0)])] });
    }
    let derived: Vec<(&str, usize)> = names.iter().map(|p| (p.as_str(), 1)).collect();
    let rules = program(&[("t", 1, &[&[4]])], &derived, rules);
    let found = evaluate(&Cpu, &rules).unwrap();
    assert_eq!(found.ext[&Symbol::new(&names[n - 1])].rows(), rows(&[&[4]]));
    assert_eq!((found.rounds, found.inferences), (2 * n, n as u64));
}

#[test]
fn rules_that_are_not_evaluated_are_refused() {
    let unbound = program(
        &[("t", 1, &[&[0]])],
        &[("p", 2)],
        vec![Rule { head: atom("p", &[v(0), v(1)]), body: vec![atom("t", &[v(0)])] }],
    );
    for result in [naive(&unbound).map(|_| ()), evaluate(&Cpu, &unbound).map(|_| ())] {
        assert!(result.unwrap_err().contains("head variable that its body does not bind"));
    }
    let arity = program(
        &[("t", 1, &[&[0]])],
        &[("p", 1)],
        vec![Rule { head: atom("p", &[v(0)]), body: vec![atom("t", &[v(0), v(0)])] }],
    );
    assert!(evaluate(&Cpu, &arity).unwrap_err().contains("has 1 arguments, not 2"));
    let table_rule =
        program(&[("t", 1, &[&[0]])], &[], vec![Rule { head: atom("t", &[c(1)]), body: vec![] }]);
    assert!(evaluate(&Cpu, &table_rule).unwrap_err().contains("a rule for the table"));
    // A table that is too large for the limit is an error, never a wrong relation.
    let product = program(
        &[("u", 1, &[&[0], &[1], &[2], &[3]])],
        &[("p", 2)],
        vec![Rule { head: atom("p", &[v(0), v(1)]), body: vec![atom("u", &[v(0)]), atom("u", &[v(1)])] }],
    );
    assert!(evaluate_within(&Cpu, &product, 15).unwrap_err().contains("too large for the device"));
    assert_eq!(evaluate_within(&Cpu, &product, 16).unwrap().ext[&Symbol::new("p")].len(), 16);
    // Rows times columns have to be a 32-bit number too. The head of this rule has more columns
    // than the rows it is made from: 65,536 rows of 65,537 columns, one too many for a buffer.
    let rows: Vec<Vec<Term>> = (0..1 << 16).map(|i| vec![Term::int(i)]).collect();
    let mut wide = program(
        &[("u", 1, &[])],
        &[("p", 1 << 16)],
        vec![Rule { head: atom("p", &vec![v(0); 1 << 16]), body: vec![atom("u", &[v(0)])] }],
    );
    wide.tables.insert(Symbol::new("u"), rows.into());
    let why = evaluate(&Cpu, &wide).unwrap_err();
    assert!(why.contains("a table of 65536 rows and 65537 columns is too large for the device"), "{why}");
    // Two components fail at the same time, `p` with 16 rows and `q` with 20: the error is
    // the one of the first component, whichever thread finished first.
    let two = program(
        &[("u", 1, &[&[0], &[1], &[2], &[3]]), ("w", 1, &[&[0], &[1], &[2], &[3], &[4]])],
        &[("p", 2), ("q", 2)],
        vec![
            Rule { head: atom("p", &[v(0), v(1)]), body: vec![atom("u", &[v(0)]), atom("u", &[v(1)])] },
            Rule { head: atom("q", &[v(0), v(1)]), body: vec![atom("u", &[v(0)]), atom("w", &[v(1)])] },
        ],
    );
    for _ in 0..20 {
        let why = evaluate_within(&Cores::new(), &two, 15).unwrap_err();
        assert!(why.contains("a table of 16 rows"), "{why}");
    }
}

#[test]
fn generated_rules_give_the_least_model() {
    let (mut nonempty, mut recursive_rounds, mut inferences, mut negated) = (0, 0, 0, 0);
    for seed in 0..600 {
        let rules = conformance::rules(&mut Rng::new(seed));
        negated += rules.rules.iter().flat_map(|r| &r.body).filter(|a| a.negated).count();
        let definition = naive(&rules).unwrap();
        let found = evaluate(&Cpu, &rules).unwrap_or_else(|why| panic!("seed {seed}: {why}\n{rules:?}"));
        assert_eq!(found.rows(), definition, "seed {seed}\n{rules:?}");
        let on_kernels = evaluate(&Parallel(Host), &rules).unwrap_or_else(|why| panic!("seed {seed}: {why}"));
        assert_eq!(on_kernels, found, "seed {seed}\n{rules:?}");
        let on_cores =
            evaluate(&Cores::with(3, 1), &rules).unwrap_or_else(|why| panic!("seed {seed}: {why}"));
        assert_eq!(on_cores, found, "seed {seed}\n{rules:?}");
        let spread = spread(&rules).unwrap_or_else(|why| panic!("seed {seed}: {why}"));
        assert_eq!(spread, found, "seed {seed}: spread over three devices\n{rules:?}");
        nonempty += definition.values().filter(|rows| !rows.is_empty()).count();
        recursive_rounds += usize::from(found.rounds > 2);
        inferences += found.inferences;
    }
    eprintln!(
        "{nonempty} relations with rows; {recursive_rounds} evaluations of more than two rounds; {inferences} inferences; {negated} negated atoms"
    );
    assert!(
        nonempty > 100 && recursive_rounds > 20 && negated > 100,
        "the generated rules are not varied enough"
    );
}

/// Specification v0.12: a negated atom keeps the rows so far that match no row of its
/// relation, which is complete, from a component below; before every positive atom it is
/// ground and holds if no row fits. Rules that negate within their own component, negated
/// heads and tests, and negated atoms on unbound variables are refused.
#[test]
fn negated_atoms_are_anti_joins_on_complete_strata() {
    let tables: &[(&str, usize, &[&[usize]])] =
        &[("node", 1, &[&[0], &[1], &[2], &[3]]), ("edge", 2, &[&[0, 1], &[1, 2], &[2, 3], &[3, 3]])];
    let path = vec![
        Rule { head: atom("path", &[v(0), v(1)]), body: vec![atom("edge", &[v(0), v(1)])] },
        Rule {
            head: atom("path", &[v(0), v(2)]),
            body: vec![atom("edge", &[v(0), v(1)]), atom("path", &[v(1), v(2)])],
        },
    ];
    let mut rules = path.clone();
    rules.extend([
        Rule { head: atom("far", &[v(0)]), body: vec![atom("node", &[v(0)]), not("path", &[c(0), v(0)])] },
        // Two variables, one of them repeated: the nodes without a loop.
        Rule { head: atom("still", &[v(0)]), body: vec![atom("node", &[v(0)]), not("edge", &[v(0), v(0)])] },
        Rule { head: atom("lone", &[]), body: vec![not("edge", &[c(3), c(0)])] },
        Rule { head: atom("none", &[]), body: vec![not("edge", &[c(0), c(1)])] },
        // A constant no table has: the negated atom holds of every row.
        Rule { head: atom("all", &[v(0)]), body: vec![atom("node", &[v(0)]), not("edge", &[v(0), c(9)])] },
    ]);
    let derived = [("path", 2), ("far", 1), ("still", 1), ("lone", 0), ("none", 0), ("all", 1)];
    let (ext, _, _) = ext(&program(tables, &derived, rules));
    assert_eq!(ext["far"], self::rows(&[&[0]]));
    assert_eq!(ext["still"], self::rows(&[&[0], &[1], &[2]]));
    assert_eq!((ext["lone"].len(), ext["none"].len()), (1, 0));
    assert_eq!(ext["all"].len(), 4);

    let refused = |rules: Vec<Rule>, derived: &[(&str, usize)], why: &str| {
        let rules = program(tables, derived, rules);
        let naive_says = naive(&rules).unwrap_err();
        assert!(naive_says.contains(why), "{naive_says}");
        let device_says = evaluate(&Cpu, &rules).unwrap_err();
        assert!(device_says.contains(why), "{device_says}");
    };
    let odd = vec![
        Rule { head: atom("p", &[v(0)]), body: vec![atom("node", &[v(0)]), not("q", &[v(0)])] },
        Rule { head: atom("q", &[v(0)]), body: vec![atom("node", &[v(0)]), not("p", &[v(0)])] },
    ];
    refused(odd, &[("p", 1), ("q", 1)], "not stratified");
    let head = vec![Rule { head: not("p", &[v(0)]), body: vec![atom("node", &[v(0)])] }];
    refused(head, &[("p", 1)], "negated");
    let test = vec![Rule {
        head: atom("p", &[v(0)]),
        body: vec![atom("node", &[v(0)]), not("ord::lt", &[v(0), c(1)])],
    }];
    refused(test, &[("p", 1)], "write the inverse test");
    let unbound = vec![Rule {
        head: atom("p", &[v(0)]),
        body: vec![not("edge", &[v(1), v(0)]), atom("node", &[v(0)])],
    }];
    refused(unbound, &[("p", 1)], "no atom before it binds");
}

#[test]
fn tests_select_by_the_canonical_order_and_bind_nothing() {
    // edge: 0 → 1, 1 → 0, 1 → 2, 2 → 2.
    let lt = |a, b| atom("ord::lt", &[a, b]);
    let rules = program(
        &[("edge", 2, &[&[0, 1], &[1, 0], &[1, 2], &[2, 2]])],
        &[("up", 2), ("low", 1), ("never", 1), ("far", 2)],
        vec![
            // up(x, y) :- edge(x, y) . ord::lt(x, y)
            Rule { head: atom("up", &[v(0), v(1)]), body: vec![atom("edge", &[v(0), v(1)]), lt(v(0), v(1))] },
            // low(x) :- edge(x, y) . ord::le(y, 1) . ord::ne(x, 0): y is read by tests only
            Rule {
                head: atom("low", &[v(0)]),
                body: vec![
                    atom("edge", &[v(0), v(1)]),
                    atom("ord::le", &[v(1), c(1)]),
                    atom("ord::ne", &[v(0), c(0)]),
                ],
            },
            // A test of two constants that fails: the rule derives nothing.
            Rule { head: atom("never", &[v(0)]), body: vec![atom("edge", &[v(0), v(1)]), lt(c(2), c(1))] },
            // far(x, z) :- up(x, y) . up(y, z) . ord::lt(x, z): a test after a join, on
            // variables of both sides
            Rule {
                head: atom("far", &[v(0), v(2)]),
                body: vec![atom("up", &[v(0), v(1)]), atom("up", &[v(1), v(2)]), lt(v(0), v(2))],
            },
        ],
    );
    let (ext, _, _) = ext(&rules);
    assert_eq!(ext["up"], rows(&[&[0, 1], &[1, 2]]));
    assert_eq!(ext["low"], rows(&[&[1]]));
    assert_eq!(ext["never"], rows(&[]));
    assert_eq!(ext["far"], rows(&[&[0, 2]]));
    // A test before any atom binds its variable is refused, never read as false.
    let bad = program(
        &[("edge", 2, &[&[0, 1]])],
        &[("p", 1)],
        vec![Rule { head: atom("p", &[v(0)]), body: vec![lt(v(0), c(1)), atom("edge", &[v(0), v(1)])] }],
    );
    assert!(naive(&bad).is_err());
    assert!(evaluate(&Cpu, &bad).is_err());
}

fn n(i: i64) -> Term {
    Term::Int(i.into())
}

/// Typed columns (ROADMAP, *Decided*, item 34): a column of type `int` holds the numbers
/// themselves, so their order on the device is the order of the numbers, negative ones
/// and the extremes included, and the dictionary does not rank them.
#[test]
fn columns_of_type_int_hold_numbers_in_their_order() {
    let (least, greatest) = (-2_147_483_648, 2_147_483_646);
    let weights = [least, -5, -1, 0, 3, greatest];
    // w(node, weight); below(x, y) :- w(x, a), w(y, b), ord::lt(a, b).
    // big(x) :- w(x, a), ord::le(1, a).  low(x) :- w(x, a), ord::lt(a, 10^12): every row.
    // high(x) :- w(x, a), ord::lt(10^12, a): none.  far(x) :- w(x, a), ¬w(x, 7).
    // same(a) :- w(x, a), w(y, a), ord::ne(x, y): weights of two nodes.
    let mut rules = Rules::default();
    let [w, below, big, low, high, far, same] =
        ["w", "below", "big", "low", "high", "far", "same"].map(Symbol::new);
    let mut rows: Vec<Vec<Term>> = weights.iter().enumerate().map(|(i, x)| vec![k(i), n(*x)]).collect();
    rows.push(vec![k(9), n(3)]);
    rules.tables.insert(w.clone(), rows.into());
    for (p, arity) in [(&w, 2), (&below, 2), (&big, 1), (&low, 1), (&high, 1), (&far, 1), (&same, 1)] {
        rules.arity.insert(p.clone(), arity);
    }
    let node = Ty::Data(Symbol::new("node"), vec![]);
    rules.types.insert(w.clone(), vec![node.clone(), Ty::Int]);
    for p in [&below, &big, &low, &high, &far] {
        rules.types.insert(p.clone(), vec![node.clone(); rules.arity[p]]);
    }
    rules.types.insert(same.clone(), vec![Ty::Int]);
    let huge = Slot::Const(Term::Int(streamlog_core::Integer::parse("1000000000000").unwrap()));
    let rule = |head: Atom, body: Vec<Atom>| Rule { head, body };
    rules.rules = vec![
        rule(
            atom("below", &[v(0), v(1)]),
            vec![atom("w", &[v(0), v(2)]), atom("w", &[v(1), v(3)]), atom("ord::lt", &[v(2), v(3)])],
        ),
        rule(
            atom("big", &[v(0)]),
            vec![atom("w", &[v(0), v(1)]), atom("ord::le", &[Slot::Const(n(1)), v(1)])],
        ),
        rule(atom("low", &[v(0)]), vec![atom("w", &[v(0), v(1)]), atom("ord::lt", &[v(1), huge.clone()])]),
        rule(atom("high", &[v(0)]), vec![atom("w", &[v(0), v(1)]), atom("ord::lt", &[huge.clone(), v(1)])]),
        rule(atom("far", &[v(0)]), vec![atom("w", &[v(0), v(1)]), not("w", &[v(0), Slot::Const(n(7))])]),
        rule(
            atom("same", &[v(1)]),
            vec![atom("w", &[v(0), v(1)]), atom("w", &[v(2), v(1)]), atom("ord::ne", &[v(0), v(2)])],
        ),
    ];
    let (ext, _, _) = ext(&rules);
    // Every pair of nodes whose weights ascend: 7 weights (3 twice) give 21 − 1 pairs.
    assert_eq!(ext["below"].len(), 20);
    assert_eq!(ext["below"][0], vec![k(0), k(1)], "the least number is below every other");
    assert_eq!(ext["big"], vec![vec![k(4)], vec![k(5)], vec![k(9)]]);
    assert_eq!(ext["low"].len(), 7);
    assert!(ext["high"].is_empty());
    assert_eq!(ext["far"].len(), 7);
    assert_eq!(ext["same"], vec![vec![n(3)]]);

    // A number outside the codes in a table, or in a head, sends the evaluation away from
    // the device; the definition still has it.
    let mut outside = rules.clone();
    Arc::make_mut(outside.tables.get_mut(&w).unwrap()).push(vec![k(8), n(greatest + 1)]);
    assert!(evaluate(&Cpu, &outside).unwrap_err().contains("outside the 32 bits"));
    assert!(naive(&outside).is_ok());
    let mut head = rules.clone();
    head.rules.push(rule(atom("same", std::slice::from_ref(&huge)), vec![atom("w", &[v(0), v(1)])]));
    assert!(evaluate(&Cpu, &head).is_err());
    // A body atom with such a number matches no row: the rule derives nothing.
    let mut body = rules.clone();
    body.rules.push(rule(atom("big", &[v(0)]), vec![atom("w", &[v(0), huge.clone()])]));
    assert_eq!(evaluate(&Cpu, &body).unwrap().rows(), naive(&body).unwrap());
    // A variable in a column of type `int` and in one of another type is refused.
    let mut mixed = rules.clone();
    mixed.rules.push(rule(atom("big", &[v(1)]), vec![atom("w", &[v(0), v(1)])]));
    assert!(evaluate(&Cpu, &mixed).unwrap_err().contains("type `int`"));
    // Without column types every column holds ranks, with the same extension.
    let mut untyped = rules.clone();
    untyped.types.clear();
    assert_eq!(evaluate(&Cpu, &untyped).unwrap().ext, evaluate(&Cpu, &rules).unwrap().ext);
}

/// The generated rule sets of the device checks have every column of type `int` in some of
/// them.
#[test]
fn generated_rules_have_typed_columns_too() {
    let typed = (0..200)
        .map(|seed| conformance::rules(&mut Rng::new(seed)))
        .filter(|rules| rules.types.values().flatten().any(|t| *t == Ty::Int))
        .inspect(|rules| assert_eq!(evaluate(&Cpu, rules).unwrap().rows(), naive(rules).unwrap()))
        .count();
    assert!(typed > 20, "{typed}");
}

fn agg(op: u32, result: Slot, tuple: &[usize], pred: &str, args: &[Slot]) -> Atom {
    Atom {
        aggregate: Some(streamlog_delta::datalog::Aggregate { op, result, tuple: tuple.to_vec() }),
        ..atom(pred, args)
    }
}

/// Specification v0.12 on the device (ROADMAP, *Decided*, item 34): aggregates by
/// `reduce`, with 0 for the groups no row has; integer built-ins by `arith`, a division by
/// zero leaving no row; results as new variables, bound ones and constants.
#[test]
fn aggregates_and_computations_are_evaluated_on_the_device() {
    use streamlog_delta::device::{COUNT, GREATEST, LEAST, SUM};
    let node = Ty::Data(Symbol::new("node"), vec![]);
    let mut rules = Rules::default();
    rules.tables.insert(Symbol::new("e"), rows(&[&[0, 1], &[0, 2], &[1, 2]]).into());
    let weights: Vec<Vec<Term>> =
        [(0, 3), (1, -2), (2, 7), (3, 0)].iter().map(|(x, a)| vec![k(*x), n(*a)]).collect();
    rules.tables.insert(Symbol::new("w"), weights.into());
    let int = |cols: usize| vec![Ty::Int; cols];
    let typed: Vec<(&str, Vec<Ty>)> = vec![
        ("e", vec![node.clone(), node.clone()]),
        ("w", vec![node.clone(), Ty::Int]),
        ("deg", vec![node.clone(), Ty::Int]),
        ("total", int(1)),
        ("top", int(1)),
        ("least", int(1)),
        ("none", vec![node.clone()]),
        ("cnone", int(1)),
        ("plus", vec![node.clone(), Ty::Int]),
        ("ratio", vec![node.clone(), Ty::Int]),
        ("seven", vec![node.clone()]),
        ("same", vec![node.clone()]),
        ("busy", vec![node.clone()]),
        ("holds", int(1)),
        ("fails", int(1)),
        ("held", vec![node.clone()]),
        ("peak", vec![node.clone()]),
    ];
    for (p, types) in typed {
        rules.arity.insert(Symbol::new(p), types.len());
        rules.types.insert(Symbol::new(p), types);
    }
    let int_c = |i: i64| Slot::Const(n(i));
    let rule = |head: Atom, body: Vec<Atom>| Rule { head, body };
    rules.rules = vec![
        // deg(x, n) :- w(x, a), n = count{y | e(x, y)}.
        rule(
            atom("deg", &[v(0), v(2)]),
            vec![atom("w", &[v(0), v(1)]), agg(COUNT, v(2), &[3], "e", &[v(0), v(3)])],
        ),
        // total(s) :- s = sum{a, x | w(x, a)}.
        rule(atom("total", &[v(0)]), vec![agg(SUM, v(0), &[2, 1], "w", &[v(1), v(2)])]),
        rule(atom("top", &[v(0)]), vec![agg(GREATEST, v(0), &[2, 1], "w", &[v(1), v(2)])]),
        rule(atom("least", &[v(0)]), vec![agg(LEAST, v(0), &[2, 1], "w", &[v(1), v(2)])]),
        // Over an atom with a constant that no row has: no greatest, a count of 0.
        rule(atom("none", &[v(0)]), vec![agg(GREATEST, v(0), &[1], "e", &[c(9), v(1)])]),
        rule(atom("cnone", &[v(0)]), vec![agg(COUNT, v(0), &[1], "e", &[c(9), v(1)])]),
        // plus(x, z) :- w(x, a), int::add(a, 10, z).
        rule(
            atom("plus", &[v(0), v(2)]),
            vec![atom("w", &[v(0), v(1)]), atom("int::add", &[v(1), int_c(10), v(2)])],
        ),
        // ratio(x, q) :- w(x, a), int::div(100, a, q): no row for a = 0.
        rule(
            atom("ratio", &[v(0), v(2)]),
            vec![atom("w", &[v(0), v(1)]), atom("int::div", &[int_c(100), v(1), v(2)])],
        ),
        // seven(x) :- w(x, a), int::add(a, 4, 7); same(x) :- w(x, a), int::mul(a, 1, a).
        rule(
            atom("seven", &[v(0)]),
            vec![atom("w", &[v(0), v(1)]), atom("int::add", &[v(1), int_c(4), int_c(7)])],
        ),
        rule(
            atom("same", &[v(0)]),
            vec![atom("w", &[v(0), v(1)]), atom("int::mul", &[v(1), int_c(1), v(1)])],
        ),
        // busy(x) :- w(x, a), 2 = count{y | e(x, y)}.
        rule(
            atom("busy", &[v(0)]),
            vec![atom("w", &[v(0), v(1)]), agg(COUNT, int_c(2), &[3], "e", &[v(0), v(3)])],
        ),
        // A count of the empty tuple: 1 if the atom holds, else 0.
        rule(atom("holds", &[v(0)]), vec![agg(COUNT, v(0), &[], "e", &[c(0), c(1)])]),
        rule(atom("fails", &[v(0)]), vec![agg(COUNT, v(0), &[], "e", &[c(0), c(0)])]),
        // A result bound by an earlier atom and used nowhere after is compared, not bound
        // anew (found by the differential test of 0.3.0 at seed 1107 of 2000):
        // held(x) :- w(x, a), a = count{y | e(x, y)}.
        rule(
            atom("held", &[v(0)]),
            vec![atom("w", &[v(0), v(1)]), agg(COUNT, v(1), &[2], "e", &[v(0), v(2)])],
        ),
        // peak(x) :- w(x, a), a = max{b, y | w(y, b)}.
        rule(
            atom("peak", &[v(0)]),
            vec![atom("w", &[v(0), v(1)]), agg(GREATEST, v(1), &[2, 3], "w", &[v(3), v(2)])],
        ),
    ];
    let (ext, _, _) = ext(&rules);
    let pair = |x: usize, i: i64| vec![k(x), n(i)];
    assert_eq!(ext["deg"], vec![pair(0, 2), pair(1, 1), pair(2, 0), pair(3, 0)]);
    assert_eq!(ext["total"], vec![vec![n(8)]]);
    assert_eq!(ext["top"], vec![vec![n(7)]]);
    assert_eq!(ext["least"], vec![vec![n(-2)]]);
    assert!(ext["none"].is_empty());
    assert_eq!(ext["cnone"], vec![vec![n(0)]]);
    assert_eq!(ext["plus"], vec![pair(0, 13), pair(1, 8), pair(2, 17), pair(3, 10)]);
    assert_eq!(ext["ratio"], vec![pair(0, 33), pair(1, -50), pair(2, 14)]);
    assert_eq!(ext["seven"], vec![vec![k(0)]]);
    assert_eq!(ext["same"].len(), 4);
    assert_eq!(ext["busy"], vec![vec![k(0)]]);
    assert_eq!((&ext["holds"], &ext["fails"]), (&vec![vec![n(1)]], &vec![vec![n(0)]]));
    // Only node 3 has as much weight (0) as edges, and only node 2 the greatest weight.
    assert_eq!((&ext["held"], &ext["peak"]), (&vec![vec![k(3)]], &vec![vec![k(2)]]));

    // A sum that does not fit in 32 bits is computed on the CPU instead; the definition
    // has it.
    let mut big = rules.clone();
    Arc::make_mut(big.tables.get_mut(&Symbol::new("w")).unwrap()).push(vec![k(4), n(2_147_483_640)]);
    assert!(evaluate(&Cpu, &big).unwrap_err().contains("does not fit"));
    assert_eq!(naive(&big).unwrap()[&Symbol::new("total")], vec![vec![n(2_147_483_648)]]);
    // An aggregate over its own component is refused, as a negated atom is.
    let mut own = rules.clone();
    own.rules.push(rule(atom("deg", &[v(0), v(1)]), vec![agg(COUNT, v(1), &[2], "deg", &[v(0), v(2)])]));
    assert!(evaluate(&Cpu, &own).is_err());
}

/// The generated rule sets of the device checks compute values and aggregate in some.
#[test]
fn generated_rules_compute_values_too() {
    let mut computing = 0;
    for seed in 0..300 {
        let rules = conformance::rules(&mut Rng::new(seed));
        if rules.arity.contains_key(&Symbol::new("v0")) {
            assert_eq!(
                evaluate(&Cpu, &rules).unwrap().rows(),
                naive(&rules).unwrap(),
                "seed {seed}: {rules:?}"
            );
            assert_eq!(
                evaluate(&Parallel(Host), &rules).unwrap().rows(),
                naive(&rules).unwrap(),
                "seed {seed}"
            );
            computing += 1;
        }
    }
    assert!(computing > 15, "{computing}");
}

/// A random relation of `n` constants, with each pair in it at `percent` per cent.
fn random(rng: &mut Rng, n: usize, percent: usize) -> Vec<Vec<usize>> {
    let mut out = Vec::new();
    for i in 0..n {
        for j in 0..n {
            if rng.chance(percent) {
                out.push(vec![i, j]);
            }
        }
    }
    out
}

/// The first rule of `p` over `b`, and every shape of recursion that the dense plan takes, alone and
/// together.
fn dense_shapes() -> Vec<(&'static str, Vec<Rule>)> {
    let base = || Rule { head: atom("p", &[v(0), v(1)]), body: vec![atom("b", &[v(0), v(1)])] };
    let right = |e: &str| Rule {
        head: atom("p", &[v(0), v(2)]),
        body: vec![atom("p", &[v(0), v(1)]), atom(e, &[v(1), v(2)])],
    };
    // The mirror, with the atoms in the other order.
    let left = |e: &str| Rule {
        head: atom("p", &[v(5), v(7)]),
        body: vec![atom("p", &[v(6), v(7)]), atom(e, &[v(5), v(6)])],
    };
    let square = || Rule {
        head: atom("p", &[v(0), v(2)]),
        body: vec![atom("p", &[v(0), v(1)]), atom("p", &[v(1), v(2)])],
    };
    vec![
        ("right", vec![base(), right("e")]),
        ("left", vec![base(), left("e")]),
        ("square", vec![base(), square()]),
        ("all three", vec![base(), right("e"), left("f"), square()]),
        ("both sides", vec![base(), right("e"), left("f")]),
        ("twice right", vec![base(), right("e"), right("f")]),
    ]
}

/// Recursions whose other atom is no binary relation as it stands: with a constant, a repeated variable,
/// its columns the other way round, tests, or a third column `w`, for which a pair comes as often as it has rows;
/// and rules that ask that the two ends differ. `g` has three columns.
fn dense_shapes_of_atoms() -> Vec<(&'static str, Vec<Rule>)> {
    let base = || Rule { head: atom("p", &[v(0), v(1)]), body: vec![atom("b", &[v(0), v(1)])] };
    // `p(x, z) :- p(x, y), …` and `p(x, z) :- …, p(y, z)`, with x, y, z and w as 0, 1, 2 and 3.
    let right = |rest: Vec<Atom>| Rule {
        head: atom("p", &[v(0), v(2)]),
        body: [vec![atom("p", &[v(0), v(1)])], rest].concat(),
    };
    let left = |rest: Vec<Atom>| Rule {
        head: atom("p", &[v(0), v(2)]),
        body: [rest, vec![atom("p", &[v(1), v(2)])]].concat(),
    };
    // `p(x, z) :- e(x, u), p(u, v), f(v, z)`, with u and v as 1 and 4.
    let both = |body: Vec<Atom>| Rule { head: atom("p", &[v(0), v(2)]), body };
    let within = || atom("p", &[v(1), v(4)]);
    let e = |x, y| atom("e", &[v(x), v(y)]);
    let f = |x, y| atom("f", &[v(x), v(y)]);
    let g = |x, w, y| atom("g", &[x, w, y]);
    let ne = |a, b| atom("ord::ne", &[a, b]);
    vec![
        ("right, a constant", vec![base(), right(vec![g(v(1), c(1), v(2))])]),
        ("left, a constant", vec![base(), left(vec![g(v(0), c(1), v(1))])]),
        ("right, repeated", vec![base(), right(vec![g(v(1), v(2), v(2))])]),
        ("right, turned round", vec![base(), right(vec![e(2, 1)])]),
        ("left, turned round", vec![base(), left(vec![e(1, 0)])]),
        ("right, a third column", vec![base(), right(vec![g(v(1), v(3), v(2))])]),
        ("left, a third column", vec![base(), left(vec![g(v(0), v(3), v(1))])]),
        ("right, tests", vec![base(), right(vec![e(1, 2), ne(v(1), v(2)), ne(v(1), c(2))])]),
        ("right, a test of the third", vec![base(), right(vec![g(v(1), v(3), v(2)), ne(v(3), v(2))])]),
        ("left, a test", vec![base(), left(vec![e(0, 1), ne(v(0), v(1))])]),
        (
            "twice the same relation",
            vec![base(), right(vec![e(1, 2)]), right(vec![e(2, 1)]), left(vec![e(0, 1)])],
        ),
        ("both", vec![base(), both(vec![e(0, 1), within(), f(4, 2)])]),
        ("both, the same generation", vec![base(), both(vec![e(1, 0), within(), e(4, 2)])]),
        ("both, in another order", vec![base(), both(vec![f(4, 2), within(), e(0, 1), ne(v(4), v(2))])]),
        (
            "both, a third column",
            vec![base(), both(vec![g(v(0), v(3), v(1)), within(), g(v(2), v(5), v(4)), ne(v(5), c(1))])],
        ),
        ("both and one side", vec![base(), both(vec![e(0, 1), within(), f(4, 2)]), right(vec![f(1, 2)])]),
        ("both, a constant", vec![base(), both(vec![g(v(0), c(1), v(1)), within(), g(v(4), c(0), v(2))])]),
        ("no pair", vec![base(), right(vec![e(1, 2), atom("ord::lt", &[v(1), v(1)])])]),
        ("right, the ends differ", vec![base(), right(vec![e(1, 2), ne(v(0), v(2))])]),
        (
            "left, the ends differ",
            vec![base(), both(vec![e(0, 1), atom("p", &[v(1), v(2)]), ne(v(2), v(0))])],
        ),
        ("square, the ends differ", vec![base(), right(vec![atom("p", &[v(1), v(2)]), ne(v(0), v(2))])]),
        (
            "both, the ends differ",
            vec![base(), both(vec![e(1, 0), within(), e(4, 2), ne(v(0), v(2)), ne(v(2), v(0))])],
        ),
        (
            "the ends differ, a third column",
            vec![base(), both(vec![g(v(0), v(3), v(1)), within(), g(v(4), v(5), v(2)), ne(v(0), v(2))])],
        ),
        (
            "the ends differ in some rules",
            vec![
                base(),
                right(vec![f(1, 2)]),
                right(vec![e(1, 2), ne(v(0), v(2))]),
                left(vec![e(0, 1)]),
                both(vec![g(v(0), v(3), v(1)), atom("p", &[v(1), v(2)]), ne(v(0), v(2))]),
                right(vec![atom("p", &[v(1), v(2)]), ne(v(0), v(2))]),
            ],
        ),
        (
            "right only, the ends differ in one",
            vec![base(), right(vec![f(1, 2)]), right(vec![g(v(1), v(3), v(2)), ne(v(0), v(2))])],
        ),
    ]
}

/// Rows `(i, w, j)` for the pairs `(i, j)` of a relation, some with several `w`.
fn widened(rng: &mut Rng, pairs: &[Vec<usize>]) -> Vec<Vec<usize>> {
    let mut out = Vec::new();
    for pair in pairs {
        out.extend((0..3).filter(|_| rng.chance(50)).map(|w| vec![pair[0], w, pair[1]]));
        if rng.chance(20) {
            out.push(vec![pair[0], 3 + pair[1], pair[1]]);
        }
    }
    out.sort_unstable();
    out.dedup();
    out
}

#[test]
fn the_dense_plan_gives_what_the_joins_give() {
    // A8: a recursion over a binary relation, its rounds products of bit matrices. The rows,
    // the rounds and the inferences are those of the joins, on every device; every shape
    // the plan takes, alone and together, at sizes on both sides of a multiple of 32.
    let rng = &mut Rng::new(8);
    let shapes = [&dense_shapes()[..4], &dense_shapes_of_atoms()].concat();
    let plain = 4;
    for n in [1usize, 5, 31, 33, 70] {
        for percent in [3, 20, 60] {
            // An atom's pairs are made before the products, which the first shapes try at all sizes.
            let few = n <= 33 && percent <= 20;
            for (at, (what, rules)) in shapes[..if few { shapes.len() } else { plain }].iter().enumerate() {
                let (b, e, f) =
                    (random(rng, n, percent / 2 + 1), random(rng, n, percent), random(rng, n, percent));
                fn as_refs(r: &[Vec<usize>]) -> Vec<&[usize]> {
                    r.iter().map(|x| x.as_slice()).collect()
                }
                let g = widened(rng, &f);
                let (b, e, f, g) = (as_refs(&b), as_refs(&e), as_refs(&f), as_refs(&g));
                let tables: [(&str, usize, &[&[usize]]); 4] =
                    [("b", 2, &b), ("e", 2, &e), ("f", 2, &f), ("g", 3, &g)];
                let mut ranks = program(&tables, &[("p", 2)], rules.clone());
                ranks.dense = Dense::Always;
                // The same relations in columns of type `int`, which hold numbers: the
                // plan takes either kind, as long as all its columns are of one.
                let mut numbers = ranks.clone();
                let number = |t: &mut Term| {
                    let Term::Ctor(c, _) = t else { unreachable!("a constant k{{i}}") };
                    *t = Term::Int((3 * i64::from(c.idx) - 40).into());
                };
                for rows in numbers.tables.values_mut() {
                    Arc::make_mut(rows).iter_mut().flatten().for_each(number);
                }
                for slot in numbers.rules.iter_mut().flat_map(|r| &mut r.body).flat_map(|a| &mut a.args) {
                    if let Slot::Const(t) = slot {
                        number(t);
                    }
                }
                for (p, arity) in [("b", 2), ("e", 2), ("f", 2), ("g", 3), ("p", 2)] {
                    numbers.types.insert(Symbol::new(p), vec![Ty::Int; arity]);
                }
                for (kind, dense) in [("ranks", &ranks), ("numbers", &numbers)] {
                    let what = format!("{what}, {kind}");
                    let joins = Rules { dense: Dense::Never, ..dense.clone() };
                    let expected = evaluate(&Cpu, &joins).unwrap();
                    // The definition goes through every combination of rows: small sizes hold the joins
                    // to it, and the joins hold the products at all of them.
                    if n <= 5 || at < plain && n <= 33 {
                        assert_eq!(expected.rows(), naive(&joins).unwrap(), "{what}, n = {n}");
                    }
                    for (device, found) in [
                        ("cpu", evaluate(&Cpu, dense)),
                        ("cores", evaluate(&Cores::with(3, 1), dense)),
                        ("host", evaluate(&Parallel(Host), dense)),
                        ("spread", spread(dense)),
                    ] {
                        let found = found.unwrap();
                        assert_eq!(
                            found, expected,
                            "{what}, n = {n}, {percent}%, {device}: rows, rounds or inferences"
                        );
                        let took = found
                            .components
                            .iter()
                            .find(|c| c.preds == [Symbol::new("p")])
                            .and_then(|c| c.dense.clone());
                        assert!(took.is_some(), "{what}, n = {n}, {device}: the dense plan was not taken");
                    }
                }
            }
        }
    }
    // Not the form: a third atom, a test on the end that `p` gives, an atom on both ends, a head with one
    // variable twice, a constant beside `p`.
    let base = || dense_shapes()[0].1[0].clone();
    let p = |a, b| atom("p", &[a, b]);
    let e = |a, b| atom("e", &[a, b]);
    let ne = |a, b| atom("ord::ne", &[a, b]);
    let lt = |a, b| atom("ord::lt", &[a, b]);
    for (what, head, body) in [
        ("a third atom", p(v(0), v(2)), vec![p(v(0), v(1)), e(v(1), v(3)), e(v(3), v(2))]),
        ("an order of both ends", p(v(0), v(2)), vec![p(v(0), v(1)), e(v(1), v(2)), lt(v(0), v(2))]),
        ("an end and the middle differ", p(v(0), v(2)), vec![p(v(0), v(1)), e(v(1), v(2)), ne(v(0), v(1))]),
        ("both ends", p(v(0), v(2)), vec![p(v(0), v(1)), atom("g", &[v(1), v(0), v(2)])]),
        ("one variable twice", p(v(0), v(0)), vec![p(v(0), v(1)), e(v(1), v(0))]),
        ("a constant of `p`", p(v(0), v(2)), vec![p(v(0), v(1)), p(v(1), c(0)), e(v(1), v(2))]),
        ("a constant beside it", p(v(0), v(2)), vec![p(v(0), c(1)), e(c(1), v(2))]),
        ("no variable in common", p(v(0), v(2)), vec![p(v(0), v(1)), e(v(3), v(2))]),
        ("negated", p(v(0), v(1)), vec![p(v(0), v(1)), not("e", &[v(0), v(1)])]),
        (
            "both, a test across",
            p(v(0), v(2)),
            vec![e(v(0), v(1)), p(v(1), v(4)), e(v(4), v(2)), ne(v(1), v(4))],
        ),
        (
            "both, an order of the ends",
            p(v(0), v(2)),
            vec![e(v(0), v(1)), p(v(1), v(4)), e(v(4), v(2)), lt(v(0), v(2))],
        ),
        (
            "both, a third in common",
            p(v(0), v(2)),
            vec![atom("g", &[v(0), v(3), v(1)]), p(v(1), v(4)), atom("g", &[v(4), v(3), v(2)])],
        ),
        ("both on one side", p(v(0), v(2)), vec![e(v(0), v(1)), p(v(1), v(2)), e(v(3), v(1))]),
        ("both ends meet", p(v(0), v(2)), vec![e(v(0), v(1)), p(v(1), v(0)), e(v(0), v(2))]),
    ] {
        let g: &[&[usize]] = &[&[0, 1, 2], &[1, 0, 2], &[2, 0, 1]];
        let tables: [(&str, usize, &[&[usize]]); 3] =
            [("b", 2, &[&[0, 1], &[1, 2]]), ("e", 2, &[&[1, 0], &[1, 2], &[2, 1]]), ("g", 3, g)];
        let mut other = program(&tables, &[("p", 2)], vec![base(), Rule { head, body }]);
        other.dense = Dense::Always;
        let found = evaluate(&Cpu, &other).unwrap();
        assert_eq!(found.rows(), naive(&other).unwrap(), "{what}");
        assert!(found.components.iter().all(|c| c.dense.is_none()), "{what}: another form keeps the joins");
    }
    // A recursive clause that can never fire is none: nothing goes on after an empty first round.
    let never = vec![p(v(0), v(1)), e(v(1), v(2)), ne(c(1), c(1))];
    let mut none = program(
        &[("b", 2, &[]), ("e", 2, &[&[0, 1]])],
        &[("p", 2)],
        vec![base(), Rule { head: p(v(0), v(2)), body: never }],
    );
    let joins = evaluate(&Cpu, &Rules { dense: Dense::Never, ..none.clone() }).unwrap();
    none.dense = Dense::Always;
    assert_eq!(evaluate(&Cpu, &none).unwrap(), joins);
    // Columns of two kinds are two domains of codes: `g`'s first is a constant, its last a number.
    let g_of_numbers = [vec![k(0), k(1), Term::Int(0.into())], vec![k(1), k(1), Term::Int(1.into())]];
    let mut kinds = program(
        &[("b", 2, &[&[0, 1]]), ("g", 3, &[])],
        &[("p", 2)],
        vec![base(), Rule { head: p(v(0), v(2)), body: vec![p(v(0), v(1)), atom("g", &[v(1), v(2), v(3)])] }],
    );
    kinds.tables.insert(Symbol::new("g"), g_of_numbers.to_vec().into());
    kinds.types.insert(
        Symbol::new("g"),
        vec![Ty::Data(Symbol::new("k"), vec![]), Ty::Data(Symbol::new("k"), vec![]), Ty::Int],
    );
    kinds.dense = Dense::Always;
    let found = evaluate(&Cpu, &kinds).unwrap();
    assert_eq!(found.rows(), naive(&kinds).unwrap());
    assert!(
        found.components.iter().any(|c| c.dense.is_some()),
        "its number is dropped, the others are of one kind"
    );
}

/// A recursion whose rules all keep the same argument is evaluated for each of its values: the rows, the
/// rounds and the inferences are those of the joins, whatever the atom beside `p` is, on every device. One that keeps
/// none goes on with the joins.
#[test]
fn a_recursion_that_keeps_an_argument_is_evaluated_for_each_of_its_values() {
    let rng = &mut Rng::new(12);
    let shapes = [dense_shapes(), dense_shapes_of_atoms()].concat();
    let mut taken = BTreeMap::new();
    for n in [1usize, 5, 40, 90] {
        for percent in [2, 10] {
            for (what, rules) in &shapes {
                let (b, e, f) = (random(rng, n, percent), random(rng, n, percent), random(rng, n, percent));
                let g = widened(rng, &f);
                fn as_refs(r: &[Vec<usize>]) -> Vec<&[usize]> {
                    r.iter().map(|x| x.as_slice()).collect()
                }
                let (b, e, f, g) = (as_refs(&b), as_refs(&e), as_refs(&f), as_refs(&g));
                let tables: [(&str, usize, &[&[usize]]); 4] =
                    [("b", 2, &b), ("e", 2, &e), ("f", 2, &f), ("g", 3, &g)];
                let mut apart = program(&tables, &[("p", 2)], rules.clone());
                apart.dense = Dense::Apart;
                let joins = Rules { dense: Dense::Never, ..apart.clone() };
                let expected = evaluate(&Cpu, &joins).unwrap();
                for (device, found) in [
                    ("cpu", evaluate(&Cpu, &apart)),
                    ("cores", evaluate(&Cores::with(3, 1), &apart)),
                    ("host", evaluate(&Parallel(Host), &apart)),
                    ("spread", spread(&apart)),
                ] {
                    let what = format!("{what}, n = {n}, {percent} %, {device}");
                    let found = found.unwrap();
                    assert_eq!(found, expected, "{what}: rows, rounds or inferences");
                    let of_p = |e: &streamlog_delta::datalog::Evaluation| {
                        e.components.iter().find(|c| c.preds == [Symbol::new("p")]).cloned().expect("p")
                    };
                    let (found, expected) = (of_p(&found), of_p(&expected));
                    for (round, (a, b)) in found.rounds.iter().zip(&expected.rounds).enumerate() {
                        assert_eq!(
                            (&a.added, a.inferences),
                            (&b.added, b.inferences),
                            "{what}, round {round}"
                        );
                    }
                    assert_eq!(found.rounds.len(), expected.rounds.len(), "{what}");
                    assert!(found.dense.is_none(), "{what}");
                    let rows: usize = found.rounds.iter().map(|r| r.added[0].1).sum();
                    if rows > 0 {
                        let argument = found.apart.map(|a| a.argument);
                        let known =
                            *taken.entry(what.split(", n =").next().unwrap().to_string()).or_insert(argument);
                        assert_eq!(argument, known, "{what}");
                    }
                }
            }
        }
    }
    assert_eq!((taken["right"], taken["left"], taken["twice right"]), (Some(0), Some(1), Some(0)));
    assert_eq!((taken["square"], taken["both sides"], taken["all three"]), (None, None, None));
    let both = |argument| taken.values().filter(|a| **a == Some(argument)).count();
    assert!(both(0) >= 5 && both(1) >= 2, "{taken:?}");
}

/// By itself such a recursion is evaluated for each value if the relation will hold few of all pairs, and by
/// matrices if many; with more constants than the matrices take, always for each value. What it finds is the same.
/// The examples are clear on one thread and on hundreds.
#[test]
fn a_sample_of_the_values_decides_between_them_and_the_matrices() {
    let evaluation = |n: usize, edges: &[Vec<usize>], left: bool| {
        let rows: Vec<&[usize]> = edges.iter().map(|x| x.as_slice()).collect();
        let shapes = dense_shapes();
        let (_, rules) =
            shapes.iter().find(|(what, _)| *what == if left { "left" } else { "right" }).unwrap();
        let auto = program(&[("b", 2, &rows), ("e", 2, &rows)], &[("p", 2)], rules.clone());
        assert_eq!(auto.dense, Dense::Auto);
        let found = evaluate(&Cores::with(3, 1), &auto).unwrap();
        let joins = Rules { dense: Dense::Never, ..auto };
        assert_eq!(found, evaluate(&Cores::with(3, 1), &joins).unwrap(), "n = {n}, left: {left}");
        let p = found.components.iter().find(|c| c.preds == [Symbol::new("p")]).cloned().expect("p");
        (p.dense.is_some(), p.apart.map(|a| (a.argument, a.values)))
    };
    for left in [false, true] {
        let argument = usize::from(left);
        // 400 rings of ten constants: a value has ten of 4,000.
        let rings: Vec<Vec<usize>> = (0..4000).map(|i| vec![i, i / 10 * 10 + (i + 1) % 10]).collect();
        assert_eq!(evaluation(4000, &rings, left), (false, Some((argument, 4000))));
        // The first ten in a ring of their own, and from each of the others two arcs, by which it reaches them all in
        // a few steps: a sample has to look further than the first value.
        let reached = |i: usize, k: usize| if i < 10 { (i + 1) % 10 } else { 10 + (2 * (i - 10) + k) % 3990 };
        let uneven: Vec<Vec<usize>> = (0..8000).map(|i| vec![i / 2, reached(i / 2, i % 2)]).collect();
        assert_eq!(evaluation(4000, &uneven, left), (true, None));
        // Too few constants for either.
        assert_eq!(evaluation(30, &rings[..30], left), (false, None));
        // More than the matrices take: 25,000 chains of three.
        let chains: Vec<Vec<usize>> =
            (0..50_000).map(|i| vec![i / 2 * 3 + i % 2, i / 2 * 3 + i % 2 + 1]).collect();
        assert_eq!(evaluation(75_000, &chains, left), (false, Some((argument, 50_000))));
    }
}

/// By itself a component goes over to the dense plan between any two of its rounds, as soon as that pays: with
/// few pairs to start from after some rounds of joins or row by row, with many at once. Every round is what the
/// joins make of it, also if the component moved to another device before.
#[test]
fn a_component_goes_over_to_the_dense_plan_between_two_rounds() {
    let rng = &mut Rng::new(9);
    // `pairs` random pairs of `n` constants, or paths of 40 constants each, or one ring of all.
    const PATHS: usize = 0;
    const RING: usize = 999;
    let mut relation = |n: usize, pairs: usize| -> Vec<Vec<Term>> {
        let mut rows: Vec<_> = (0..pairs).map(|_| vec![rng.below(n), rng.below(n)]).collect();
        if pairs == PATHS {
            rows = (0..n - 1).filter(|i| i % 40 != 39).map(|i| vec![i, i + 1]).collect();
        }
        if pairs == RING {
            rows = (0..n).map(|i| vec![i, (i + 1) % n]).collect();
        }
        rows.sort_unstable();
        rows.dedup();
        rows.into_iter().map(|row| row.into_iter().map(constant).collect()).collect()
    };
    let rounds = |found: &streamlog_delta::datalog::Evaluation| -> Vec<(usize, u64)> {
        found.components.iter().flat_map(|c| &c.rounds).map(|r| (r.added[0].1, r.inferences)).collect()
    };
    let joining = Cores::new();
    let (mut joins_first, mut rows_first, mut at_once) = (0, 0, 0);
    let (mut never, mut moved, mut on_a_device) = (0, 0, 0);
    // (constants, pairs of `b`, of `e` and `f`)
    for (n, b, e) in [
        (80, 60, 100),
        (100, 100, 90),
        (200, 30, 260),
        (300, 300, 400),
        (400, 400, 380),
        (260, 40, 60),
        // Little is new in a round: what is held decides, in more than one table then.
        (3000, PATHS, PATHS),
        // In the end every constant reaches every one, itself last.
        (131, RING, RING),
        // One pair to begin with, and the relation multiplied decides.
        (450, 1, 9_000),
        // Two relations that decide together, and neither alone.
        (450, 1, 4_000),
        // So few pairs that the first rounds are work for the other site.
        (400, 2, 700),
        (500, 1, 900),
        // Many to multiply, and few of `p` if it stands on one side only.
        (450, 3, 120_000),
    ] {
        let many = e > 100_000;
        let of_atoms = dense_shapes_of_atoms().into_iter().filter(|(what, _)| {
            // Their atoms have no tests, which the count of fitting rows below does not know.
            let of_an_atom = ["right, a constant", "left, a constant", "right, a third column"]
                .contains(what)
                || ["left, a third column", "both, a constant"].contains(what)
                || what.contains("the ends differ") && !what.contains("square") && !what.contains("some");
            e < 1_000 && of_an_atom || e <= 4_000 && *what == "both"
        });
        let shapes = dense_shapes().into_iter().filter(|(what, _)| !many || what.contains("ight"));
        for (what, shape) in shapes.chain(of_atoms) {
            let tables: [(&str, usize, &[&[usize]]); 4] =
                [("b", 2, &[]), ("e", 2, &[]), ("f", 2, &[]), ("g", 3, &[])];
            let mut rules = program(&tables, &[("p", 2)], shape);
            for (name, pairs) in [("b", b), ("e", e), ("f", e)] {
                rules.tables.insert(Symbol::new(name), relation(n, pairs).into());
            }
            // One to three rows for each of its pairs.
            let pairs = relation(n, e).into_iter().enumerate();
            let of_three = pairs.flat_map(|(at, row)| {
                (0..=at % 3).map(move |w| vec![row[0].clone(), constant(w), row[1].clone()])
            });
            rules.tables.insert(Symbol::new("g"), of_three.collect::<Vec<_>>().into());
            let what = format!("{what}, n = {n}");
            let expected = evaluate(&joining, &Rules { dense: Dense::Never, ..rules.clone() }).unwrap();
            let joined = Rules { dense: Dense::Joined, ..rules.clone() };
            // The first site is the faster one for a few rows only.
            let slower = Pace::measured(&[(0, 0.0), (10, 10.0)]);
            let steady = Pace::measured(&[(0, 2.5), (10, 2.5)]);
            let cores = Cores::with(3, 1);
            let moving = [Site::on(&Cpu).pace(Arc::new(slower)), Site::on(&cores).pace(Arc::new(steady))];
            for (device, found) in [
                ("cpu", evaluate(&Cpu, &rules)),
                ("cores", evaluate(&cores, &rules)),
                ("moving", evaluate_spread(&moving, &rules)),
                ("cores, joined", evaluate(&cores, &joined)),
                ("moving, joined", evaluate_spread(&moving, &joined)),
            ] {
                let found = found.unwrap();
                assert_eq!(found, expected, "{what}, {device}: rows, rounds or inferences");
                assert_eq!(rounds(&found), rounds(&expected), "{what}, {device}");
                let component = &found.components[0];
                let Some(dense) = &component.dense else {
                    never += 1;
                    continue;
                };
                assert!((1..component.rounds.len()).contains(&dense.from), "{what}, {device}: {dense:?}");
                // The rule of docs/device-abi.md, on the counts of the joins: after this round and
                // after none before it.
                let pays = |after: usize| {
                    let added = |round: usize| expected.components[0].rounds[round].added[0].1 as f64;
                    let (first, last) = (added(0), added(after - 1));
                    let held = (0..after).map(added).sum::<f64>();
                    // The rows of the table that fit the atom: each is met by the joins.
                    let of = |atom: &Atom| {
                        let fits = |row: &&Vec<Term>| {
                            atom.args.iter().zip(*row).all(|(a, t)| !matches!(a, Slot::Const(c) if c != t))
                        };
                        rules.tables[&atom.pred].iter().filter(fits).count() as f64
                    };
                    // By each recursive rule: what the next joins derive of a row, and the rows multiplied.
                    let by_rule = rules.rules[1..].iter().map(|rule| {
                        let others = rule.body.iter().filter(|a| rules.tables.contains_key(&a.pred));
                        match others.map(of).collect::<Vec<_>>()[..] {
                            [] => (2.0 * held, first),
                            [one] => (one, one),
                            [one, two] => (one * two / dense.n as f64, one + two),
                            _ => unreachable!("no rule of this test"),
                        }
                    });
                    let (derived, multiplied) = by_rule.fold((0.0, 0.0), |s, r| (s.0 + r.0, s.1 + r.1));
                    let elements = (dense.n * dense.n.div_ceil(32)) as f64;
                    8.0 * held + 32.0 * last * derived / dense.n as f64 >= elements || multiplied >= elements
                };
                // Where no argument is kept, the rounds go row by row as soon as the joins have worked through about as many rows as the rules
                // read, until one has many inferences.
                let keeps = |j: usize| {
                    rules.rules[1..].iter().all(|rule| {
                        let own = rule.body.iter().filter(|a| a.pred == rule.head.pred);
                        own.map(|a| a.args[j] == rule.head.args[j]).eq([true])
                    })
                };
                let by_rows = !device.ends_with("joined") && !keeps(0) && !keeps(1);
                let heavy = |after: usize| {
                    let next = expected.components[0].rounds[after].inferences;
                    next > (dense.n * dense.n.div_ceil(32)) as u64 / 2
                };
                let read: BTreeSet<&Symbol> = (rules.rules[1..].iter().flat_map(|rule| &rule.body))
                    .map(|a| &a.pred)
                    .filter(|p| rules.tables.contains_key(*p))
                    .collect();
                let read = read.iter().map(|p| rules.tables[*p].len()).sum::<usize>() as f64;
                let rounds_of = &expected.components[0].rounds;
                let begun = |after: usize| {
                    let inferences: u64 = rounds_of[..after].iter().map(|r| r.inferences).sum();
                    by_rows && inferences as f64 + after as f64 * read / 32.0 >= read
                };
                // The joins ask first whether the matrices pay.
                let from = (1..=dense.from).find(|after| match (1..=*after).find(|r| begun(*r)) {
                    Some(begun) if begun < *after => heavy(*after),
                    Some(_) => pays(*after) || heavy(*after),
                    None => pays(*after),
                });
                rows_first += usize::from(by_rows && dense.from > 1);
                assert_eq!(from, Some(dense.from), "{what}, {device}: {dense:?}");
                joins_first += usize::from(!by_rows && dense.from > 1);
                at_once += usize::from(dense.from == 1);
                moved += usize::from(!component.moves.is_empty());
                // Of a relation with so few pairs every product is computed on the host. `p` itself
                // may become dense, and so
                // may the first of two products in a row.
                let itself = ["square", "all three", "both,"].iter().any(|w| what.starts_with(w));
                assert!(dense.products.is_empty() || e >= 4_000 || itself, "{what}, {device}: {dense:?}");
                on_a_device += usize::from(!dense.products.is_empty());
            }
        }
    }
    let kinds = [joins_first, rows_first, at_once, never, moved, on_a_device];
    eprintln!(
        "after some joins, after some rounds row by row, at once, never, after a move, products on a device: {kinds:?}"
    );
    assert!(kinds.iter().all(|k| *k > 0), "{kinds:?}");
}

/// A multiplier for the placement test: `cpu`'s product, taken from a size on, and counted.
struct Taking {
    name: &'static str,
    from: usize,
    /// How long a product takes at least.
    pause: std::time::Duration,
    calls: std::sync::atomic::AtomicUsize,
    /// How often it was told that an evaluation is done.
    rests: std::sync::atomic::AtomicUsize,
}

impl Taking {
    fn new(name: &'static str, from: usize, milliseconds: u64) -> Taking {
        let pause = std::time::Duration::from_millis(milliseconds);
        Taking { name, from, pause, calls: 0.into(), rests: 0.into() }
    }
}

impl Multiplier for Taking {
    fn name(&self) -> &str {
        self.name
    }

    fn takes(&self, n: usize) -> bool {
        n >= self.from
    }

    fn product(&self, a: &[u32], b: &[u32], n: usize) -> Result<Vec<u32>, String> {
        self.calls.fetch_add(1, std::sync::atomic::Ordering::Relaxed);
        std::thread::sleep(self.pause);
        Cpu.product(&a.to_vec(), &b.to_vec(), n)
    }

    fn rest(&self) {
        self.rests.fetch_add(1, std::sync::atomic::Ordering::Relaxed);
    }
}

#[test]
fn with_trials_the_products_of_the_dense_plan_go_to_the_fastest_multiplier() {
    // A path of 40 constants: 40 products, one a round.
    let steps: Vec<Vec<usize>> = (0..39).map(|i| vec![i, i + 1]).collect();
    let steps: Vec<&[usize]> = steps.iter().map(Vec::as_slice).collect();
    let base = Rule { head: atom("p", &[v(0), v(1)]), body: vec![atom("e", &[v(0), v(1)])] };
    let right = Rule {
        head: atom("p", &[v(0), v(2)]),
        body: vec![atom("p", &[v(0), v(1)]), atom("e", &[v(1), v(2)])],
    };
    let mut rules = program(&[("e", 2, &steps)], &[("p", 2)], vec![base, right]);
    rules.dense = Dense::Always;
    let expected = evaluate(&Cpu, &Rules { dense: Dense::Never, ..rules.clone() }).unwrap();
    let (slow, large, fast) =
        (Taking::new("slow", 0, 5), Taking::new("large", 64, 0), Taking::new("fast", 0, 0));
    let (list, trials): ([&dyn Multiplier; 3], _) = ([&slow, &large, &fast], Trials::new());
    let sites = [Site::on(&Cpu)];
    let calls = |t: &Taking| t.calls.load(std::sync::atomic::Ordering::Relaxed);
    // The first of the list begins, one that does not take the size is passed over, and the fast one has
    // all but a few products as soon as it has been tried.
    for on in ["slow, fast", "fast"] {
        let found =
            evaluate_placed(&sites, Multipliers { list: &list, trials: Some(&trials) }, &rules, MAX_ROWS);
        let found = found.unwrap();
        assert_eq!(found, expected);
        let dense = found.components.iter().find_map(|c| c.dense.clone()).expect("the dense plan");
        assert!(dense.products == on || dense.products == "slow, fast", "{}", dense.products);
    }
    assert_eq!(calls(&large), 0);
    assert!(
        (1..=8).contains(&calls(&slow)) && calls(&slow) + calls(&fast) == 78,
        "{} slow ones",
        calls(&slow)
    );
}

#[test]
fn the_products_of_the_dense_plan_go_to_the_first_multiplier_that_takes_them() {
    // A8, placement: in the order of the list, the first that takes products of the size;
    // without one, the component's own device. The result is the joins' either way.
    fn first<'a>(list: &'a [&'a dyn Multiplier]) -> Multipliers<'a> {
        Multipliers { list, trials: None }
    }
    let rng = &mut Rng::new(80);
    for n in [40usize, 70] {
        let (b, e) = (random(rng, n, 10), random(rng, n, 30));
        let (b, e): (Vec<&[usize]>, Vec<&[usize]>) =
            (b.iter().map(|x| x.as_slice()).collect(), e.iter().map(|x| x.as_slice()).collect());
        let base = Rule { head: atom("p", &[v(0), v(1)]), body: vec![atom("b", &[v(0), v(1)])] };
        let right = Rule {
            head: atom("p", &[v(0), v(2)]),
            body: vec![atom("p", &[v(0), v(1)]), atom("e", &[v(1), v(2)])],
        };
        let mut rules = program(&[("b", 2, &b), ("e", 2, &e)], &[("p", 2)], vec![base, right]);
        rules.dense = Dense::Always;
        let expected = evaluate(&Cpu, &Rules { dense: Dense::Never, ..rules.clone() }).unwrap();
        let large = Taking::new("large", 64, 0);
        let every = Taking::new("every", 0, 0);
        let sites = [Site::on(&Cpu)];
        let products = |found: &streamlog_delta::datalog::Evaluation| {
            found.components.iter().find_map(|c| c.dense.as_ref()).map(|d| (d.n, d.products.clone()))
        };
        let found = evaluate_placed(&sites, first(&[&large, &every]), &rules, MAX_ROWS).unwrap();
        assert_eq!(found, expected, "n = {n}");
        let (domain, on) = products(&found).expect("the dense plan");
        assert_eq!(on, if domain >= 64 { "large" } else { "every" }, "n = {n}, domain {domain}");
        let found = evaluate_placed(&sites, first(&[&large]), &rules, MAX_ROWS).unwrap();
        assert_eq!(found, expected, "n = {n}");
        assert_eq!(products(&found).unwrap().1, if domain >= 64 { "large" } else { "cpu" }, "n = {n}");
        let found = evaluate_placed(&sites, first(&[]), &rules, MAX_ROWS).unwrap();
        assert_eq!(products(&found).unwrap().1, "cpu", "n = {n}: without a list, the own device");
        use std::sync::atomic::Ordering::Relaxed;
        assert_eq!((large.rests.load(Relaxed), every.rests.load(Relaxed)), (2, 1), "one for each evaluation");
        assert_eq!(large.calls.load(Relaxed) > 0, domain >= 64, "n = {n}");
        assert_eq!(every.calls.load(Relaxed) > 0, domain < 64, "n = {n}");
    }
}
