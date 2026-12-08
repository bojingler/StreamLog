//! `ext(p)` through the primitives of a device, on cases worked by hand and on generated
//! rules, against the definition.

use std::collections::BTreeMap;
use streamlog_core::{Symbol, Term};
use streamlog_delta::conformance::{self, Rng, constant};
use streamlog_delta::datalog::{Atom, Rule, Rules, Slot, evaluate, evaluate_within, naive};
use streamlog_delta::{Cpu, Host, Parallel};

fn k(i: usize) -> Term {
    constant(i)
}

fn atom(pred: &str, args: &[Slot]) -> Atom {
    Atom { pred: Symbol::new(pred), args: args.to_vec() }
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
        out.tables.insert(Symbol::new(name), rows(facts));
        out.arity.insert(Symbol::new(name), *arity);
    }
    for (name, arity) in derived {
        out.arity.insert(Symbol::new(name), *arity);
    }
    out
}

/// The extension on `cpu`, checked against the definition and against the kernels.
fn ext(rules: &Rules) -> (BTreeMap<String, Vec<Vec<Term>>>, usize, u64) {
    let found = evaluate(&Cpu, rules).unwrap();
    assert_eq!(found.ext, naive(rules).unwrap(), "the device differs from the definition");
    assert_eq!(evaluate(&Parallel(Host), rules).unwrap(), found, "the kernels differ from `cpu`");
    (found.ext.iter().map(|(p, r)| (p.to_string(), r.clone())).collect(), found.rounds, found.inferences)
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
}

#[test]
fn generated_rules_give_the_least_model() {
    let (mut nonempty, mut recursive_rounds, mut inferences) = (0, 0, 0);
    for seed in 0..600 {
        let rules = conformance::rules(&mut Rng::new(seed));
        let definition = naive(&rules).unwrap();
        let found = evaluate(&Cpu, &rules).unwrap_or_else(|why| panic!("seed {seed}: {why}\n{rules:?}"));
        assert_eq!(found.ext, definition, "seed {seed}\n{rules:?}");
        let on_kernels = evaluate(&Parallel(Host), &rules).unwrap_or_else(|why| panic!("seed {seed}: {why}"));
        assert_eq!(on_kernels, found, "seed {seed}\n{rules:?}");
        nonempty += definition.values().filter(|rows| !rows.is_empty()).count();
        recursive_rounds += usize::from(found.rounds > 2);
        inferences += found.inferences;
    }
    eprintln!(
        "{nonempty} relations with rows; {recursive_rounds} evaluations of more than two rounds; {inferences} inferences"
    );
    assert!(nonempty > 100 && recursive_rounds > 20, "the generated rules are not varied enough");
}
