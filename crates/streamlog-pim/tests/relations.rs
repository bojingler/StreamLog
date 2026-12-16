//! `ext(p)(V̄)` of the predicates that only specification v0.12 makes GPU-eligible (§3.6),
//! as the parallel runtime computes it for `tabled all` (`relations.rs`: semi-naive, by
//! relation instances and components), against the reference machine's naive iteration
//! (`streamlog_psi::ext::ext_at`). The two are written apart; here they must agree.

use std::collections::BTreeSet;
use streamlog_check::elaborate;
use streamlog_core::{Action, Mode, Proc, Program, Query, Term};
use streamlog_pim::relations::Relations;
use streamlog_syntax::{Syntax, load_query};

/// The fixture of G22–G33 (§5.1), and predicates of this test: a component of two
/// instances (`even`, `odd`), and aggregates and negated calls over a recursive instance
/// with a relation argument (`nreach`, `back`).
fn source() -> String {
    let read = |name: &str| {
        let path = format!("{}/../../conformance/fixtures/{name}", env!("CARGO_MANIFEST_DIR"));
        std::fs::read_to_string(&path).unwrap_or_else(|e| panic!("{path}: {e}"))
    };
    format!(
        "{}\n{}\n{}",
        read("bulk.sl"),
        read("bulk-v012.sl"),
        "pred even : +set(pair(node, node)) × −node × −node
even(e, x, y) :- (∃z:node) member(pair(x, z), e) . odd(e, z, y) . 0
pred odd : +set(pair(node, node)) × −node × −node
odd(e, x, y) :- member(pair(x, y), e) . 0
odd(e, x, y) :- (∃z:node) member(pair(x, z), e) . even(e, z, y) . 0
pred nreach : +set(pair(node, node)) × −node × −int
nreach(e, x, n) :- (∃y:node) member(pair(x, y), e) . (n = count{z:node | hop(e, x, z)}) . 0
pred back : +set(pair(node, node)) × −node
back(e, x) :- hop(e, a, x) . ¬hop(e, x, a) . 0
"
    )
}

/// The query that the initial process of the program asks.
fn query_of(prog: &Program) -> Query {
    let mut p = &prog.main;
    loop {
        match p {
            Proc::Exists(_, _, rest) => p = rest,
            Proc::Act(Action::Once(q), _) => return q.clone(),
            other => panic!("not a query: {other:?}"),
        }
    }
}

/// The program asked the query, the predicate and the values at its relation positions.
fn asked(src: &str, query: &str) -> (Program, Query, Vec<Term>) {
    let (mut prog, _) =
        load_query(src, Syntax::Formal, None, query).unwrap_or_else(|d| panic!("{query}: {d:?}"));
    elaborate(&mut prog).unwrap_or_else(|e| panic!("{query}: {e:?}"));
    let q = query_of(&prog);
    let vs: Vec<Term> = prog.preds[&q.pred]
        .params
        .iter()
        .zip(&q.args)
        .filter(|((m, _), _)| *m == Mode::In)
        .map(|(_, a)| a.clone())
        .collect();
    assert!(vs.iter().all(Term::is_ground), "{query}: the relation arguments are values");
    (prog, q, vs)
}

#[test]
fn the_extensions_of_v012_predicates_are_those_of_the_reference_machine() {
    let src = source();
    let mut sizes = Vec::new();
    for query in [
        "root(x)",
        "nopath(x, y)",
        "far(x)",
        "deg(x, n)",
        "total(x, n)",
        "least(x, m)",
        "first(m)",
        "ntwo(n)",
        "dbl(x, k)",
        "hop({pair(a, b), pair(b, c), pair(c, d)}, x, y)",
        "hop({pair(a, b), pair(b, a)}, x, y)",
        "hop({pair(c, c)}, x, y)",
        "fresh({a, c}, x)",
        "fresh({d}, x)",
        "even({pair(a, b), pair(b, c), pair(c, d), pair(d, a)}, x, y)",
        "odd({pair(a, b), pair(b, c), pair(c, a)}, x, y)",
        "nreach({pair(a, b), pair(b, c), pair(c, d)}, x, n)",
        "back({pair(a, b), pair(b, c), pair(c, a), pair(a, d)}, x)",
    ] {
        let (prog, q, vs) = asked(&src, query);
        let theirs: BTreeSet<Vec<Term>> = streamlog_psi::ext::ext_at(&prog, &q.pred, &vs)
            .unwrap_or_else(|e| panic!("{query}: the reference machine: {e}"))
            .into_iter()
            .collect();
        let relations = Relations::new(&prog, [&q.pred]);
        let ours = relations.ext_at(&q.pred, &vs).unwrap_or_else(|e| panic!("{query}: {e}"));
        assert_eq!(*ours, theirs, "{query}");
        // Asked again, the kept extension answers.
        assert_eq!(*relations.ext_at(&q.pred, &vs).unwrap(), theirs, "{query}, kept");
        sizes.push((query, theirs.len()));
    }
    // A few sizes, to show that the comparison is not between empty sets: the pairs that
    // the chain a→b→c→d connects, the strongly connected cycle a⇄b, the lengths of a cycle
    // of four that are odd, and the nodes `a` reaches in the cycle a→b→c→a with `d` aside,
    // less those that reach `a` back.
    let size = |q: &str| sizes.iter().find(|(query, _)| *query == q).map(|(_, n)| *n);
    assert_eq!(size("hop({pair(a, b), pair(b, c), pair(c, d)}, x, y)"), Some(6));
    assert_eq!(size("hop({pair(a, b), pair(b, a)}, x, y)"), Some(4));
    assert_eq!(size("even({pair(a, b), pair(b, c), pair(c, d), pair(d, a)}, x, y)"), Some(8));
    assert_eq!(size("back({pair(a, b), pair(b, c), pair(c, a), pair(a, d)}, x)"), Some(1));
    assert_eq!(size("nreach({pair(a, b), pair(b, c), pair(c, d)}, x, n)"), Some(3));
}

/// Instances that one query computed are kept: a later query of another instance that
/// uses them reads them, and gets what a fresh evaluation gets.
#[test]
fn kept_instances_serve_later_queries() {
    let src = source();
    let chain = "{pair(a, b), pair(b, c), pair(c, d)}";
    let (prog, hop, vs) = asked(&src, &format!("hop({chain}, x, y)"));
    let (_, nreach, _) = asked(&src, &format!("nreach({chain}, x, n)"));
    let (_, back, _) = asked(&src, &format!("back({chain}, x)"));
    let relations = Relations::new(&prog, [&hop.pred, &nreach.pred, &back.pred]);
    let hops = relations.ext_at(&hop.pred, &vs).unwrap();
    for q in [&nreach, &back] {
        let after = relations.ext_at(&q.pred, &vs).unwrap();
        let fresh = Relations::new(&prog, [&q.pred]).ext_at(&q.pred, &vs).unwrap();
        assert_eq!(after, fresh, "{}", q.pred);
    }
    assert_eq!(hops.len(), 6);
}
