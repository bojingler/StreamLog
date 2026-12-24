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

/// Predicates that read a relation by values in its last column, in the middle and last of
/// three, in all of them, twice in one atom, and inside a term of which one part is known:
/// every way a call can narrow the rows it reads, on relations that are complete and on ones
/// that grow with the rounds.
const NARROWED: &str = "pred left : +set(pair(node, node)) × −node × −node
left(e, x, y) :- member(pair(x, y), e) . 0
left(e, x, y) :- (∃z:node) member(pair(z, y), e) . left(e, x, z) . 0
pred square : +set(pair(node, node)) × −node × −node
square(e, x, y) :- member(pair(x, y), e) . 0
square(e, x, y) :- (∃z:node) square(e, z, y) . square(e, x, z) . 0
pred loop : +set(pair(node, node)) × −node
loop(e, x) :- square(e, x, x) . 0
pred both : +set(pair(node, node)) × −node × −node
both(e, x, y) :- square(e, x, y) . square(e, y, x) . 0
pred path3 : +set(pair(node, node)) × −node × −node × −node
path3(e, x, y, z) :- member(pair(x, y), e) . member(pair(y, z), e) . 0
pred over : +set(pair(node, node)) × −node × −node
over(e, x, z) :- (∃y:node) member(pair(y, z), e) . path3(e, x, y, z) . 0
pred ends : +set(pair(node, node)) × −node × −node
ends(e, x, z) :- (∃y:node) member(pair(x, z), e) . path3(e, x, y, z) . 0
pred arc : +set(pair(node, node)) × −pair(node, node)
arc(e, t) :- member(t, e) . 0
pred next : +set(pair(node, node)) × −node × −node
next(e, x, y) :- (∃z:node) arc(e, pair(x, z)) . arc(e, pair(z, y)) . 0
pred before : +set(pair(node, node)) × −node × −int
before(e, y, n) :- (∃z:node) member(pair(y, z), e) . (n = count{x:node | left(e, x, y)}) . 0
";

#[test]
fn every_way_to_narrow_the_rows_gives_what_reading_all_of_them_gives() {
    let src = format!("{}\n{NARROWED}", source());
    let nodes = ["a", "b", "c", "d"];
    let mut rows = std::collections::BTreeMap::new();
    let mut state = 7u32;
    for _ in 0..24 {
        // A graph of about a third of the sixteen pairs.
        let mut graph = Vec::new();
        for x in nodes {
            for y in nodes {
                state = state.wrapping_mul(1_664_525).wrapping_add(1_013_904_223);
                if (state >> 16) % 3 == 0 {
                    graph.push(format!("pair({x}, {y})"));
                }
            }
        }
        let graph = graph.join(", ");
        for (pred, outputs) in [
            ("left", "x, y"),
            ("square", "x, y"),
            ("loop", "x"),
            ("both", "x, y"),
            ("path3", "x, y, z"),
            ("over", "x, z"),
            ("ends", "x, z"),
            ("next", "x, y"),
            ("before", "x, n"),
        ] {
            let query = format!("{pred}({{{graph}}}, {outputs})");
            let (prog, q, vs) = asked(&src, &query);
            let theirs: BTreeSet<Vec<Term>> = streamlog_psi::ext::ext_at(&prog, &q.pred, &vs)
                .unwrap_or_else(|e| panic!("{query}: the reference machine: {e}"))
                .into_iter()
                .collect();
            let ours = Relations::new(&prog, [&q.pred]).ext_at(&q.pred, &vs);
            assert_eq!(*ours.unwrap_or_else(|e| panic!("{query}: {e}")), theirs, "{query}");
            *rows.entry(pred).or_insert(0) += theirs.len();
        }
    }
    for (pred, found) in rows {
        assert!(found >= 24, "`{pred}` has {found} rows in all: the graphs show little");
    }
}

/// The balanced stretches of `(())((()))`, a line of ten steps, the opening ones in `e` and the
/// closing ones in `f`. The whole line is two stretches put together that are found in
/// different rounds, both after the relation is first read by its last column: the index
/// must have grown with it. (In a transitive closure the first rows are enough, and an
/// index that never grows is not noticed.)
#[test]
fn an_index_grows_with_its_relation() {
    let src = "pred bal : +set(pair(int, int)) × +set(pair(int, int)) × −int × −int
bal(e, f, x, y) :- (∃z:int) member(pair(x, z), e) . member(pair(z, y), f) . 0
bal(e, f, x, y) :- (∃z:int)(∃w:int) member(pair(x, z), e) . bal(e, f, z, w) . member(pair(w, y), f) . 0
bal(e, f, x, y) :- (∃z:int) bal(e, f, z, y) . bal(e, f, x, z) . 0
";
    let steps = |of: char| -> String {
        let line = "(())((()))".chars().enumerate().filter(|(_, c)| *c == of);
        line.map(|(i, _)| format!("pair({i}, {})", i + 1)).collect::<Vec<_>>().join(", ")
    };
    let (prog, q, vs) = asked(src, &format!("bal({{{}}}, {{{}}}, x, y)", steps('('), steps(')')));
    let theirs: BTreeSet<Vec<Term>> =
        streamlog_psi::ext::ext_at(&prog, &q.pred, &vs).unwrap().into_iter().collect();
    let ours = Relations::new(&prog, [&q.pred]).ext_at(&q.pred, &vs).unwrap();
    assert_eq!(*ours, theirs);
    let found: Vec<String> = theirs.iter().map(|row| format!("{},{}", row[0], row[1])).collect();
    assert_eq!(found, ["0,4", "0,10", "1,3", "4,10", "5,9", "6,8"]);
}
