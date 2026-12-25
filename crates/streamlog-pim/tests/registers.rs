//! The search as a machine with registers (`streamlog_pim::ops`, `streamlog_pim::engine`): whatever stays in a
//! register, goes into the frame, is kept with a choice point or stands in the table of values, and
//! whichever clauses are left out or equations made early, the answers are those of the reference traversal,
//! in the same order: with pauses at every step, with collections at every chance, and with both.

use std::time::Duration;
use streamlog_core::{Action, Label, Outcome, Proc, Program, Supply, Term, Var, list};
use streamlog_pim::{Answers, Config, Event, Machine, Next};
use streamlog_psi::search::Traversal;
use streamlog_syntax::{Syntax, load_query};

fn asked(src: &str, syntax: Syntax, query: &str) -> Program {
    let (mut prog, _) = load_query(src, syntax, None, query).unwrap_or_else(|d| panic!("{query}: {d:?}"));
    streamlog_check::elaborate(&mut prog).unwrap_or_else(|e| panic!("{query}: {e:?}"));
    prog
}

/// The answers of the engine, `steps` steps at a time.
fn engine(prog: &Program, steps: u32, collect: Option<usize>, limit: usize) -> Vec<Vec<Term>> {
    let mut answers = Answers::collecting(streamlog_pim::load(prog).unwrap(), collect).unwrap();
    let mut out = Vec::new();
    while out.len() < limit {
        match answers.next(steps) {
            Next::Answer(values) => out.push(values),
            Next::Exhausted => break,
            Next::Paused => {}
        }
    }
    out
}

/// The answers of the reference traversal of the query that the initial process asks.
fn reference(prog: &Program, limit: usize) -> Vec<Vec<Term>> {
    let mut vars: Vec<Var> = Vec::new();
    let mut p = &prog.main;
    let q = loop {
        match p {
            Proc::Exists(x, _, rest) => {
                vars.push(x.clone());
                p = rest;
            }
            Proc::Act(Action::Once(q), _) => break q.clone(),
            other => panic!("not a query: {other:?}"),
        }
    };
    let mut t = Traversal::start(&q, Supply(prog.next_id));
    while t.yielded.len() < limit && t.advance(prog).unwrap() {}
    let value = |eta: &[(Var, Term)], x: &Var| eta.iter().find(|(y, _)| y == x).expect("a value").1.clone();
    t.yielded.iter().map(|eta| vars.iter().map(|x| value(eta, x)).collect()).collect()
}

fn same(src: &str, syntax: Syntax, queries: &[&str]) {
    for query in queries {
        let prog = asked(src, syntax, query);
        let expected = reference(&prog, 60);
        assert!(!expected.is_empty(), "{query}: no answer, which would tell little");
        for (steps, collect) in [(1 << 20, None), (1, None), (1 << 20, Some(0)), (3, Some(0)), (1, Some(0))] {
            assert!(engine(&prog, steps, collect, 60) == expected, "{query}, {steps} steps, {collect:?}");
        }
    }
}

/// The equation that builds an output stands after the last call, as the formal syntax writes it: whether the engine
/// makes it early or not, for an output that is unbound, bound, partly bound, or the same as another one.
#[test]
fn an_output_that_is_built_after_the_last_call() {
    let src = "
data t = e | c(int, t) | d(t, t)

pred app : +t × +t × −t
app(xs, ys, zs) :- xs = e . zs = ys . 0
app(xs, ys, zs) :- (∃x:int) (∃t:t) (∃r:t) xs = c(x, t) . app(t, ys, r) . zs = c(x, r) . 0

pred apart : −t × −t × +t
apart(a, b, l) :- a = e . b = l . 0
apart(a, b, l) :- (∃x:int) (∃t:t) (∃r:t) l = c(x, t) . apart(r, b, t) . a = c(x, r) . 0

pred two : +t × −t × −t
two(l, a, b) :- l = e . a = e . b = e . 0
two(l, a, b) :- (∃x:int) (∃t:t) (∃r:t) l = c(x, t) . two(t, r, b) . a = c(x, r) . 0
two(l, a, b) :- (∃x:int) (∃t:t) (∃r:t) l = c(x, t) . two(t, a, r) . b = c(x, r) . 0

pred pack : +t × −t
pack(l, a) :- (∃b:t) (∃r:t) two(l, b, r) . a = d(b, r) . 0

pred rest : +t × −t × −t
rest(l, a, b) :- (∃x:int) (∃t:t) l = c(x, t) . app(t, l, b) . a = c(x, t) . 0
rest(l, a, b) :- (∃x:int) (∃t:t) l = c(x, t) . app(t, l, b) . a = d(b, b) . 0

pred part : −t × −t
part(a, b) :- (∃x:t) (∃y:t) a = d(x, y) . app(c(1, e), c(2, e), x) . rest(c(3, e), y, b) . a = d(x, y) . 0

pred last : +int × −t
last(n, a) :- ord::le(n, 0) . a = e . 0
last(n, a) :- (∃r:t) (∃m:int) ord::lt(0, n) . int::sub(n, 1, m) . last(m, r) . a = c(n, r) . 0

pred twice : +t × −t × −t
twice(l, w, z) :- (∃x:int) (∃t:t) (∃r:t) l = c(x, t) . w = d(z, z) . app(t, e, r) . z = c(x, r) . w = d(z, z) . 0

pred early : −t × −t
early(y, z) :- twice(c(1, e), d(c(2, e), y), z) . 0
early(y, z) :- twice(c(1, e), d(c(1, e), y), z) . 0
early(y, z) :- twice(c(1, e), d(y, c(1, c(2, e))), z) . 0
early(y, z) :- twice(c(1, c(2, e)), d(y, z), z) . 0

pred same : −t × −t
same(a, b) :- a = b . apart(a, b, c(1, c(1, e))) . 0
";
    same(
        src,
        Syntax::Formal,
        &[
            "app(c(1, c(2, e)), c(3, e), x)",
            "app(c(1, c(2, e)), c(3, e), c(1, x))",
            "app(c(1, c(2, e)), c(3, e), c(1, c(2, c(3, e))))",
            "apart(x, y, c(1, c(2, c(3, e))))",
            "apart(x, c(3, e), c(1, c(2, c(3, e))))",
            "two(c(1, c(2, c(3, e))), x, y)",
            "two(c(1, c(1, e)), x, x)",
            "two(c(1, c(2, e)), c(1, x), y)",
            "pack(c(1, c(2, e)), x)",
            "pack(c(1, c(2, e)), d(x, y))",
            "rest(c(1, c(2, e)), x, y)",
            "rest(c(1, e), c(1, e), y)",
            "part(x, y)",
            "last(7, x)",
            "early(x, y)",
            "twice(c(1, c(2, e)), x, y)",
            "twice(c(1, c(2, e)), d(x, y), z)",
            "apart(x, x, c(1, c(1, e)))",
        ],
    );
}

/// What is made or tested ahead of a call may not end a search that has no answer and goes on for ever. Here `p` gives `e` again
/// and again. In `q` an equation could be made early, but `a` is the same variable as `b`, which the call sees; in `r` the
/// comparison that fails comes after the call.
#[test]
fn a_search_without_end_stays_one() {
    let src = "
data t = e | c(int, t)
pred p : −t
p(a) :- a = e . 0
p(a) :- a = e . p(a) . 0
pred q : −t × −t × +t
q(a, b, l) :- p(b) . a = c(1, l) . 0
pred r : +int × −t
r(n, a) :- p(a) . ord::lt(1, n) . 0
r(n, a) :- a = e . 0
";
    for query in ["q(x, x, e)", "r(0, x)"] {
        let prog = asked(src, Syntax::Formal, query);
        let mut answers = Answers::new(streamlog_pim::load(&prog).unwrap()).unwrap();
        assert_eq!(answers.next(5_000), Next::Paused, "{query}");
    }
    // Otherwise there are answers.
    same(src, Syntax::Formal, &["q(x, y, e)", "r(2, x)"]);
}

/// Which arguments of a call are ground is known from the modes, and their occurs check is left out. Here the second one is
/// an output bound in part, `c(2, y)`, and is unified with its own part `y`: that fails, and must not make a term without end.
#[test]
fn an_output_that_is_bound_in_part_is_not_taken_for_ground() {
    let src = "
data t = e | c(int, t) | d(t, t)
pred gen : −t
gen(a) :- a = e . 0
gen(a) :- (∃t:t) a = c(2, t) . gen(t) . a = c(2, t) . 0
pred p : +int × −t × −t
p(n, a, b) :- a = b . gen(a) . a = b . 0
pred r : −t × −t × +int
r(a, b, n) :- a = b . gen(a) . a = b . 0
pred u : −t × −t
u(x, y) :- x = c(2, y) . x = y . gen(x) . x = y . x = c(2, y) . 0
pred v : −t × −t
v(x, y) :- (∃z:t) x = z . x = d(e, c(1, y)) . y = d(z, e) . gen(x) . x = d(e, c(1, y)) . y = d(z, e) . 0
pred s : −t
s(a) :- (∃x:t) (∃y:t) a = d(x, y) . x = y . gen(x) . x = y . a = d(x, y) . 0
";
    let queries = [
        "p(1, c(2, y), y)",
        "p(1, y, c(2, y))",
        "r(c(2, y), y, 1)",
        "r(y, c(2, y), 1)",
        "s(d(c(2, y), y))",
        "s(d(y, c(2, y)))",
        "u(x, y)",
        "v(x, y)",
    ];
    for query in queries {
        let prog = asked(src, Syntax::Formal, query);
        for collect in [None, Some(0)] {
            let mut answers = Answers::collecting(streamlog_pim::load(&prog).unwrap(), collect).unwrap();
            assert_eq!(answers.next(5_000), Next::Exhausted, "{query}");
        }
    }
}

/// Comparisons of integers before the first call decide which clauses are tried, wherever they stand and whatever is
/// compared: parameters, integers of the program, large integers, and values that are no integers.
#[test]
fn a_comparison_leaves_out_only_clauses_that_fail() {
    let src = r#"
:- pred between(+int, +int, -int).
between(L, H, L) :- L =< H.
between(L, H, X) :- L < H, between(L + 1, H, X).

:- pred sign(+int, -string).
sign(0, "zero").
sign(N, "less") :- N < 0.
sign(N, "more") :- 0 < N.
sign(N, "large") :- N > 1152921504606846975.
sign(N, "edge") :- N == 1152921504606846976.
sign(N, "other") :- N \== 0, N \== 1.

:- data t = one(int) | two(int, int) | word(string).
:- pred kind(+t, +int, -int).
kind(one(X), N, X) :- N > 1.
kind(two(X, Y), N, Z) :- Z = X + Y, N =< 1.
kind(two(X, _), N, X) :- N > 1.
kind(_, 1, 0).
kind(one(X), N, Y) :- Y = X * N, X < N.

:- pred order(+string, +string, -int).
order(A, B, 1) :- A < B.
order(A, B, 2) :- A == B.
order(A, B, 3) :- B < A.
order(A, "b", 4) :- A =< "b".

:- pred late(+int, -int).
late(N, X) :- between(1, 3, X), X < N.
late(N, X) :- X = N + 1, N < 3.

:- pred fib(+int, -int).
fib(0, 0).
fib(1, 1).
fib(N, F) :- N > 1, fib(N - 1, A), fib(N - 2, B), F = A + B.

:- pred within(+int, -int).
within(N, M) :- member(M, {0, 1, 2, 3}), not between(N, 2, M).
within(N, M) :- M = count{X | between(N, 5, X)}, N < 5.
"#;
    same(
        src,
        Syntax::Kl1,
        &[
            "between(3, 7, X)",
            "between(1, 3, X), between(X, 3, Y)",
            "member(N, {-5, 0, 1, 1152921504606846975, 1152921504606846976, 99999999999999999999}), sign(N, S)",
            "member(T, {one(1), one(5), two(1, 2), word(\"x\")}), member(N, {1, 2}), kind(T, N, X)",
            "member(A, {\"a\", \"b\", \"c\"}), member(B, {\"a\", \"b\"}), order(A, B, N)",
            "member(N, {0, 2, 3, 9}), late(N, X)",
            "fib(11, X)",
            "member(N, {0, 1, 2, 5, 6}), within(N, M)",
        ],
    );
}

/// Integers at the end of what a cell holds, 61 bits, made, compared and matched on both sides of it, and values
/// that stand in the table: strings, sets and terms, through choice points, negation and aggregates.
#[test]
fn values_that_no_cell_holds_are_found_again() {
    let src = r#"
:- include(listkit).
:- data t = leaf(string) | node(t, int, t) | empty.

:- pred edge(-int).
edge(X) :- member(X, {-1152921504606846977, -1152921504606846976, -1152921504606846975, -1, 0, 1,
                      1152921504606846974, 1152921504606846975, 1152921504606846976}).
:- pred calc(+int, +int, -int).
calc(X, Y, Z) :- Z = X + Y.
calc(X, Y, Z) :- Z = X - Y.
calc(X, Y, Z) :- Z = X * Y.
calc(X, Y, Z) :- Y \== 0, Z = X div Y.

:- pred words(+int, +string, -list(string)).
words(0, _, []).
words(N, S, [T | R]) :- N > 0, string::concat(S, "x", T), words(N - 1, T, R).

:- pred grown(+int, +string, -t).
grown(0, S, leaf(S)).
grown(N, S, node(L, N, R)) :- N > 0, string::concat(S, "l", A), string::concat(S, "r", B),
                              grown(N - 1, A, L), grown(N - 1, B, R).
:- pred at(+t, -string).
at(leaf(S), S).
at(node(L, _, _), S) :- at(L, S).
at(node(_, _, R), S) :- at(R, S).

:- pred lone(+t, +set(string), -string).
lone(T, S, X) :- at(T, X), not member(X, S).
:- pred most(+t, -string, -int).
most(T, S, N) :- S = max{X | at(T, X)}, N = count{X | at(T, X)}.
"#;
    same(
        src,
        Syntax::Kl1,
        &[
            "edge(X), edge(Y), X < Y, Y - X < 3",
            "member(X, {1152921504606846975, -1152921504606846976}), member(Y, {0, 1, -1, 2}), calc(X, Y, Z)",
            "edge(X), calc(X, 1, Y), calc(Y, 1, X)",
            "words(12, \"a\", L), listkit::elem(X, L), string::length(X, N), N > 9",
            "grown(3, \"s\", T), at(T, S)",
            "grown(2, \"s\", T), lone(T, {\"sll\", \"srr\"}, S), most(T, M, N)",
            "words(3, \"a\", L), member(X, {[\"ax\", \"axx\", \"axxx\"], [\"ax\"]}), X = L, X = [Y | Z]",
            "grown(1, \"s\", T), member(T, {node(leaf(\"sl\"), 1, leaf(\"sr\")), empty, leaf(\"s\")})",
        ],
    );
}

/// More arguments than bits that say which are ground, and more variables than anyone writes.
#[test]
fn a_predicate_with_many_arguments() {
    let n = 70;
    let list = |f: &dyn Fn(usize) -> String| (0..n).map(f).collect::<Vec<_>>().join(", ");
    let src = format!(
        "
:- data t = e | c(int, t).
:- pred turn(+int, {modes}, -t).
turn(0, {a}, X) :- X = c(A0, c(A{last}, e)).
turn(N, {a}, c(B, R)) :- N > 0, near(A1, B), turn(N - 1, {rotated}, R).
:- pred near(+int, -int).
near(X, X).
near(X, Y) :- X mod 7 == 0, Y = X + 1000.
:- pred out(+int, {outs}).
out(N, {vars}) :- {sums}.
:- pred yes(+int).
yes(1).
yes(_).
",
        modes = list(&|_| "+int".into()),
        outs = list(&|_| "-int".into()),
        a = list(&|i| format!("A{i}")),
        rotated = list(&|i| format!("A{}", (i + 1) % n)),
        vars = list(&|i| format!("V{i}")),
        sums = list(&|i| format!("V{i} = N + {i}")),
        last = n - 1,
    );
    let start = list(&|i| i.to_string());
    let vars = list(&|i| format!("V{i}"));
    same(
        &src,
        Syntax::Kl1,
        &[
            &format!("turn(9, {start}, X)"),
            &format!("out(5, {vars}), yes(1), turn(2, {vars}, X)"),
            "yes(1), yes(1), X = 1",
        ],
    );
}

/// After the last answer no choice point is left where only a comparison tells the clauses apart.
#[test]
fn a_clause_that_a_comparison_rules_out_leaves_no_choice_point() {
    let src = ":- pred fac(+int, -int).
fac(0, 1).
fac(N, F) :- N > 0, fac(N - 1, G), F = N * G.
";
    let mut answers =
        Answers::new(streamlog_pim::load(&asked(src, Syntax::Kl1, "fac(20, F)")).unwrap()).unwrap();
    assert_eq!(answers.next(1000), Next::Answer(vec![Term::int(2_432_902_008_176_640_000_i64)]));
    assert!(!answers.more(), "an alternative is left");
    // A step is a call or a return to a choice point: twenty-one calls of `fac`, and one of
    // the predicate that the query is.
    assert_eq!(answers.steps(), 22);
}

/// A query of a process that is one built-in is answered without a search. Where its value fits the output only in part, what
/// it has bound must be taken back, so that the other branch finds the variable unbound.
#[test]
fn a_built_in_that_fits_in_part_binds_nothing() {
    let src = "
:- ext out : ch(list(int)).
:- proc pick(+set(int), +ch(int)).
pick(S, C) :- if set::to_list(S, [X, 5]) then C ! X else X = 9, C ! X.
:- proc less(+int, +ch(int)).
less(Y, C) :- if Y < 5 then C ! 1 else C ! 2.
:- proc ask(+set(int)).
ask(S) :- new C : ch(int, 4), pick(S, C), C ? Y, less(Y, C), C ? Z, once int::add(Y, Z, W), out ! [Y, Z, W].
main :- ask({3, 5}), ask({4, 6}), ask({7}).
";
    let sent = sent(src);
    let list = |v: &[i64]| list(&v.iter().map(|n| Term::int(*n)).collect::<Vec<_>>());
    assert_eq!(sent, [list(&[3, 1, 4]), list(&[9, 2, 11]), list(&[9, 2, 11])]);
}

/// What the program sends to its environment, in order.
fn sent(src: &str) -> Vec<Term> {
    let mut prog = streamlog_syntax::load_kl1(src).unwrap_or_else(|d| panic!("{d:?}"));
    streamlog_check::elaborate(&mut prog).unwrap_or_else(|e| panic!("{e:?}"));
    let machine = Machine::start(streamlog_pim::load(&prog).unwrap(), Config::default());
    let mut sent = Vec::new();
    loop {
        match machine.next_event(Duration::from_secs(20)).expect("the run ends") {
            Event::Label(Label::Out(_, v)) => sent.push(v),
            Event::Halt(outcome) => break assert_eq!(outcome, Outcome::Completed),
            other => panic!("{other:?}"),
        }
    }
    sent
}

/// The values of a task's next frame move to a table of their own, each once: every variable that names one finds it there,
/// also where a call passes the same value several times, and after many calls.
#[test]
fn a_value_that_is_passed_on_twice_is_there_twice() {
    let src = "
:- ext out : ch(list(string)).
:- proc twice(+int, +string, +string, +string).
twice(N, A, B, C) :- if N == 0 then out ! [A, B, C] else once string::concat(B, \"x\", D), twice(N - 1, D, D, C).
main :- once string::concat(\"c\", \"d\", C), twice(3, C, C, C).
";
    let text = |s: &str| Term::Str(s.into());
    assert_eq!(sent(src), [list(&[text("cdxxx"), text("cdxxx"), text("cd")])]);
}

/// A variable goes to the register of its place in the next call at once, unless the parameter there is still to be read; what
/// is there already is not moved; and the rest is moved without overwriting what another argument still needs, in rings as well.
#[test]
fn arguments_that_change_places() {
    let src = r#"
:- data t = e | c(int, t).

:- pred ring(+int, +int, +int, +int, -t).
ring(0, A, B, C, c(A, c(B, c(C, e)))).
ring(N, A, B, C, X) :- N > 0, N mod 3 == 0, ring(N - 1, B, C, A, X).
ring(N, A, B, C, X) :- N > 0, N mod 3 == 1, ring(N - 1, B, A, C, X).
ring(N, A, B, C, X) :- N > 0, N mod 3 == 2, ring(N - 1, A, A + B, B, X).

:- pred two(+int, +int, +int, +int, +int, -t).
two(0, A, B, C, D, c(A, c(B, c(C, c(D, e))))).
two(N, A, B, C, D, X) :- N > 0, two(N - 1, B, A, D, C, X).

% The tail of L would like the place of L, but L is read once more; and the head that of N.
:- pred still(+t, +int, +t, -t).
still(e, N, K, c(N, K)).
still(c(X, L), N, K, Y) :- K == c(X, L), still(L, X, c(N, L), Y).
still(c(X, L), N, K, Y) :- still(L, X + N, c(N, c(X, L)), Y).

:- pred last(+t, +t, +int, -int, -t).
last(e, L, N, N, L).
last(c(X, L), M, N, X, M) :- X < N.
last(c(X, L), M, N, Y, R) :- X >= N, last(M, c(X, c(N, L)), N + X, Y, R), Y > 3.
last(c(_, L), _, N, Y, R) :- last(L, c(N, e), N, Y, R).

% V would like the place of N, with which the same pattern is still compared.
:- data q = q(int, int, q) | z.
:- pred path(+int, +q, -int).
path(N, z, N).
path(N, q(V, N, T), X) :- path(V, T, X).
path(N, q(N, V, T), X) :- path(V, T, X).

% Outputs that stay in their places, one of them bound before the call; outputs that change them.
:- pred outs(+int, -t, -t, -int).
outs(0, e, e, 0).
outs(N, A, B, S) :- N > 0, A = c(N, R), outs(N - 1, R, B, M), A = c(N, R), S = M + N.
outs(N, A, B, S) :- N > 0, outs(N - 1, B, A, S), S < 5.
:- pred bound(+int, -t, -t).
bound(0, e, c(0, e)).
bound(N, A, B) :- N > 0, B = c(N, C), A = C, bound(N - 1, A, C), B = c(N, C).
bound(N, A, B) :- N > 0, A = B, bound(N - 1, A, B), A = B.
bound(N, A, B) :- N > 0, bound(N - 1, B, A).
"#;
    same(
        src,
        Syntax::Kl1,
        &[
            "ring(9, 1, 2, 3, X)",
            "member(N, {0, 1, 2, 3, 4, 5}), ring(N, 10, 20, 30, X)",
            "member(N, {0, 1, 2, 3}), two(N, 1, 2, 3, 4, X)",
            "still(c(1, c(2, c(3, e))), 7, c(1, c(2, c(3, e))), X)",
            "still(c(1, c(2, c(3, e))), 7, e, X)",
            "last(c(5, c(1, c(9, e))), c(2, c(8, e)), 3, X, Y)",
            "path(1, q(2, 1, q(2, 3, q(4, 3, z))), X)",
            "path(1, q(1, 1, q(2, 1, z)), X)",
            "outs(4, A, B, S)",
            "outs(3, A, c(X, Y), S)",
            "outs(2, A, A, S)",
            "bound(3, A, B)",
            "bound(2, A, c(X, A))",
            "bound(1, c(X, A), B)",
        ],
    );
}

/// The formal syntax, where the equation of an output stands after the call and its parameter is kept only then: another
/// variable may have been given the register of the parameter in the meantime.
#[test]
fn a_parameter_that_is_kept_late() {
    let src = "
data t = e | c(int, t) | d(t, t)
pred turn : +t × +t × −t
turn(xs, k, zs) :- xs = e . zs = k . 0
turn(xs, k, zs) :- (∃x:int) (∃t:t) (∃r:t) xs = c(x, t) . turn(k, t, r) . zs = c(x, r) . 0
pred over : +t × −t × +t
over(xs, zs, k) :- xs = e . zs = k . 0
over(xs, zs, k) :- (∃x:int) (∃t:t) (∃r:t) (∃m:t) xs = c(x, t) . m = d(k, xs) . over(t, r, m) . zs = d(m, r) . 0
pred here : +t × −t × +int
here(xs, zs, n) :- xs = e . zs = c(n, e) . 0
here(xs, zs, n) :- (∃x:int) (∃t:t) (∃m:int) (∃r:t) xs = c(x, t) . int::add(x, n, m) . push(t, m, r) . zs = c(m, r) . 0
pred push : +t × +int × −t
push(t, n, r) :- here(t, r, n) . 0
push(t, n, r) :- (∃s:t) here(t, s, n) . r = d(s, s) . 0
pred away : +t × −t
away(xs, zs) :- xs = e . zs = e . 0
away(xs, zs) :- (∃x:int) (∃t:t) (∃r:t) xs = c(x, t) . back(x, t, r) . zs = c(x, r) . 0
pred back : +int × +t × −t
back(n, xs, zs) :- away(xs, zs) . 0
";
    same(
        src,
        Syntax::Formal,
        &[
            "turn(c(1, c(2, c(3, e))), c(4, c(5, e)), x)",
            "turn(c(1, c(2, e)), c(4, e), c(1, x))",
            "over(c(1, c(2, e)), x, c(9, e))",
            "over(c(1, c(2, e)), d(x, y), c(9, e))",
            "here(c(1, c(2, c(3, e))), x, 10)",
            "here(c(1, e), c(11, x), 10)",
            "away(c(1, c(2, c(3, e))), x)",
            "away(c(1, c(2, c(3, e))), c(1, x))",
        ],
    );
}

/// An output that an equation has bound, and that the next call gets in the same place, chooses the clause like any other argument:
/// what is in its register from the call before is still the unbound variable.
#[test]
fn an_argument_bound_since_the_call_chooses_the_clause() {
    let src = ":- data t = e | c(int, t).
:- pred first(+int, -t).
first(N, A) :- A = c(N, e), seen(N, A).
:- pred seen(+int, +t).
seen(_, c(_, _)).
seen(_, e).
:- pred open(+int, -t).
open(N, A) :- A = c(N, B), fill(N, A), A = c(N, B).
:- pred fill(+int, -t).
fill(N, c(N, B)) :- B = c(N, e).
fill(_, e).
";
    for query in ["first(1, X)", "open(1, X)"] {
        let mut answers =
            Answers::new(streamlog_pim::load(&asked(src, Syntax::Kl1, query)).unwrap()).unwrap();
        assert!(matches!(answers.next(1000), Next::Answer(_)), "{query}");
        assert!(!answers.more(), "{query}: an alternative is left");
    }
    same(src, Syntax::Kl1, &["first(1, X)", "open(1, X)"]);
}
