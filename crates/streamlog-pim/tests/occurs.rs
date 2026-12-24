//! The occurs check of unification (§1.7) with the marks of ground terms in the store
//! (`streamlog_pim::store`): a cell bound to a term found ground is marked, and the check
//! does not look inside it. A mark on a term that is not ground, or one that outlives a
//! binding it relies on, lets a variable be bound to a term that contains it.
//!
//! In a well-moded program such a cycle does not change an answer: every variable must be
//! ground when its body finishes, and a finite ground term never unifies with a cyclic
//! one. It changes termination instead. Where the occurs check makes a clause fail, a
//! missed check makes `gen` below run along the cycle for ever. So each test runs a query
//! that must fail at once, and gives it a few seconds.

use std::sync::Arc;
use std::time::Duration;
use streamlog_check::elaborate;
use streamlog_core::{Label, Outcome};
use streamlog_pim::code::Code;
use streamlog_pim::{Config, Event, Machine};
use streamlog_syntax::load_formal;

fn load(src: &str) -> Arc<Code> {
    let mut prog = load_formal(src).unwrap_or_else(|ds| panic!("{ds:?}"));
    elaborate(&mut prog).unwrap_or_else(|es| panic!("{es:?}"));
    streamlog_pim::load(&prog).unwrap_or_else(|e| panic!("{e}"))
}

/// `gen(y)` binds `y` to a list of bits and, when `y` is bound already, walks it to its
/// end: along a cyclic list it never ends. (Its last equation repeats the first, so that
/// the checker knows `y` to be ground at the end, §2.4 (p-end).)
fn program(preds: &str, query: &str) -> String {
    format!(
        "data bit = a | b
Ext: out : ch(list(bit))

pred bit : −bit
bit(d) :- d = a . 0
bit(d) :- d = b . 0
pred gen : −list(bit)
gen(y) :- y = nil . 0
gen(y) :- (∃d:bit) (∃t:list(bit)) y = cons(d, t) . bit(d) . gen(t) . y = cons(d, t) . 0
{preds}
P₀ = (∃r:list(bit)) if {query}(r) then out⟨cons(a, nil)⟩ . 0 else out⟨nil⟩ . 0
"
    )
}

/// Runs the program, which must send `nil` (the query failed) and complete, with one
/// worker and with several that split the search.
fn fails_at_once(src: &str, what: &str) {
    let code = load(src);
    // Without giving frames back, and with a collection before every step (`Some(0)`), which moves
    // the cells the marks are on.
    for (workers, quantum, collect) in
        [(1, 256, None), (1, 256, Some(0)), (4, 1, Some(0)), (4, 1, None), (16, 7, Some(1))]
    {
        let machine = Machine::start(code.clone(), Config { collect, workers, quantum, ..Config::default() });
        let mut sent = None;
        loop {
            let Some(event) = machine.next_event(Duration::from_secs(5)) else {
                panic!(
                    "{what}, {workers} workers, quantum {quantum}: no end within 5 s (a missed occurs check?)"
                );
            };
            match event {
                Event::Label(Label::Out(_, v)) => sent = Some(v),
                Event::Halt(outcome) => {
                    assert_eq!(outcome, Outcome::Completed, "{what}, {workers} workers");
                    break;
                }
                other => panic!("{what}: unexpected {other:?}"),
            }
        }
        assert_eq!(sent.map(|v| v.to_string()).as_deref(), Some("nil"), "{what}, {workers} workers");
    }
}

#[test]
fn a_term_that_is_not_ground_is_not_marked() {
    // `x` is bound to a term with `v` unbound; a mark on `x` would hide `v` from the check
    // of `v = cons(b, x)`.
    fails_at_once(
        &program(
            "pred cyc : −list(bit)
cyc(r) :- (∃x:list(bit)) (∃v:list(bit)) x = cons(a, v) . v = cons(b, x) . gen(x) . gen(v) . r = nil . 0
",
            "cyc",
        ),
        "cyc",
    );
}

/// The variable is itself an argument of the term, which the check sees at its first look: in an
/// equation that puts the term together, there under another name, and where both sides are
/// arguments of a call.
#[test]
fn a_variable_is_not_bound_to_a_term_directly_over_it() {
    for (body, what) in [
        ("x = cons(a, x) . gen(x)", "in one equation"),
        ("(∃y:list(bit)) x = y . y = cons(a, x) . gen(x) . gen(y)", "under another name"),
        (
            "(∃y:list(bit)) y = x . x = cons(a, y) . gen(x) . gen(y)",
            "under another name, the other way round",
        ),
        ("same(x, cons(a, x)) . gen(x)", "in a call"),
        ("same(cons(a, x), x) . gen(x)", "in a call, the other way round"),
    ] {
        let preds = format!(
            "pred same : −list(bit) × −list(bit)
same(u, w) :- u = w . gen(u) . gen(w) . 0
pred cyc : −list(bit)
cyc(r) :- (∃x:list(bit)) {body} . r = nil . 0
"
        );
        fails_at_once(&program(&preds, "cyc"), what);
    }
}

#[test]
fn a_mark_does_not_outlive_a_binding_it_relies_on() {
    // In the first clause of `q`, `v` is bound to `nil`, so the term of `c` is ground when
    // `u = cons(a, c)` checks it. The cell of `c` is older than the choice point of `q`, so its
    // mark must be taken back with the binding of `v`: one that stayed would hide `v` from the
    // check of `x = cons(b, y)` in the second clause, where `y` holds `c`.
    fails_at_once(
        &program(
            "pred q : −list(bit) × −list(bit)
q(x, y) :- x = nil . gen(y) . 0
q(x, y) :- x = cons(b, y) . gen(x) . gen(y) . 0
pred late : −list(bit)
late(r) :- (∃v:list(bit)) (∃c:list(bit)) (∃u:list(bit)) c = cons(a, v) . q(v, cons(a, c)) . u = cons(a, c) . v = cons(b, nil) . r = nil . 0
",
            "late",
        ),
        "late",
    );
}

#[test]
fn a_mark_is_not_handed_over_with_a_part_of_the_search() {
    // As above, but the first clause of `q` stays busy after the mark on `c` is made, so an
    // idle worker takes the second clause, with a copy of the store as it was at the choice
    // point. The binding of `v` is undone in the copy, and the mark on `c` must be too.
    fails_at_once(
        &program(
            "pred q : −list(bit) × −list(bit)
q(x, y) :- x = nil . gen(y) . 0
q(x, y) :- x = cons(b, y) . gen(x) . gen(y) . 0
pred spin : +int
spin(n) :- n = 0 . 0
spin(n) :- n > 0 . spin(n - 1) . 0
pred late : −list(bit)
late(r) :- (∃v:list(bit)) (∃c:list(bit)) (∃u:list(bit)) c = cons(a, v) . q(v, cons(a, c)) . u = cons(a, c) . spin(100000) . v = cons(b, nil) . r = nil . 0
",
            "late",
        ),
        "late, handed over",
    );
}

#[test]
fn a_list_older_than_an_open_choice_is_checked_once() {
    // The list is built from its front, so none of its cells is ground when it is bound, and
    // `walk` goes along it while the second clause of `p` is open. Each step binds `t` to the
    // rest of the list. If a check that found the rest ground left no mark, because the list is
    // older than that choice, each step would read the rest again: 50,000 elements would take
    // over a billion steps, minutes in a build for tests.
    let src = "data bit = a | b
Ext: out : ch(int)

pred mk : +int × −list(bit)
mk(n, l) :- n = 0 . l = nil . 0
mk(n, l) :- n > 0 . (∃h:bit) (∃t:list(bit)) l = cons(h, t) . mk(n - 1, t) . h = a . l = cons(h, t) . 0
pred walk : +list(bit) × −int
walk(xs, n) :- xs = nil . n = 7 . 0
walk(xs, n) :- (∃x:bit) (∃t:list(bit)) xs = cons(x, t) . walk(t, n) . 0
pred p : +list(bit) × −int
p(xs, n) :- walk(xs, n) . 0
p(xs, n) :- n = 8 . 0
pred q : −int
q(n) :- (∃l:list(bit)) mk(50000, l) . p(l, n) . 0

P₀ = (∃n:int) once q(n) . out⟨n⟩ . 0
";
    let machine = Machine::start(load(src), Config { collect: Some(1), workers: 1, ..Config::default() });
    match machine.next_event(Duration::from_secs(20)) {
        Some(Event::Label(Label::Out(_, v))) => assert_eq!(v.to_string(), "7"),
        other => panic!("no answer within 20 s, but {other:?}"),
    }
}

#[test]
fn a_long_list_reversed_twice_is_the_list() {
    // The naive reverse builds its result one cell at a time, and every binding of a
    // variable to a list checks the list: with the marks, the check stops at the first
    // marked cell. Reversed twice, 400 elements must come back as they were.
    let list =
        (0..400).fold("nil".to_string(), |t, i| format!("cons({}, {t})", if i % 3 == 0 { "b" } else { "a" }));
    let src = format!(
        "data bit = a | b
Ext: out : ch(list(bit))

pred app : +list(bit) × +list(bit) × −list(bit)
app(xs, ys, zs) :- xs = nil . zs = ys . 0
app(xs, ys, zs) :- (∃x:bit) (∃t:list(bit)) (∃r:list(bit)) xs = cons(x, t) . app(t, ys, r) . zs = cons(x, r) . 0
pred nrev : +list(bit) × −list(bit)
nrev(xs, ys) :- xs = nil . ys = nil . 0
nrev(xs, ys) :- (∃x:bit) (∃t:list(bit)) (∃r:list(bit)) xs = cons(x, t) . nrev(t, r) . app(r, cons(x, nil), ys) . 0
pred twice : −list(bit)
twice(w) :- (∃v:list(bit)) nrev({list}, v) . nrev(v, w) . 0

P₀ = (∃w:list(bit)) once twice(w) . out⟨w⟩ . 0
"
    );
    let code = load(&src);
    for workers in [1, 4] {
        let machine = Machine::start(code.clone(), Config { collect: Some(1), workers, ..Config::default() });
        let mut sent = None;
        loop {
            match machine.next_event(Duration::from_secs(60)).expect("the run ends within a minute") {
                Event::Label(Label::Out(_, v)) => sent = Some(v),
                Event::Halt(outcome) => {
                    assert_eq!(outcome, Outcome::Completed);
                    break;
                }
                other => panic!("unexpected {other:?}"),
            }
        }
        let strip = |t: String| t.replace(' ', "");
        assert_eq!(sent.map(|v| strip(v.to_string())), Some(strip(list.clone())), "{workers} workers");
    }
}
