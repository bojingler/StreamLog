//! Unification in the store of a task (`streamlog_pim::store`): a term of the code is read
//! in a frame, so the same term of the code in the same frame is the same term, and
//! unifies with itself at once, while the same term of the code in two frames may be two
//! different terms.

use std::sync::Arc;
use std::time::Duration;
use streamlog_check::elaborate;
use streamlog_core::{Ctor, Label, Outcome, Symbol, Term};
use streamlog_pim::code::Code;
use streamlog_pim::{Config, Event, Machine};
use streamlog_syntax::load_formal;

fn load(src: &str) -> Arc<Code> {
    let mut prog = load_formal(src).unwrap_or_else(|ds| panic!("{ds:?}"));
    elaborate(&mut prog).unwrap_or_else(|es| panic!("{es:?}"));
    streamlog_pim::load(&prog).unwrap_or_else(|e| panic!("{e}"))
}

/// Runs to completion with this many workers and returns what was sent; waits two
/// minutes at most for each event.
fn run(code: &Arc<Code>, workers: usize) -> Vec<Term> {
    let machine = Machine::start(code.clone(), Config { collect: Some(1), workers, ..Config::default() });
    let mut sent = Vec::new();
    loop {
        match machine.next_event(Duration::from_secs(120)) {
            Some(Event::Label(Label::Out(_, v))) => sent.push(v),
            Some(Event::Halt(outcome)) => {
                assert_eq!(outcome, Outcome::Completed, "{workers} workers");
                return sent;
            }
            Some(other) => panic!("{workers} workers: unexpected {other:?}"),
            None => panic!("{workers} workers: no event within two minutes"),
        }
    }
}

/// `down(n, y)` builds a list of `n` elements the way an output pattern in a clause head
/// is expanded (`docs/language/syntax.md`, *Patterns and clause sets*): the equation of the output
/// stands at the front of the body and again at its end, where it unifies the term the
/// first one bound with itself. Until 0.1.30 that second unification walked the whole list
/// built below it, so a list of `n` elements cost a square of `n` (on the Linux machine
/// 2.1 s for 8,000 elements and over a minute for 64,000), and the naive reverse a cube.
/// Here 100,000 elements, which took several minutes then, must come within the two
/// minutes that `run` waits.
#[test]
fn an_output_equation_repeated_at_the_end_does_not_walk_the_output_again() {
    let n = 100_000;
    let code = load(&format!(
        "data bit = a | b
Ext: out : ch(list(bit))
pred down : +int × −list(bit)
down(n, y) :- n = 0 . y = nil . 0
down(n, y) :- (∃t:list(bit)) y = cons(a, t) . ord::lt(0, n) . (∃m:int) int::sub(n, 1, m) . down(m, t) . y = cons(a, t) . 0
P₀ = (∃r:list(bit)) if down({n}, r) then out⟨r⟩ . 0 else out⟨nil⟩ . 0
"
    ));
    let cons = Ctor { name: Symbol::new("cons"), idx: 1 };
    let list = (0..n).fold(Term::constant("nil", 0), |t, _| {
        Term::Ctor(cons.clone(), vec![Term::constant("a", 0), t].into())
    });
    for workers in [1, 4] {
        assert_eq!(run(&code, workers), vec![list.clone()], "{workers} workers");
    }
}

/// `one(n, y)` binds `y` to the term `cons(n, nil)` of its clause, read in the frame of its
/// call, so `a` and `b` below are bound to the same term of the code in two frames: equal
/// for `one(1, a)` and `one(1, b)`, different for `one(1, a)` and `one(2, b)`. Taking the
/// same term of the code for the same term whatever its frame would make both equal.
#[test]
fn the_same_term_of_the_code_in_two_frames_is_compared_by_its_variables() {
    let code = load(
        "Ext: out : ch(int)
pred one : +int × −list(int)
one(n, y) :- y = cons(n, nil) . 0
pred equal : +int × +int × −int
equal(i, j, r) :- (∃a:list(int)) (∃b:list(int)) one(i, a) . one(j, b) . a = b . r = 1 . 0
P₀ = (∃r:int) (∃s:int) if equal(1, 1, r) then out⟨r⟩ . (if equal(1, 2, s) then out⟨s⟩ . 0 else out⟨0⟩ . 0) else out⟨0⟩ . 0
",
    );
    for workers in [1, 4] {
        assert_eq!(
            run(&code, workers),
            vec![Term::Int(1i64.into()), Term::Int(0i64.into())],
            "{workers} workers"
        );
    }
}
