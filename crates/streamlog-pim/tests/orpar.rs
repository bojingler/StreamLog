//! Or-parallel `all` (`streamlog_pim::orpar`): parts of the search tree of one query are
//! searched by idle workers, and the query still yields the set of answers of the
//! reference traversal, or stays in the query when that traversal is infinite (§4.3, the
//! per-query obligation after Theorem 4).

use std::sync::Arc;
use std::time::Duration;
use streamlog_check::elaborate;
use streamlog_core::{Label, Outcome, Term};
use streamlog_pim::code::Code;
use streamlog_pim::{Config, Event, Machine};
use streamlog_syntax::load_formal;

fn load(src: &str) -> Arc<Code> {
    let mut prog = load_formal(src).unwrap_or_else(|ds| panic!("{ds:?}"));
    elaborate(&mut prog).unwrap_or_else(|es| panic!("{es:?}"));
    streamlog_pim::load(&prog).unwrap_or_else(|e| panic!("{e}"))
}

/// The words of `n` letters over `{a, b}`: a search tree with `2ⁿ` answers.
fn words(n: usize) -> String {
    let length = (0..n).fold("z".to_string(), |t, _| format!("s({t})"));
    format!(
        "data bit = a | b
data nat = z | s(nat)
Ext: out : ch(set(list(bit)))

pred digit : −bit
digit(x) :- x = a . 0
digit(x) :- x = b . 0
pred word : +nat × −list(bit)
word(n, w) :- n = z . w = nil . 0
word(n, w) :- (∃m:nat) (∃x:bit) (∃v:list(bit)) n = s(m) . digit(x) . word(m, v) . w = cons(x, v) . 0

P₀ = (∃r:set(list(bit))) (∃w:list(bit)) (r = all(w : word({length}, w))) . out⟨r⟩ . 0
"
    )
}

/// The value sent on `out`, the outcome, and the parts handed over.
fn run(code: &Arc<Code>, config: Config) -> (Term, Outcome, u64) {
    let machine = Machine::start(code.clone(), config);
    let mut sent = None;
    loop {
        match machine.next_event(Duration::from_secs(60)).expect("the run ends within a minute") {
            Event::Label(Label::Out(_, v)) => sent = Some(v),
            Event::Halt(outcome) => return (sent.expect("a value on `out`"), outcome, machine.splits()),
            other => panic!("unexpected {other:?}"),
        }
    }
}

/// How many runs of one configuration may pass before one of them hands a part over.
const TRIES: usize = 20;

/// Calls `once` up to `tries` times, until a call returns that a part was handed over, and
/// says whether one did. Whether an idle worker takes a part before the search ends depends
/// on how the system schedules the workers: on a machine with few cores, among the other
/// tests, a search sometimes ends before any worker is free. `once` checks the result of
/// every run.
fn some_run_hands_over(tries: usize, mut once: impl FnMut() -> u64) -> bool {
    (0..tries).any(|_| once() > 0)
}

#[test]
fn a_large_all_gives_the_same_set_with_every_number_of_workers() {
    let code = load(&words(12));
    let (alone, outcome, splits) = run(&code, Config { collect: Some(1), workers: 1, ..Config::traced() });
    assert_eq!((outcome, splits), (Outcome::Completed, 0), "one worker hands nothing over");
    let Term::Set(answers) = &alone else { panic!("not a set: {alone}") };
    assert_eq!(answers.len(), 1 << 12);
    // Turns of one step also with a collection of each part before every step.
    for (workers, quantum) in [(2, 256), (4, 1), (8, 7), (16, 256), (16, 1), (16, 4096)] {
        let collect = Some(usize::from(quantum > 1));
        let handed = some_run_hands_over(TRIES, || {
            let (set, outcome, splits) = run(&code, Config { collect, workers, quantum, ..Config::traced() });
            assert_eq!(
                (set == alone, outcome),
                (true, Outcome::Completed),
                "{workers} workers, quantum {quantum}"
            );
            splits
        });
        assert!(handed, "{workers} workers, quantum {quantum}: no part was handed over in {TRIES} runs");
    }
}

/// Whoever takes a step of a search, it counts (`Config::counters`); and a worker that has
/// searched its part gets another one, again and again, not only once.
#[test]
fn every_step_counts_and_idle_workers_keep_getting_parts() {
    let code = load(&words(14));
    let counted = |workers| {
        let mut machine =
            Machine::start(code.clone(), Config { counters: true, workers, ..Config::default() });
        loop {
            match machine.next_event(Duration::from_secs(60)).expect("the run ends within a minute") {
                Event::Label(_) => {}
                Event::Halt(Outcome::Completed) => break,
                other => panic!("unexpected {other:?}"),
            }
        }
        let steps = machine.counters().expect("the counters were asked for").transitions;
        (steps, machine.splits())
    };
    let (alone, _) = counted(1);
    let again = (0..TRIES).any(|_| {
        let (steps, splits) = counted(4);
        assert!(steps.abs_diff(alone) < alone / 20, "{steps} steps with four workers, {alone} with one");
        splits > 12
    });
    assert!(again, "in no run of {TRIES} did three idle workers get more than twelve parts");
}

#[test]
fn an_infinite_subtree_keeps_the_query_running() {
    // Every answer is found at once, but one subtree is infinite: the reference traversal
    // never ends, so neither may the query, whichever worker searches which part.
    let src = "data nat = z | s(nat)
Ext: out : ch(set(nat))

pred deep : +nat × −nat
deep(n, x) :- x = n . 0
deep(n, x) :- deep(s(n), x) . 0
pred anyn : −nat
anyn(x) :- x = z . 0
anyn(x) :- x = s(z) . 0
anyn(x) :- deep(z, x) . 0
anyn(x) :- x = s(s(z)) . 0

P₀ = (∃r:set(nat)) (∃x:nat) (r = all(x : anyn(x))) . out⟨r⟩ . 0
";
    let code = load(src);
    for workers in [1, 16] {
        let machine = Machine::start(
            code.clone(),
            Config { collect: Some(1), workers, quantum: 64, ..Config::traced() },
        );
        assert_eq!(machine.next_event(Duration::from_millis(400)), None, "{workers} workers");
        assert!(machine.trace().is_empty(), "{workers} workers");
        assert_eq!(machine.splits() > 0, workers > 1, "{workers} workers");
    }
}

#[test]
fn a_stopped_run_takes_every_worker_back_from_the_search() {
    // Both alternatives run for ever without a choice point, so the part that is handed
    // over can never be split again, and nothing waits for its worker: only the stop of
    // the run can end it.
    let src = "data nat = z | s(nat)
Ext: out : ch(set(nat))

pred spin : −nat
spin(x) :- spin(x) . 0
pred two : −nat
two(x) :- spin(x) . 0
two(x) :- spin(x) . 0

P₀ = (∃r:set(nat)) (∃x:nat) (r = all(x : two(x))) . out⟨r⟩ . 0
";
    let code = load(src);
    for workers in [2, 16] {
        let mut machine = Machine::start(
            code.clone(),
            Config { collect: Some(1), workers, quantum: 64, ..Config::traced() },
        );
        // A slow runner may take a while to start the idle worker that asks for a part
        // (CI, Windows, 2026-12-11): wait for the hand-over, then require exactly one.
        let deadline = std::time::Instant::now() + Duration::from_secs(10);
        while machine.splits() == 0 && std::time::Instant::now() < deadline {
            assert_eq!(machine.next_event(Duration::from_millis(50)), None, "{workers} workers");
        }
        assert_eq!(machine.next_event(Duration::from_millis(200)), None, "{workers} workers");
        assert_eq!(machine.splits(), 1, "{workers} workers: one part is handed over");
        let (done, stopped) = std::sync::mpsc::channel();
        std::thread::spawn(move || {
            machine.interrupt();
            let _ = done.send(());
        });
        assert!(
            stopped.recv_timeout(Duration::from_secs(10)).is_ok(),
            "{workers} workers: a worker did not stop"
        );
    }
}

/// Words of `n` letters, as in [`words`], and queries for the first answer over them.
fn first_answers(n: usize, main: &str) -> String {
    let length = (0..n).fold("z".to_string(), |t, _| format!("s({t})"));
    format!(
        "data bit = a | b
data nat = z | s(nat)
Ext: out : ch(list(bit))

pred digit : −bit
digit(x) :- x = a . 0
digit(x) :- x = b . 0
pred word : +nat × −list(bit)
word(n, w) :- n = z . w = nil . 0
word(n, w) :- (∃m:nat) (∃x:bit) (∃v:list(bit)) n = s(m) . digit(x) . word(m, v) . w = cons(x, v) . 0
pred allb : +list(bit)
allb(w) :- w = nil . 0
allb(w) :- (∃v:list(bit)) w = cons(b, v) . allb(v) . 0
pred last : −list(bit)
last(w) :- word({length}, w) . allb(w) . 0
pred never : −list(bit)
never(w) :- word({length}, w) . w = nil . 0
pred pick : −list(bit)
pick(w) :- never(w) . 0
pick(w) :- w = cons(a, nil) . 0
pred firstb : −list(bit)
firstb(w) :- (∃v:list(bit)) word({length}, w) . w = cons(b, v) . 0
pred late : −list(bit)
late(w) :- last(w) . 0
late(w) :- word({length}, w) . 0

P₀ = (∃w:list(bit)) {main}
"
    )
}

#[test]
fn once_and_if_take_the_first_answer_of_the_traversal_with_every_number_of_workers() {
    let queries = [
        // The first leaf: the task's own part answers.
        ("once word", "once word(s(s(s(s(s(s(s(s(s(s(s(s(z)))))))))))), w) . out⟨w⟩ . 0"),
        // The last leaf: every part to its left must be exhausted first.
        ("once last", "once last(w) . out⟨w⟩ . 0"),
        // The left branch fails after the whole tree; the right one answers at once.
        ("once pick", "once pick(w) . out⟨w⟩ . 0"),
        // Answers in many parts, none in the task's own: the leftmost must win.
        ("once firstb", "once firstb(w) . out⟨w⟩ . 0"),
        ("if last", "if last(w) then out⟨w⟩ . 0 else out⟨nil⟩ . 0"),
        // The left branch answers at its last leaf, the right one at its first: the parts
        // split off later lie to the left of those split off earlier, and an answer to the
        // right waits for every part to its left.
        ("once late", "once late(w) . out⟨w⟩ . 0"),
        ("if late", "if late(w) then out⟨w⟩ . 0 else out⟨nil⟩ . 0"),
        // No answer at all: the else branch.
        ("if never", "if never(w) then out⟨w⟩ . 0 else out⟨nil⟩ . 0"),
    ];
    for (what, main) in queries {
        let code = load(&first_answers(12, main));
        let (alone, outcome, splits) =
            run(&code, Config { collect: Some(1), workers: 1, ..Config::traced() });
        assert_eq!((outcome, splits), (Outcome::Completed, 0), "{what}: one worker hands nothing over");
        // The first leaf answers before there is a part to hand over, so one run suffices.
        let tries = if what == "once word" { 1 } else { TRIES };
        for (workers, quantum) in [(2, 256), (4, 1), (8, 7), (16, 256), (16, 1), (16, 4096)] {
            let collect = Some(usize::from(quantum > 1));
            let handed = some_run_hands_over(tries, || {
                let (first, outcome, splits) =
                    run(&code, Config { collect, workers, quantum, ..Config::traced() });
                assert_eq!(
                    (&first, outcome),
                    (&alone, Outcome::Completed),
                    "{what}: {workers} workers, quantum {quantum}"
                );
                splits
            });
            if what != "once word" {
                assert!(
                    handed,
                    "{what}: {workers} workers, quantum {quantum}: no part was handed over in {TRIES} runs"
                );
            }
        }
    }
}

#[test]
fn an_answer_right_of_an_infinite_branch_does_not_decide() {
    // The depth-first traversal never leaves the first branch, so `once` and `if` stay in
    // the query, although a part to its right has an answer at once.
    for main in ["once anyn(x) . out⟨x⟩ . 0", "if anyn(x) then out⟨x⟩ . 0 else out⟨s(z)⟩ . 0"] {
        let src = format!(
            "data nat = z | s(nat)
Ext: out : ch(nat)

pred deep : +nat × −nat
deep(n, x) :- deep(s(n), x) . 0
pred anyn : −nat
anyn(x) :- deep(z, x) . 0
anyn(x) :- x = z . 0

P₀ = (∃x:nat) {main}
"
        );
        let code = load(&src);
        for workers in [1, 16] {
            let machine = Machine::start(
                code.clone(),
                Config { collect: Some(1), workers, quantum: 64, ..Config::traced() },
            );
            assert_eq!(machine.next_event(Duration::from_millis(400)), None, "{main}: {workers} workers");
            assert!(machine.trace().is_empty(), "{main}: {workers} workers");
            assert_eq!(machine.splits() > 0, workers > 1, "{main}: {workers} workers");
        }
    }
}

/// Tasks that never end fill every worker while an `if` is searched in parts. A worker
/// takes a part only when no task waits, so under such load only the task that owns the
/// query moves its parts on, in its own turns. It must run the first part in depth-first
/// order that no worker runs, and not only the part it kept from an earlier turn: that one
/// may be the infinite part to the right, and running it turn after turn would never decide
/// the query, although the part that decides it waits on the list (F2, §5).
///
/// The program makes this happen with three workers. The task `delay` takes one, the owner
/// another, and the idle worker takes a part with the second and the third clause of
/// `target` at the end of the owner's first turn. The first clause fails after some turns
/// (not in the first one, or the owner would go on with the second itself). Then the owner
/// waits, and the part answers it with its oldest untried alternative, the infinite third
/// clause, which the owner keeps. Then `delay` spawns the tasks that spin, and the part
/// with the answer goes back on the list.
#[test]
fn the_part_that_decides_moves_on_while_tasks_fill_every_worker() {
    let main = |delay: usize, spinners: usize| {
        let nat = |k: usize| format!("{}z{}", "s(".repeat(k), ")".repeat(k));
        format!(
            "data bit = a | b
data nat = z | s(nat)
Ext: out : ch(list(bit))

pred digit : −bit
digit(x) :- x = a . 0
digit(x) :- x = b . 0
pred word : +nat × −list(bit)
word(n, w) :- n = z . w = nil . 0
word(n, w) :- (∃m:nat) (∃x:bit) (∃v:list(bit)) n = s(m) . digit(x) . word(m, v) . w = cons(x, v) . 0
pred allb : +list(bit)
allb(w) :- w = nil . 0
allb(w) :- (∃v:list(bit)) w = cons(b, v) . allb(v) . 0
pred forever : +nat × −list(bit)
forever(n, w) :- forever(n, w) . 0
pred target : −list(bit)
target(w) :- word({}, w) . w = nil . 0
target(w) :- word({}, w) . allb(w) . 0
target(w) :- forever(z, w) . 0
pred zero : +nat
zero(n) :- n = z . 0
pred less : +nat × −nat
less(n, m) :- n = s(m) . 0

proc spin : +nat
spin(n) :- spin(n) . 0
proc spinners : +nat
spinners(n) :- if zero(n) then 0 else (∃m:nat) once less(n, m) . spawn spin(z) . spinners(m) . 0
proc delay : +nat
delay(n) :- if zero(n) then spinners({}) . 0 else (∃m:nat) once less(n, m) . delay(m) . 0

P₀ = (∃w:list(bit)) spawn delay({}) . if target(w) then out⟨w⟩ . 0 else out⟨nil⟩ . 0
",
            nat(9),
            nat(LENGTH),
            nat(spinners),
            nat(delay)
        )
    };
    const LENGTH: usize = 14;
    let expected = (0..LENGTH).fold(Term::constant("nil", 0), |t, _| {
        Term::Ctor(
            streamlog_core::Ctor { name: streamlog_core::Symbol::new("cons"), idx: 1 },
            vec![Term::constant("b", 1), t].into(),
        )
    });
    for delay in [400, 1_500, 4_000] {
        for (workers, quantum) in [(3, 1), (3, 16), (3, 64), (3, 256), (4, 16), (8, 64)] {
            let code = load(&main(delay, 2 * workers + 2));
            let mut machine =
                Machine::start(code, Config { collect: Some(1), workers, quantum, ..Config::traced() });
            match machine.next_event(Duration::from_secs(10)) {
                Some(Event::Label(Label::Out(_, v))) => assert_eq!(v, expected),
                other => panic!(
                    "delay {delay}, {workers} workers, quantum {quantum}: the query is not decided ({other:?}, {} parts)",
                    machine.splits()
                ),
            }
            let _ = machine.interrupt();
        }
    }
}

#[test]
fn a_long_search_is_not_made_quadratic_by_handing_parts_over() {
    // One `once` of many steps, with sixteen workers that want work. With the second clause
    // first, every step leaves a choice point, and every one used to be handed over, each
    // hand-over taking time in the number of choice points: minutes for 100,000 steps.
    // With the first clause first, the only choice point is the newest, and its part used
    // to copy the whole store at every pause: time that grew with the square of the length.
    // Parts are now paid for by the steps of the search (`Search::split`).
    for (first, second, n) in [
        ("k > 0 . down(k - 1, a + 1, r)", "k == 0 . r = a", 400_000),
        ("k == 0 . r = a", "k > 0 . down(k - 1, a + 1, r)", 1_600_000),
    ] {
        let code = load(&format!(
            "Ext: out : ch(int)

pred down : +int × +int × −int
down(k, a, r) :- {first} . 0
down(k, a, r) :- {second} . 0

P₀ = (∃r:int) once down({n}, 0, r) . out⟨r⟩ . 0
"
        ));
        let started = std::time::Instant::now();
        let (sent, outcome, _) = run(&code, Config { collect: Some(1), workers: 16, ..Config::traced() });
        assert_eq!((sent.to_string(), outcome), (n.to_string(), Outcome::Completed));
        assert!(started.elapsed() < Duration::from_secs(30), "{n} steps took {:?}", started.elapsed());
    }
}
