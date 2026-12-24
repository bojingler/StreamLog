//! Negated calls and aggregates in the pure engine (specification v0.12, S-NOT and S-AGG,
//! §3.4). The answers are those of the reference traversal, in the same order; the search
//! of a negated call or of an aggregate's atom spans as many turns as it needs and pauses
//! like any search; one that never ends keeps its task searching while the other tasks go
//! on; and or-parallel search hands over only alternatives outside those searches.

use std::sync::Arc;
use std::time::Duration;
use streamlog_check::elaborate;
use streamlog_core::{Action, Label, Outcome, Proc, Program, Supply, Term, Var};
use streamlog_pim::code::Code;
use streamlog_pim::{Answers, Config, Event, Machine, Next};
use streamlog_psi::search::Traversal;
use streamlog_syntax::{Syntax, load_formal, load_query};

const GRAPH: &str = "
data node = ann | bob | cid | dot | eve
table edge : −node × −node rows (ann, bob), (ann, cid), (bob, cid), (cid, dot)
table cost : −node × −int rows (ann, 3), (bob, 1), (cid, 3), (dot, 2), (eve, 2)
pred haso : +node
haso(x) :- (∃y:node) edge(x, y) . 0
pred sink : −node
sink(x) :- (∃y:node) edge(y, x) . ¬haso(x) . 0
pred path : −node × −node
path(x, y) :- edge(x, y) . 0
path(x, y) :- (∃z:node) edge(x, z) . path(z, y) . 0
pred unreached : −node
unreached(x) :- (∃w:int) cost(x, w) . ¬path(ann, x) . 0
pred outdeg : −node × −int
outdeg(x, n) :- (∃w:int) cost(x, w) . (n = count{y:node | edge(x, y)}) . 0
pred succcost : +node × −int
succcost(x, w) :- (∃y:node) edge(x, y) . cost(y, w) . 0
pred cheapest : −node × −int
cheapest(x, m) :- (∃w:int) cost(x, w) . (m = min{k:int | succcost(x, k)}) . 0
pred dearest : −node × −int
dearest(x, m) :- (∃w:int) cost(x, w) . (m = max{k:int | succcost(x, k)}) . 0
pred spend : −int
spend(s) :- (s = sum{w:int, x:node | cost(x, w)}) . 0
pred nsinks : −int
nsinks(n) :- (n = count{x:node | sink(x)}) . 0
pred busy : +node
busy(x) :- (∃n:int) outdeg(x, n) . ord::lt(0, n) . 0
pred lonely : −node
lonely(x) :- (∃w:int) cost(x, w) . ¬busy(x) . 0
pred fresh : +set(node) × −node
fresh(s, x) :- (∃w:int) cost(x, w) . ¬member(x, s) . 0
";

/// The program asked the query, elaborated.
fn asked(src: &str, query: &str) -> Program {
    let (mut prog, _) =
        load_query(src, Syntax::Formal, None, query).unwrap_or_else(|d| panic!("{query}: {d:?}"));
    elaborate(&mut prog).unwrap_or_else(|e| panic!("{query}: {e:?}"));
    prog
}

/// The answers of the pure engine, given at most `steps` steps at a time.
fn engine(prog: &Program, steps: u32) -> Vec<Vec<Term>> {
    let code = streamlog_pim::load(prog).unwrap_or_else(|e| panic!("{e}"));
    let mut answers = Answers::collecting(Arc::clone(&code), Some(0)).unwrap();
    let mut out = Vec::new();
    loop {
        match answers.next(steps) {
            Next::Answer(values) => out.push(values),
            Next::Exhausted => return out,
            Next::Paused => {}
        }
    }
}

/// The answers of the reference traversal of the query that the initial process asks.
fn reference(prog: &Program) -> Vec<Vec<Term>> {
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
    while t.advance(prog).unwrap() {}
    t.yielded
        .iter()
        .map(|eta| {
            vars.iter().map(|x| eta.iter().find(|(y, _)| y == x).expect("a value").1.clone()).collect()
        })
        .collect()
}

#[test]
fn negated_calls_and_aggregates_answer_as_the_reference_traversal_does() {
    for query in [
        "sink(x)",
        "unreached(x)",
        "outdeg(x, n)",
        "cheapest(x, m)",
        "dearest(x, m)",
        "spend(s)",
        "nsinks(n)",
        "lonely(x)",
        "fresh({ann, cid}, x)",
        "sink(x) . outdeg(x, n)",
        "cost(x, n) . nsinks(n)",
    ] {
        let prog = asked(GRAPH, query);
        let theirs = reference(&prog);
        // One step at a time, every search pauses inside the sub-searches too.
        for steps in [1, 3, 1 << 20] {
            assert_eq!(engine(&prog, steps), theirs, "{query}, {steps} steps at a time");
        }
    }
    // A few values, to show that the comparison is not between two empty lists.
    let int = |n: i64| vec![Term::int(n)];
    assert_eq!(engine(&asked(GRAPH, "spend(s)"), 1 << 20), vec![int(11)]);
    assert_eq!(engine(&asked(GRAPH, "nsinks(n)"), 1 << 20), vec![int(1)]);
    assert_eq!(engine(&asked(GRAPH, "lonely(x)"), 1 << 20).len(), 2, "dot and eve move nowhere");
    assert_eq!(engine(&asked(GRAPH, "cheapest(x, m)"), 1 << 20).len(), 3, "min of nothing has no value");
}

fn load(src: &str) -> Arc<Code> {
    let mut prog = load_formal(src).unwrap_or_else(|ds| panic!("{ds:?}"));
    elaborate(&mut prog).unwrap_or_else(|es| panic!("{es:?}"));
    streamlog_pim::load(&prog).unwrap_or_else(|e| panic!("{e}"))
}

/// The values sent on the program's channels, the outcome, and the parts handed over.
fn run(code: &Arc<Code>, config: Config) -> (Vec<Term>, Outcome, u64) {
    let machine = Machine::start(code.clone(), config);
    let mut sent = Vec::new();
    loop {
        match machine.next_event(Duration::from_secs(60)).expect("the run ends within a minute") {
            Event::Label(Label::Out(_, v)) => sent.push(v),
            Event::Halt(outcome) => return (sent, outcome, machine.splits()),
            other => panic!("unexpected {other:?}"),
        }
    }
}

/// Configurations with turns of one step, of a few, and of many. Each search gives back the frames
/// it cannot reach before every step (`collect: Some(0)`).
const CONFIGS: [(usize, u32); 5] = [(1, 1), (1, 4096), (4, 1), (16, 7), (16, 256)];

fn config(workers: usize, quantum: u32) -> Config {
    Config { collect: Some(0), workers, quantum, ..Config::default() }
}

const COUNTDOWN: &str = "Ext: out : ch(int)
pred down : +int
down(n) :- ord::lt(0, n) . (∃m:int) int::sub(n, 1, m) . down(m) . 0
pred nd : +int
nd(n) :- ¬down(n) . 0
pred spin : +int
spin(x) :- spin(x) . 0
pred nspin : +int
nspin(x) :- ¬spin(x) . 0
pred steps : +int × −int
steps(n, k) :- (k = count{i:int | numbers(n, i)}) . 0
pred numbers : +int × −int
numbers(n, i) :- ord::lt(0, n) . i = n . 0
numbers(n, i) :- ord::lt(0, n) . (∃m:int) int::sub(n, 1, m) . numbers(m, i) . 0
";

#[test]
fn a_long_search_of_a_negated_call_or_an_aggregate_spans_many_turns() {
    let main = "main = (if nd(40000) then out⟨1⟩ . 0 else out⟨2⟩ . 0) | (∃k:int) once steps(20000, k) . out⟨k⟩ . 0\n";
    let code = load(&format!("{COUNTDOWN}{main}"));
    for (workers, quantum) in CONFIGS {
        let (mut sent, outcome, _) = run(&code, config(workers, quantum));
        sent.sort_by(streamlog_core::canon_cmp);
        assert_eq!(
            (sent, outcome),
            (vec![Term::int(1), Term::int(20000)], Outcome::Completed),
            "{workers} workers, quantum {quantum}"
        );
    }
}

#[test]
fn a_negated_call_whose_search_never_ends_leaves_its_task_searching() {
    let main = "main = (if nspin(1) then out⟨1⟩ . 0 else out⟨2⟩ . 0) | out⟨3⟩ . 0\n";
    let code = load(&format!("{COUNTDOWN}{main}"));
    for (workers, quantum) in CONFIGS {
        let mut machine = Machine::start(code.clone(), config(workers, quantum));
        match machine.next_event(Duration::from_secs(10)) {
            Some(Event::Label(Label::Out(_, v))) => assert_eq!(v, Term::int(3)),
            other => panic!("{workers} workers, quantum {quantum}: {other:?}"),
        }
        // The search of `spin(1)` goes on: no answer, no outcome, and the run does not end.
        assert_eq!(
            machine.next_event(Duration::from_millis(300)),
            None,
            "{workers} workers, quantum {quantum}"
        );
        let (done, stopped) = std::sync::mpsc::channel();
        std::thread::spawn(move || {
            machine.interrupt();
            let _ = done.send(());
        });
        assert!(
            stopped.recv_timeout(Duration::from_secs(10)).is_ok(),
            "{workers} workers, quantum {quantum}: the run did not stop"
        );
    }
}

/// Words of `n` letters over `{a, b}` (as in `tests/orpar.rs`): those without two `a` in a
/// row, which a negated call selects, each after an aggregate; the search of every word
/// alone, inside a negated call and inside an aggregate; and the first good word.
fn words(n: usize) -> String {
    let length = (0..n).fold("z".to_string(), |t, _| format!("s({t})"));
    format!(
        "data bit = a | b
data nat = z | s(nat)
Ext: out : ch(set(list(bit))), outn : ch(int), outw : ch(list(bit))

pred digit : −bit
digit(x) :- x = a . 0
digit(x) :- x = b . 0
pred word : +nat × −list(bit)
word(n, w) :- n = z . w = nil . 0
word(n, w) :- (∃m:nat) (∃x:bit) (∃v:list(bit)) n = s(m) . digit(x) . word(m, v) . w = cons(x, v) . 0
pred twoa : +list(bit)
twoa(w) :- (∃v:list(bit)) w = cons(a, cons(a, v)) . 0
twoa(w) :- (∃x:bit) (∃v:list(bit)) w = cons(x, v) . twoa(v) . 0
pred two : −int
two(k) :- (k = count{{y:bit | digit(y)}}) . 0
pred good : +nat × −list(bit)
good(n, w) :- word(n, w) . two(2) . ¬twoa(w) . 0
pred nil_word : +nat
nil_word(n) :- word(n, nil) . 0
pred no_nil_word : +nat
no_nil_word(n) :- ¬nil_word(n) . 0
pred nwords : +nat × −int
nwords(n, k) :- (k = count{{w:list(bit) | word(n, w)}}) . 0

main = ((∃r:set(list(bit))) (∃w:list(bit)) (r = all(w : good({length}, w))) . out⟨r⟩ . (∃k:int) once nwords({length}, k) . outn⟨k⟩ . (if no_nil_word({length}) then outn⟨1⟩ . 0 else outn⟨0⟩ . 0)) | ((∃f:list(bit)) once good({length}, f) . outw⟨f⟩ . 0)
"
    )
}

#[test]
fn or_parallel_search_hands_over_only_alternatives_outside_negated_calls_and_aggregates() {
    let code = load(&words(12));
    let (alone, outcome, splits) = run(&code, config(1, 4096));
    assert_eq!((outcome, splits), (Outcome::Completed, 0), "one worker hands nothing over");
    let Some(Term::Set(good)) = alone.iter().find(|v| matches!(v, Term::Set(_))) else {
        panic!("no set in {alone:?}")
    };
    assert_eq!(good.len(), 377, "the words of 12 letters without two `a` in a row: F(14)");
    assert!(alone.contains(&Term::int(4096)) && alone.contains(&Term::int(1)), "{alone:?}");
    let sorted = |mut v: Vec<Term>| {
        v.sort_by(streamlog_core::canon_cmp);
        v
    };
    let alone = sorted(alone);
    // The search of every word inside `¬nil_word` and inside `count` has all its choice
    // points inside the sub-search: no part of it may be handed over. The words of `good`
    // and the first good word, outside, may be. A part handed over from inside a
    // sub-search would end in its `Answered` with no sub-search open, a fault of the run.
    let mut handed = false;
    for _ in 0..20 {
        for (workers, quantum) in [(4, 1), (16, 1), (16, 7)] {
            let (sent, outcome, splits) = run(&code, config(workers, quantum));
            assert_eq!(
                (sorted(sent), outcome),
                (alone.clone(), Outcome::Completed),
                "{workers} workers, quantum {quantum}"
            );
            handed |= splits > 0;
        }
        if handed {
            break;
        }
    }
    assert!(handed, "no part of the words of `good` was handed over in 20 rounds");
}
