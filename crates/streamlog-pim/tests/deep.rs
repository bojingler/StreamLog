//! Terms deeper than a thread's stack, and programs as deep as the parsers allow.
//!
//! A term built at run time is as deep as memory allows: nothing that walks one recurses
//! (`streamlog_core::Term`, `streamlog_pim::store`, term typing in `streamlog_check`). A
//! program is bounded instead: the parsers refuse one that nests more than `MAX_NESTING`
//! levels, and the passes over a program run on a stack that holds that many
//! (`streamlog_core::deep`). Before that, every test here overflowed a stack and aborted.

use std::sync::Arc;
use std::time::Duration;
use streamlog_check::elaborate;
use streamlog_core::{Ctor, Label, Outcome, Program, Style, Symbol, Term, program_to_string};
use streamlog_pim::code::Code;
use streamlog_pim::{Config, Event, Machine};
use streamlog_psi::{
    End, Environment, Fired, MAX_TASK_NESTING, Machine as Psi, Schedule, Silent, State, run, validate,
};
use streamlog_syntax::{MAX_NESTING, load_formal, load_kl1, program_to_kl1};

const BITS: &str = "data bit = a | b\n";

/// `cons(a, cons(a, … nil))` with `n` elements, the last one `last`.
fn list(n: usize, last: &str) -> Term {
    let cons = Ctor { name: Symbol::new("cons"), idx: 1 };
    let mut t = Term::constant("nil", 0);
    for i in 0..n {
        let bit = if i == 0 { last } else { "a" };
        t = Term::Ctor(cons.clone(), vec![Term::constant(bit, if bit == "a" { 0 } else { 1 }), t].into());
    }
    t
}

/// The number of elements of a list, counted without recursion.
fn length(mut t: &Term) -> usize {
    let mut n = 0;
    while let Term::Ctor(_, args) = t {
        if args.len() != 2 {
            break;
        }
        n += 1;
        t = &args[1];
    }
    n
}

fn load(src: &str) -> (Program, Arc<Code>) {
    let mut prog = load_formal(src).unwrap_or_else(|ds| panic!("{ds:?}"));
    elaborate(&mut prog).unwrap_or_else(|es| panic!("{es:?}"));
    let code = streamlog_pim::load(&prog).unwrap_or_else(|e| panic!("{e}"));
    (prog, code)
}

/// Runs to completion, answering each quiescent state with the next input on `inp`, and
/// returns what was sent.
fn run_pim(code: &Arc<Code>, workers: usize, inputs: Vec<Term>) -> Vec<Term> {
    let machine = Machine::start(code.clone(), Config { collect: Some(1), workers, ..Config::default() });
    let mut inputs = inputs.into_iter();
    let mut sent = Vec::new();
    loop {
        match machine.next_event(Duration::from_secs(120)) {
            Some(Event::Label(Label::Out(_, v))) => sent.push(v),
            Some(Event::Label(other)) => panic!("unexpected label {other}"),
            Some(Event::Quiescent) => {
                let v = inputs.next().expect("the run waits for more inputs than the test has");
                machine.offer(&Symbol::new("inp"), &v).unwrap_or_else(|e| panic!("{e}"));
            }
            Some(Event::Halt(outcome)) => {
                assert_eq!(outcome, Outcome::Completed);
                return sent;
            }
            Some(Event::Stopped(why)) => panic!("stopped: {why:?}"),
            Some(Event::Paused) => panic!("a run without a budget paused"),
            None => panic!("no event within two minutes"),
        }
    }
}

/// `big(r)` doubles a list of one element twenty times: a list of 2²⁰ elements, built
/// in the store one cell at a time, with the occurs check and the marks of ground terms on
/// every binding.
#[test]
fn a_list_of_a_million_elements_is_built_sent_and_printed() {
    let doublings = 20;
    let exists: String = (1..doublings).map(|i| format!("(∃x{i}:list(bit)) ")).collect();
    let mut chain = vec!["dbl(cons(a, nil), x1)".to_string()];
    chain.extend((1..doublings - 1).map(|i| format!("dbl(x{i}, x{})", i + 1)));
    chain.push(format!("dbl(x{}, r)", doublings - 1));
    let src = format!(
        "{BITS}Ext: out : ch(list(bit))
pred dbl : +list(bit) × −list(bit)
dbl(x, y) :- x = nil . y = nil . 0
dbl(x, y) :- (∃d:bit) (∃t:list(bit)) (∃u:list(bit)) x = cons(d, t) . dbl(t, u) . y = cons(d, cons(d, u)) . 0
pred big : −list(bit)
big(r) :- {exists}{} . 0
P₀ = (∃r:list(bit)) if big(r) then out⟨r⟩ . 0 else out⟨nil⟩ . 0
",
        chain.join(" . ")
    );
    let (_, code) = load(&src);
    for workers in [1, 4] {
        let sent = run_pim(&code, workers, Vec::new());
        assert_eq!(sent.len(), 1);
        let n = 1 << doublings;
        assert_eq!(length(&sent[0]), n, "{workers} workers");
        assert_eq!(sent[0], list(n, "a"));
        // `cons(a,` and `)` for each element, then `nil`.
        assert_eq!(sent[0].to_string().len(), 8 * n + 3);
    }
}

/// A value from the environment is typed, stored and compared with another without
/// recursion, and sent back.
#[test]
fn deep_values_from_the_environment_are_typed_compared_and_echoed() {
    let src = format!(
        "{BITS}Ext: inp : ch(list(bit))
Ext: out : ch(list(bit))
pred same : +list(bit) × +list(bit)
same(x, y) :- x = y . 0
P₀ = inp(x) . inp(y) . if same(x, y) then out⟨x⟩ . 0 else out⟨nil⟩ . 0
"
    );
    let (_, code) = load(&src);
    let n = 1_000_000;
    let sent = run_pim(&code, 2, vec![list(n, "a"), list(n, "a")]);
    assert_eq!(sent.len(), 1);
    assert_eq!(length(&sent[0]), n);
    // They differ only in the innermost element.
    let sent = run_pim(&code, 2, vec![list(n, "a"), list(n, "b")]);
    assert_eq!(sent, vec![Term::constant("nil", 0)]);
}

struct Inputs(Vec<Term>);

impl Environment for Inputs {
    fn input(&mut self, receiving: &[Symbol]) -> Option<(Symbol, Term)> {
        let c = receiving.first()?.clone();
        self.0.pop().map(|v| (c, v))
    }
}

/// The reference machine, with the validator after every transition, receives a deep value
/// and sends it on.
/// Walks a list from the environment, as a predicate and as a procedure.
const WALK: &str = "
    :- data bit = a | b.
    :- ext inp : ch(list(bit)), out : ch(int).
    :- pred length(+list(bit), +int, -int).
    length([], N, N).
    length([_ | T], N, M) :- length(T, N + 1, M).
    :- proc walk(+list(bit), +int).
    walk([], N) :- out ! N.
    walk([_ | T], N) :- walk(T, N + 1).
    main :- inp ? L, once length(L, 0, N), out ! N, walk(L, 0).
";

/// A walk down a list that came as a value (from the environment, a message, a future or a
/// built-in) takes time in its length. Until 0.4.5 each step copied the rest of the list: 5
/// billion elements for this one, minutes instead of a fraction of a second.
#[test]
fn a_walk_down_a_received_list_copies_no_rest_of_it() {
    const N: usize = 100_000;
    let mut prog = load_kl1(WALK).unwrap_or_else(|ds| panic!("{ds:?}"));
    elaborate(&mut prog).unwrap_or_else(|es| panic!("{es:?}"));
    let code = streamlog_pim::load(&prog).unwrap();
    let began = std::time::Instant::now();
    assert_eq!(run_pim(&code, 2, vec![list(N, "b")]), vec![Term::int(N as i64), Term::int(N as i64)]);
    assert!(began.elapsed() < Duration::from_secs(20), "{:?}", began.elapsed());
}

/// `member` looks at the elements of its set where they are. Until 0.4.6 every return to its
/// choice point copied them all: 2.5 billion copies for this set, a minute instead of some
/// hundredths of a second.
#[test]
fn a_search_through_a_large_set_copies_none_of_it() {
    const N: i64 = 50_000;
    let src = format!(
        ":- ext out : ch(int).
:- pred upto(+int, -int).
upto(N, N).
upto(N, M) :- N > 1, upto(N - 1, M).
:- pred odd(+set(int), -int).
odd(S, N) :- member(N, S), N mod 2 = 1.
main :- S = all(N : upto({N}, N)), T = all(N : odd(S, N)), once set::card(T, C), out ! C.
"
    );
    let mut prog = load_kl1(&src).unwrap_or_else(|ds| panic!("{ds:?}"));
    elaborate(&mut prog).unwrap_or_else(|es| panic!("{es:?}"));
    let code = streamlog_pim::load(&prog).unwrap();
    let began = std::time::Instant::now();
    assert_eq!(run_pim(&code, 2, vec![]), vec![Term::int(N / 2)]);
    assert!(began.elapsed() < Duration::from_secs(20), "{:?}", began.elapsed());
}

/// Copies of a term share what is below it, and two terms made apart are equal without sharing.
#[test]
fn copies_share_their_arguments() {
    let (t, other) = (list(1000, "b"), list(1000, "b"));
    let copy = t.clone();
    let (Term::Ctor(_, xs), Term::Ctor(_, ys), Term::Ctor(_, zs)) = (&t, &copy, &other) else { panic!() };
    assert!(xs.same(ys) && !xs.same(zs));
    assert!(t == copy && t == other);
}

/// A task that carries a large value through many steps, in a program whose channels have ends:
/// after each step the runtime looks for names in what the task holds, and passes by a value
/// that has none, a list or a set. Until 0.4.6 it walked through all of it, two billion elements
/// for each of the two here.
#[test]
fn a_large_value_costs_nothing_at_the_steps_that_only_carry_it() {
    let program = |ty: &str, value: &str| {
        format!(
            ":- data bit = a | b.
:- ext inp : ch(list(bit)), out : ch(int).
:- pred upto(+int, -int).
upto(N, N).
upto(N, M) :- N > 1, upto(N - 1, M).
:- proc rounds(+int, +{ty}, +snd(int), +rcv(int)).
rounds(I, V, A, B) :- if I = 0 then out ! 1 else A ! I, B ? _, rounds(I - 1, V, A, B).
main :- inp ? L, {value}, new C : ch(int, 1), rounds(20000, V, C⁺, C⁻).
"
        )
    };
    for (ty, value) in [("list(bit)", "V = L"), ("set(int)", "V = all(M : upto(100000, M))")] {
        let mut prog = load_kl1(&program(ty, value)).unwrap_or_else(|ds| panic!("{ds:?}"));
        elaborate(&mut prog).unwrap_or_else(|es| panic!("{es:?}"));
        let code = streamlog_pim::load(&prog).unwrap();
        let began = std::time::Instant::now();
        assert_eq!(run_pim(&code, 2, vec![list(100_000, "b")]), vec![Term::int(1)]);
        assert!(began.elapsed() < Duration::from_secs(8), "{ty}: {:?}", began.elapsed());
    }
}

#[test]
fn the_reference_machine_validates_a_run_with_a_deep_value() {
    let src = format!(
        "{BITS}Ext: inp : ch(list(bit))
Ext: out : ch(list(bit))
P₀ = inp(x) . out⟨x⟩ . 0
"
    );
    let (prog, _) = load(&src);
    let n = 1_000_000;
    let machine = Psi::new(&prog).unwrap_or_else(|e| panic!("{e}"));
    let mut state = machine.initial();
    let mut env = Inputs(vec![list(n, "b")]);
    let mut observe = |s: &State, _: &Fired| validate(&machine, s);
    let (trace, end) = run(&machine, &mut state, &Schedule::RoundRobin, &mut env, 100, &mut observe)
        .unwrap_or_else(|e| panic!("{e}"));
    assert_eq!(end, End::Halted(Outcome::Completed));
    let sent: Vec<&Term> = trace
        .iter()
        .filter_map(|l| match l {
            Label::Out(c, v) if c.as_str() == "out" => Some(v),
            _ => None,
        })
        .collect();
    assert_eq!(sent.len(), 1);
    assert_eq!(*sent[0], list(n, "b"));
}

/// A program with `P₀ = out⟨s(s(… z))⟩ . 0`, `depth` constructors deep.
fn deep_term_program(depth: usize) -> String {
    format!(
        "data nat = z | s(nat)\nExt: out : ch(nat)\nP₀ = out⟨{}z{}⟩ . 0\n",
        "s(".repeat(depth),
        ")".repeat(depth)
    )
}

/// A program whose initial process sends `z` `n` times in one sequence.
fn long_sequence_program(n: usize) -> String {
    format!("data nat = z | s(nat)\nExt: out : ch(nat)\nP₀ = {}0\n", "out⟨z⟩ . ".repeat(n))
}

/// The largest size near the nesting limit that `program` makes acceptable to the
/// parser; the next size is refused with the diagnostic.
fn largest_accepted(program: fn(usize) -> String) -> usize {
    let top = MAX_NESTING as usize;
    let n = (top - 20..=top).rev().find(|n| load_formal(&program(*n)).is_ok()).expect("none accepted");
    let refused = load_formal(&program(n + 1)).expect_err("one more level is accepted");
    assert!(format!("{refused:?}").contains("nests more than"), "{refused:?}");
    n
}

/// Runs `f` on a thread with Rust's default stack for spawned threads, 2 MiB, which the passes
/// over a deep program would overflow: they run on a stack of their own.
fn on_small_stack(f: impl FnOnce() + Send + 'static) {
    std::thread::Builder::new().stack_size(2 << 20).spawn(f).unwrap().join().unwrap();
}

#[test]
fn a_term_as_deep_as_the_parser_allows_goes_through_every_pass() {
    on_small_stack(|| {
        let n = largest_accepted(deep_term_program);
        let (prog, code) = load(&deep_term_program(n));
        let sent = run_pim(&code, 1, Vec::new());
        assert_eq!(sent.len(), 1);
        // Printing and reading back, in both syntaxes, a little below the limit (the
        // printed program may nest a level or two deeper than the source).
        let (prog_low, _) = load(&deep_term_program(n - 10));
        let formal = program_to_string(&prog_low, Style::Ascii);
        load_formal(&formal).unwrap_or_else(|e| panic!("{e:?}"));
        let kl1 = program_to_kl1(&prog_low).unwrap_or_else(|e| panic!("{e}"));
        load_kl1(&kl1).unwrap_or_else(|e| panic!("{e:?}"));
        drop(prog);
    });
}

#[test]
fn a_sequence_as_long_as_the_parser_allows_goes_through_every_pass() {
    on_small_stack(|| {
        let n = largest_accepted(long_sequence_program);
        let (prog, code) = load(&long_sequence_program(n));
        let sent = run_pim(&code, 1, Vec::new());
        assert_eq!(sent.len(), n);
        // The reference machine recurses over the process of a task, which is as deep as
        // the program here: it runs on a deep stack, as the command line runs it.
        let (trace, end) = streamlog_core::deep(|| {
            let machine = Psi::new(&prog).unwrap_or_else(|e| panic!("{e}"));
            let mut state = machine.initial();
            let mut observe = |s: &State, _: &Fired| validate(&machine, s);
            run(&machine, &mut state, &Schedule::RoundRobin, &mut streamlog_psi::Silent, 2 * n, &mut observe)
                .unwrap_or_else(|e| panic!("{e}"))
        });
        assert_eq!(end, End::Halted(Outcome::Completed));
        assert_eq!(trace.len(), n + 1);
        let (prog_low, _) = load(&long_sequence_program(n - 10));
        load_formal(&program_to_string(&prog_low, Style::Unicode)).unwrap_or_else(|e| panic!("{e:?}"));
        load_kl1(&program_to_kl1(&prog_low).unwrap_or_else(|e| panic!("{e}")))
            .unwrap_or_else(|e| panic!("{e:?}"));
    });
}

#[test]
fn a_deeper_program_is_refused_with_a_diagnostic() {
    on_small_stack(|| {
        for src in [deep_term_program(1_000_000), long_sequence_program(1_000_000)] {
            let refused = load_formal(&src).expect_err("accepted");
            assert!(format!("{refused:?}").contains("nests more than"), "{refused:?}");
        }
        let kl1 = format!(
            ":- data nat = z | s(nat).\n:- ext out : ch(nat).\nmain :- out ! {}z{}.\n",
            "s(".repeat(1_000_000),
            ")".repeat(1_000_000)
        );
        let refused = load_kl1(&kl1).expect_err("accepted");
        assert!(format!("{refused:?}").contains("nests more than"), "{refused:?}");
        let kl1 = format!(
            ":- data nat = z | s(nat).\n:- ext out : ch(nat).\nmain :- {}true.\n",
            "out ! z, ".repeat(1_000_000)
        );
        let refused = load_kl1(&kl1).expect_err("accepted");
        assert!(format!("{refused:?}").contains("nests more than"), "{refused:?}");
    });
}

/// The reference machine recurses over the process of a task and stops a run in which a
/// task nests more than `MAX_TASK_NESTING` levels (`End::Deep`, status 5). The command line
/// runs it on the deep stack: a task a tenth as deep, with the validator after every
/// transition, fits on a tenth of that stack, so the limit fits on the whole of it.
#[test]
fn the_reference_machine_validates_a_task_a_tenth_as_deep_as_it_allows_on_a_tenth_of_the_stack() {
    let src = "Ext: out : ch(int)\nproc down : +int\ndown(n) :- down(n) . out⟨n⟩ . 0\nmain = down(1) . 0\n";
    let steps = MAX_TASK_NESTING / 10;
    let end = std::thread::Builder::new()
        .stack_size(streamlog_core::DEEP_STACK / 10)
        .spawn(move || {
            let mut prog = load_formal(src).unwrap();
            elaborate(&mut prog).unwrap();
            let machine = Psi::new(&prog).unwrap();
            let mut state = machine.initial();
            let mut observe = |s: &State, _: &Fired| validate(&machine, s);
            let (_, end) =
                run(&machine, &mut state, &Schedule::RoundRobin, &mut Silent, steps, &mut observe).unwrap();
            let depth = state.tasks.values().map(|task| task.proc.depth()).max().unwrap_or(0);
            (end, depth)
        })
        .unwrap()
        .join()
        .unwrap();
    assert_eq!(end.0, End::Budget);
    assert!(end.1 >= steps - 10, "the task nests {} levels after {steps} steps", end.1);

    // The same for a goal of a search, which nests with every call that is not the last.
    let src = "data nat = z | s(nat)\nExt: out : ch(nat)\npred deep : +nat × −nat\n\
               deep(n, m) :- (∃k:nat) deep(s(n), k) . m = k . 0\n\
               main = (∃m:nat) once deep(z, m) . out⟨m⟩ . 0\n";
    let end = std::thread::Builder::new()
        .stack_size(streamlog_core::DEEP_STACK / 10)
        .spawn(move || {
            let mut prog = load_formal(src).unwrap();
            elaborate(&mut prog).unwrap();
            let machine = Psi::new(&prog).unwrap();
            let mut state = machine.initial();
            let mut observe = |s: &State, _: &Fired| validate(&machine, s);
            run(&machine, &mut state, &Schedule::RoundRobin, &mut Silent, 2 * steps, &mut observe).unwrap().1
        })
        .unwrap()
        .join()
        .unwrap();
    assert_eq!(end, End::Budget);
}
