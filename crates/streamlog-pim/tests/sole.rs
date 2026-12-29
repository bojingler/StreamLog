//! A set that nobody reads any more is made into the next one (`sole`, `Store::unread`): nobody may see it. Programs that
//! change sets and read some of the old ones later, in every way in which one value can have two names, send
//! what the reference machine sends, which copies every set.
//!
//! The number of programs is `STREAMLOG_PROPERTY_RUNS` (default 400), from the seed
//! `STREAMLOG_PROPERTY_FIRST` (default 0) on.

use std::fmt::Write;
use std::time::Duration;
use streamlog_check::elaborate;
use streamlog_core::{Label, Outcome, Program};
use streamlog_gen::Rng;
use streamlog_pim::ops::Op;
use streamlog_pim::{Config, Event, Machine};
use streamlog_psi::{End, Machine as Psi, Schedule, Silent, run};
use streamlog_syntax::load_kl1;

fn load(src: &str) -> Result<Program, String> {
    let mut prog = load_kl1(src).map_err(|ds| format!("{ds:?}"))?;
    elaborate(&mut prog).map_err(|es| es.iter().map(ToString::to_string).collect::<Vec<_>>().join("; "))?;
    Ok(prog)
}

/// What the program sends, and how it ends.
type Trace = (Vec<Label>, Outcome);

fn on_pim(prog: &Program, config: Config) -> Trace {
    let code = streamlog_pim::load(prog).unwrap_or_else(|e| panic!("{e}"));
    let machine = Machine::start(code, config);
    let mut trace = Vec::new();
    loop {
        match machine.next_event(Duration::from_secs(60)) {
            Some(Event::Label(l)) => trace.push(l),
            Some(Event::Halt(outcome)) => return (trace, outcome),
            other => panic!("{other:?} after {trace:?}"),
        }
    }
}

fn on_psi(prog: &Program) -> Trace {
    let machine = Psi::new(prog).unwrap_or_else(|e| panic!("{e}"));
    let mut state = machine.initial();
    let end = run(&machine, &mut state, &Schedule::RoundRobin, &mut Silent, 10_000_000, &mut |_, _| Ok(()));
    let (labels, end) = end.unwrap_or_else(|e| panic!("{e}"));
    let End::Halted(outcome) = end else { panic!("{end:?}") };
    (labels.into_iter().filter(|l| matches!(l, Label::Out(..) | Label::Err(_))).collect(), outcome)
}

/// Without workers that share a search, with some, and with a collection before every step.
fn configs() -> [Config; 3] {
    let config = |workers, quantum, collect| Config { workers, quantum, collect, ..Config::default() };
    [config(1, 1000, Some(1 << 16)), config(4, 7, Some(1 << 16)), config(1, 5, Some(0))]
}

fn agree(src: &str) -> Trace {
    let prog = load(src).unwrap_or_else(|e| panic!("{e}\n{src}"));
    let expected = on_psi(&prog);
    for config in configs() {
        let shown = format!("{} workers, quantum {}", config.workers, config.quantum);
        assert_eq!(on_pim(&prog, config), expected, "{shown}\n{src}");
    }
    expected
}

/// How many arguments of built-ins of the pure clauses, and of the queries of processes, are marked as read for the last time.
fn marked(src: &str) -> (usize, usize) {
    let code = streamlog_pim::load(&load(src).unwrap_or_else(|e| panic!("{e}\n{src}"))).unwrap();
    let count = |op: &Op| if let Op::Change(_, _, _, spent) = op { spent.count_ones() as usize } else { 0 };
    let all: usize = code.ops.iter().map(count).sum();
    let asked = code.goals.iter().map(|goal| count(&code.ops[goal.at as usize])).sum();
    (all - asked, asked)
}

const HEAD: &str = "\
:- data node = node(set(node), int).
:- ext out : ch(set(int)).
:- ext pairs : ch(set(pair(set(int), set(int)))).
:- ext nodes : ch(set(node)).
:- ext num : ch(int).
:- ext every : ch(set(set(int))).
";

/// The numbers from 1 to 200: a set that is large enough for a task to look who names it, and to find out before it has taken
/// as many steps as a copy is worth. With 20 numbers it gave up almost always, and none of these programs would have shown
/// a task that takes what is read again.
fn many() -> String {
    let numbers: Vec<String> = (1..=200).map(|n: i32| n.to_string()).collect();
    format!("{{{}}}", numbers.join(", "))
}

/// Each way to have a second name for a set, or to come back to one.
#[test]
fn a_set_that_is_read_again_stays_what_it_was() {
    let pure = [
        // Read after the change, in the clause and by the caller.
        "p(A, B) :- set::insert(0, A, A1), set::insert(-1, A1, A2), set::insert(-2, A1, A3), set::union(A2, A3, B).",
        "p(A, B) :- set::insert(0, A, A1), q(A1, A2), set::diff(A2, A1, B).\n:- pred q(+set(int), -set(int)).\nq(A, B) :- set::insert(-7, A, B).",
        // Two parameters, one value.
        "p(A, B) :- set::insert(0, A, A1), q(A1, A1, B).\n:- pred q(+set(int), +set(int), -set(int)).\nq(A, B, C) :- set::insert(-7, A, D), set::diff(D, B, C).",
        // What the first call must not take, the predicates that it calls must not take either.
        "p(A, B) :- set::insert(0, A, A1), q(A1, D), set::diff(D, A1, B).\n:- pred q(+set(int), -set(int)).\nq(A, B) :- r(A, B).\n:- pred r(+set(int), -set(int)).\nr(A, B) :- s(A, B).\n:- pred s(+set(int), -set(int)).\ns(A, B) :- set::insert(-7, A, B).",
        // Another variable, and a term that names it.
        "p(A, B) :- set::insert(0, A, A1), C = A1, set::insert(-1, A1, D), set::diff(D, C, B).",
        "p(A, B) :- set::insert(0, A, A1), P = pair(A1, 1), set::insert(-1, A1, D), P = pair(C, _), set::diff(D, C, B).",
        "p(A, B) :- set::insert(0, A, A1), P = pair(A1, 1), q(P, D), q(P, E), set::diff(D, E, B).\n:- pred q(+pair(set(int), int), -set(int)).\nq(pair(A, N), B) :- set::insert(0 - N, A, B).",
        // A result that another argument is, too.
        "p(A, B) :- set::insert(0, A, A1), q(A1, C, D), set::insert(-3, C, E), set::diff(E, D, B).\n:- pred q(+set(int), -set(int), -set(int)).\nq(A, B, C) :- set::insert(-1, A, B), C = B.",
        "p(A, B) :- set::insert(0, A, A1), q(A1, C, D), set::insert(-3, C, E), set::diff(E, D, B).\n:- pred q(+set(int), -set(int), -set(int)).\nq(A, B, B) :- set::insert(-1, A, B).",
        // Backtracking: to an element, to the next clause, to a part of the clause itself, and out of what is not or is counted.
        "p(A, B) :- set::insert(0, A, A1), member(X, {-1, -2, -3}), set::insert(X, A1, B).",
        "p(A, B) :- set::insert(0, A, A1), q(A1, B).\n:- pred q(+set(int), -set(int)).\nq(A, B) :- set::insert(-1, A, B).\nq(A, B) :- set::insert(-2, A, B).\nq(A, B) :- set::diff(A, {1, 2}, B).",
        "p(A, B) :- q(A, 3, C), set::insert(-9, C, B).\n:- pred q(+set(int), +int, -set(int)).\nq(A, N, B) :- N =< 0, B = A.\nq(A, N, B) :- N > 0, set::insert(0 - N, A, C), q(C, N - 1, B).\nq(A, N, B) :- N > 0, set::insert(0 - 10 * N, A, C), q(C, N - 1, B).",
        "p(A, B) :- set::insert(0, A, A1), not q(A1), set::insert(-2, A1, B).\n:- pred q(+set(int)).\nq(A) :- set::insert(-1, A, B), set::card(B, 5).",
        "p(A, B) :- set::insert(0, A, A1), N = count{X | q(A1, X)}, set::insert(0 - N, A1, B).\n:- pred q(+set(int), -int).\nq(A, X) :- member(Y, {-1, -2}), set::insert(Y, A, B), member(X, B).",
    ];
    for (i, clauses) in pure.iter().enumerate() {
        let src = format!(
            "{HEAD}:- pred p(+set(int), -set(int)).\n{clauses}\nmain :- S = {}, A = all(B : p(S, B)),\n    \
             every ! A, if member(B, A) then out ! B, once p(S, C), out ! C, out ! S else num ! 0.\n",
            many()
        );
        let (trace, outcome) = agree(&src);
        assert_eq!((trace.len(), outcome), (4, Outcome::Completed), "case {i}\n{src}");
    }
    let tasks = [
        // Read by the same procedure, by its caller, in a term, by another task, and in a message.
        "once set::insert(0, S, A), once set::insert(-1, A, B), once set::insert(-2, A, C), out ! B, out ! C",
        "once set::insert(0, S, A), q(A, B), out ! A, out ! B",
        "once set::insert(0, S, A), P = pair(A, 1), once set::insert(-1, A, B), once P = pair(C, _), out ! B, out ! C",
        "once set::insert(0, S, A), P = pair(A, 1), once set::insert(-1, A, B), P = pair(C, _), out ! C, out ! B",
        "once set::insert(0, S, A), B = A, once set::insert(-1, A, C), out ! B, out ! C",
        "once set::insert(0, S, A), new K : ch(set(int), 1), K ! A, once set::insert(-1, A, B), K ? C, out ! B, out ! C",
        "once set::insert(0, S, A), B = A, once set::union(A, B, C), once set::diff(C, {1}, D), out ! D, once set::card(C, N), num ! N",
        "once set::insert(0, S, A), B = A, once set::union(A, B, C), out ! C",
        "once set::insert(0, S, A), once set::diff(A, A, C), out ! C",
        "once set::insert(node({}, 1), {}, E), grown(200, E, F), once set::insert(node(F, 0), F, G), nodes ! G",
        "once set::insert(0, S, A), if set::insert(0, A, A) then out ! A else num ! 1",
        "once set::insert(0, S, A), if set::insert(-1, A, S) then num ! 1 else out ! A, out ! S",
        "once set::insert(0, S, A), once set::insert(-1, A, B), out ! B, once set::insert(-2, B, S), out ! A",
    ];
    for (i, body) in tasks.iter().enumerate() {
        let src = format!(
            "{HEAD}:- proc q(+set(int), -set(int)).\nq(A, B) :- once set::insert(-5, A, C), once set::insert(-6, C, B).\n\
             :- proc grown(+int, +set(node), -set(node)).\ngrown(N, A, B) :- if N > 0 then once set::insert(node({{}}, N), A, C), \
             grown(N - 1, C, B) else B = A.\n\
             :- proc start(+set(int)).\nstart(S) :- {body}.\nmain :- S = {}, start(S).\n",
            many()
        );
        let (trace, _) = agree(&src);
        assert!(!trace.is_empty(), "case {i}\n{src}");
    }
}

/// What the marks are for: a set that a recursion builds, and one that a service changes in every round.
#[test]
fn sets_that_are_built_are_marked() {
    let clauses = |body: &str| format!("{HEAD}{body}\nmain :- once p(3, {{}}, S), out ! S.\n");
    let first = ":- pred p(+int, +set(int), -set(int)).\n";
    for (body, wanted) in [
        ("p(N, A, B) :- N =< 0, B = A.\np(N, A, B) :- N > 0, set::insert(N, A, C), p(N - 1, C, B).", 1),
        // The results of calls, one after the other and from the inside out.
        (
            "p(N, A, B) :- N =< 0, B = A.\np(N, A, B) :- N > 0, p(N - 1, A, C), set::insert(N, C, D), set::diff(D, {1}, B).",
            2,
        ),
        // The second argument of `diff` is read only; both of `union` are taken.
        (
            "p(N, A, B) :- set::insert(N, A, C), set::insert(1, {}, D), set::union(C, D, E), set::insert(2, {}, F), set::diff(E, F, B).",
            4,
        ),
        // `C` is read twice, `A` and `D` once.
        ("p(N, A, B) :- set::insert(N, A, C), set::insert(1, C, D), set::union(C, D, B).", 2),
    ] {
        assert_eq!(marked(&clauses(&format!("{first}{body}"))).0, wanted, "{body}");
    }
    let to_set = ":- include(listkit).\n:- ext out : ch(set(int)).\nmain :- once listkit::to_set([1, 2], S), out ! S.\n";
    assert_eq!(marked(to_set), (1, 0));
    let service = format!(
        "{HEAD}:- proc serve(+int, +set(int)).\nserve(R, E) :- if R > 0 then once set::insert(R, E, F), serve(R - 1, F) else out ! E.\n\
         main :- serve(30, {{}}).\n"
    );
    assert_eq!(marked(&service), (0, 1));
    agree(&service);
}

/// The variables of a body that hold sets, and what is written of it so far.
struct Body<'r> {
    rng: &'r mut Rng,
    sets: Vec<String>,
    /// Terms `pair(A, B)` of two sets.
    pairs: Vec<String>,
    goals: Vec<String>,
    fresh: usize,
}

impl Body<'_> {
    fn new_var(&mut self) -> String {
        self.fresh += 1;
        format!("V{}", self.fresh)
    }

    /// A set, mostly one of the last: so many are read for the last time.
    fn set(&mut self) -> String {
        let n = self.sets.len();
        let back = if self.rng.chance(3, 4) { self.rng.below(n.min(2)) } else { self.rng.below(n) };
        self.sets[n - 1 - back].clone()
    }

    /// One goal more. `once`: what stands before a query. `preds`: how many predicates there are to call, with this number.
    fn step(&mut self, once: &str, preds: usize, rounds: Option<&str>) {
        let pure = once.is_empty();
        let v = self.new_var();
        match self.rng.below(if pure { 14 } else { 11 }) {
            0..=3 => {
                let (x, a) = (self.rng.below(40) as i64 - 10, self.set());
                self.goals.push(format!("{once}set::insert({x}, {a}, {v})"));
                self.sets.push(v);
            }
            4 => {
                let (a, b) = (self.set(), self.set());
                self.goals.push(format!("{once}set::union({a}, {b}, {v})"));
                self.sets.push(v);
            }
            5 => {
                let (x, a) = (self.rng.below(12), self.set());
                self.goals.push(format!("{once}set::diff({a}, {{{x}, {}}}, {v})", x + 1));
                self.sets.push(v);
            }
            6 => {
                let a = self.set();
                self.goals.push(format!("{v} = {a}"));
                self.sets.push(v);
            }
            7 => {
                let (a, b) = (self.set(), self.set());
                self.goals.push(format!("{v} = pair({a}, {b})"));
                self.pairs.push(v);
            }
            8 if !self.pairs.is_empty() => {
                let p = self.rng.pick(&self.pairs).clone();
                let w = self.new_var();
                self.goals.push(format!("{p} = pair({v}, {w})"));
                self.sets.extend([v, w]);
            }
            9 | 10 => {
                if let (Some(rounds), true) = (rounds, preds > 0) {
                    let (p, a, b, w) = (self.rng.below(preds), self.set(), self.set(), self.new_var());
                    self.goals.push(format!("{once}p{p}({rounds}, {a}, {b}, {v}, {w})"));
                    self.sets.extend([v, w]);
                }
            }
            11 => {
                let a = self.set();
                self.goals.push(format!("member({v}, {{-3, 21}})"));
                let w = self.new_var();
                self.goals.push(format!("set::insert({v}, {a}, {w})"));
                self.sets.push(w);
            }
            12 => {
                let (a, w) = (self.set(), self.new_var());
                self.goals.push(format!("{v} = count{{X | grows({a}, X)}}, set::insert({v}, {a}, {w})"));
                self.sets.push(w);
            }
            13 => {
                let a = self.set();
                self.goals.push(format!("not few({a})"));
            }
            _ => {}
        }
    }
}

fn program(rng: &mut Rng) -> String {
    let preds = 1 + rng.below(3);
    let mut src = format!(
        "{HEAD}:- pred few(+set(int)).\nfew(A) :- set::insert(-20, A, B), set::card(B, N), N < 5.\n\
         :- pred grows(+set(int), -int).\ngrows(A, X) :- member(Y, {{-1, 2}}), set::insert(Y, A, B), set::max(B, X).\n"
    );
    for p in 0..preds {
        let _ = writeln!(src, ":- pred p{p}(+int, +set(int), +set(int), -set(int), -set(int)).");
        for clause in 0..2 + rng.below(2) {
            let mut body = Body {
                rng,
                sets: vec!["A".into(), "B".into()],
                pairs: Vec::new(),
                goals: vec![if clause == 0 { "N =< 0".into() } else { "N > 0".into() }],
                fresh: 0,
            };
            for _ in 0..2 + body.rng.below(5) {
                body.step("", preds, (clause > 0).then_some("N - 1"));
            }
            for result in ["C", "D"] {
                let a = body.set();
                body.goals.push(match body.rng.below(4) {
                    0 => format!("set::insert({}, {a}, {result})", body.rng.below(30)),
                    1 => format!("set::diff({a}, {{3, 4}}, {result})"),
                    _ => format!("{result} = {a}"),
                });
                // It may be read before the end of the body.
                if body.rng.chance(1, 3) {
                    body.sets.push(result.into());
                }
            }
            let _ = writeln!(src, "p{p}(N, A, B, C, D) :- {}.", body.goals.join(", "));
        }
    }
    let _ = writeln!(src, ":- proc serve(+int, +set(int), +set(int)).");
    let mut body =
        Body { rng, sets: vec!["A".into(), "B".into()], pairs: Vec::new(), goals: Vec::new(), fresh: 0 };
    for _ in 0..3 + body.rng.below(6) {
        body.step("once ", preds, Some("1"));
        if body.rng.chance(1, 4) {
            let a = body.set();
            body.goals.push(format!("out ! {a}"));
        }
    }
    let (a, b) = (body.set(), body.set());
    if body.rng.chance(1, 2) {
        body.goals.push(format!("Q = all(pair(X, Y) : p0(1, {a}, {b}, X, Y)), pairs ! Q"));
    }
    let _ = writeln!(
        src,
        "serve(N, A, B) :- if N > 0 then {}, serve(N - 1, {a}, {b}) else out ! A, out ! B.",
        body.goals.join(", ")
    );
    let _ = writeln!(src, "main :- S = {}, serve(2, S, {{5, 21}}).", many());
    src
}

#[test]
fn programs_that_change_sets_agree() {
    let knob = |name: &str| std::env::var(name).ok().and_then(|s| s.parse::<u64>().ok());
    let (runs, first) =
        (knob("STREAMLOG_PROPERTY_RUNS").unwrap_or(400), knob("STREAMLOG_PROPERTY_FIRST").unwrap_or(0));
    let (mut in_clauses, mut in_tasks, mut sent) = (0, 0, 0);
    for seed in first..first + runs {
        let src = program(&mut Rng::new(seed));
        let (pure, asked) = marked(&src);
        (in_clauses, in_tasks) = (in_clauses + pure, in_tasks + asked);
        let (trace, outcome) = agree(&src);
        assert_eq!(outcome, Outcome::Completed, "seed {seed}\n{src}");
        sent += trace.len();
    }
    if runs >= 100 {
        let least = runs as usize / 4;
        assert!(in_clauses > least && in_tasks > least && sent > least, "{in_clauses} {in_tasks} {sent}");
    }
}
