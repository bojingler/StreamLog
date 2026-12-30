//! The clauses as operations (`streamlog_pim::ops`): a variable that occurs for the first time where a term is
//! taken apart takes what stands there without a check, and lives in a register unless something names its cell.
//! So the compiler must know what is a first occurrence, in the order in which the body runs, what outlives a
//! call, and what a term names; and a binding must be undone like any other when the search goes back.

use std::sync::Arc;
use std::time::Duration;
use streamlog_core::Label;
use streamlog_pim::code::{Code, NO_CTOR};
use streamlog_pim::ops::{self, Arg, Dst, NONE, Op, Part};
use streamlog_pim::{Config, Event, Machine};

const TERMS: &str = "
    :- data t = empty | leaf(int) | two(int, int) | node(t, t).
    :- ext out : ch(set(t)).
";

fn load(src: &str) -> Arc<Code> {
    let mut prog = streamlog_syntax::load_kl1(src).unwrap_or_else(|d| panic!("{d:?}"));
    streamlog_check::elaborate(&mut prog).unwrap_or_else(|e| panic!("{e:?}"));
    streamlog_pim::load(&prog).unwrap()
}

/// All answers of `p`, with several workers and collections, and after a term was taken apart in
/// the only clause that fits as well as in one of several.
fn answers(preds: &str, what: &str, expected: &str) {
    let code = load(&format!("{TERMS}{preds}\nmain :- S = all(X : p(X)), out ! S."));
    for (workers, quantum, collect) in [(1, 256, None), (1, 1, Some(0)), (4, 1, None), (4, 1, Some(0))] {
        let machine = Machine::start(code.clone(), Config { collect, workers, quantum, ..Config::default() });
        match machine.next_event(Duration::from_secs(20)) {
            Some(Event::Label(Label::Out(_, v))) => {
                assert_eq!(v.to_string(), expected, "{what}, {workers} workers, collect {collect:?}")
            }
            other => panic!("{what}: {other:?}"),
        }
    }
}

/// An aggregate in a clause whose head has a constant or one variable twice: its tuple has types without being told, in the clause as it is written, too
/// (`plan` and `fmt` read that). Until 1.0.0-beta.15 such a clause was refused.
#[test]
fn a_clause_with_a_pattern_in_its_head_may_have_an_aggregate() {
    let source = |clause: &str, form: &str| {
        format!(
            "{TERMS}
            :- ext sums : ch(set(pair(int, int))).
            :- table e(-int, -int) = {{(1, 2), (1, 3), (2, 5)}}.
            :- pred s(-int, -int).
            {clause}
            main :- S = {form}(pair(X, Y) : s(X, Y)), sums ! S."
        )
    };
    let sent = |src: &str| {
        let machine = Machine::start(load(src), Config::default());
        match machine.next_event(Duration::from_secs(20)) {
            Some(Event::Label(Label::Out(_, v))) => v.to_string(),
            other => panic!("{src}: {other:?}"),
        }
    };
    for (clause, expected) in [
        ("s(7, N) :- N = count{X, Y | e(X, Y)}.", "{pair(7,3)}"),
        ("s(M, 4) :- M = sum{Y, X | e(X, Y)}.", "{pair(10,4)}"),
        ("s(M, M) :- M = max{Y, X | e(X, Y)}.", "{pair(5,5)}"),
        ("s(1, N) :- e(1, _), N = count{Y | e(1, Y)}.", "{pair(1,2)}"),
    ] {
        for form in ["all", "tabled all"] {
            let src = source(clause, form);
            assert_eq!(sent(&src), expected, "{src}");
            let prog = streamlog_syntax::load_kl1(&src).unwrap();
            let printed = streamlog_syntax::program_to_kl1(&prog).expect("it has a text in this syntax");
            assert_eq!(sent(&printed), expected, "{printed}");
        }
    }
}

#[test]
fn a_variable_that_a_call_has_bound_is_compared() {
    answers(
        "
        :- pred q(-int).
        q(1).
        q(2).
        :- pred same(+t, -int).
        same(T, X) :- q(X), T = two(X, _).
        :- pred p(-t).
        p(leaf(X)) :- same(two(2, 7), X).
        ",
        "bound by a call before",
        "{leaf(2)}",
    );
    answers(
        "
        :- pred q(-int).
        q(1).
        q(2).
        :- pred made(+int, +int, -int).
        made(A, B, X) :- q(X), T = two(A, B), T = two(X, Y), Y > X.
        :- pred p(-t).
        p(leaf(X)) :- made(2, 7, X).
        p(leaf(X)) :- made(1, 0, X).
        ",
        "bound by a call before, a term made here",
        "{leaf(2)}",
    );
}

/// The same with variables that occur in the body only, which are the ones the compiler looks at.
#[test]
fn a_local_variable_that_was_read_before_is_compared() {
    answers(
        "
        :- pred q(-int).
        q(1).
        q(2).
        :- pred has(+t, -int).
        has(T, Y) :- q(X), T = two(X, Y).
        :- pred p(-t).
        p(leaf(Y)) :- has(two(2, 7), Y).
        p(leaf(Y)) :- has(two(3, 8), Y).
        ",
        "read by a call before",
        "{leaf(7)}",
    );
    answers(
        "
        :- pred q(-int).
        q(1).
        q(2).
        :- pred counted(+t, -int).
        counted(T, Y) :- N = count{X | q(X)}, T = two(N, Y).
        :- pred p(-t).
        p(leaf(Y)) :- counted(two(2, 7), Y).
        p(leaf(Y)) :- counted(two(3, 8), Y).
        ",
        "the result of an aggregate",
        "{leaf(7)}",
    );
    answers(
        "
        :- pred apart(+t, +t, -int).
        apart(S, T, Y) :- S = two(X, _), T = two(X, Y).
        :- pred p(-t).
        p(leaf(Y)) :- apart(two(2, 7), two(2, 8), Y).
        p(leaf(Y)) :- apart(two(2, 7), two(3, 9), Y).
        ",
        "read by a pattern before",
        "{leaf(8)}",
    );
}

/// A term that was put together by the same clause at an earlier call is not the one of this call.
#[test]
fn the_same_pattern_of_an_earlier_call_is_taken_apart() {
    answers(
        "
        :- pred step(+int, +t, -int).
        step(0, S, X) :- S = two(X, _).
        step(N, S, X) :- N > 0, S = two(K, L), W = two(K, L), step(N - 1, W, X).
        :- pred p(-t).
        p(leaf(X)) :- step(3, two(4, 9), X).
        ",
        "a term handed down",
        "{leaf(4)}",
    );
}

/// In the head the constructor chooses the clauses; further on in the body the pattern has to see that
/// the term has another one with as many arguments.
#[test]
fn another_constructor_does_not_fit() {
    answers(
        "
        :- data side = left(int) | right(int).
        :- pred q(-side).
        q(left(1)).
        q(right(2)).
        q(left(3)).
        :- pred p(-t).
        p(leaf(X)) :- q(S), S = left(X).
        p(two(X, 0)) :- q(S), q(T), S = left(X), T = right(X).
        ",
        "constructors with one argument each",
        "{leaf(1),leaf(3)}",
    );
}

/// A new variable that takes an unbound one is that variable from then on, whichever of the two is
/// the older. Every variable is ground at the end of a body, by equations that would find the
/// difference too, so what shows it is that a search fails before a call that never ends.
#[test]
fn a_new_variable_shares_the_unbound_one_that_it_takes() {
    for (what, first, second, end) in [
        (
            "the new variable is the younger",
            "T = two(A, B), T = two(C, D)",
            "A = 1, B = 2, C = 5",
            "T = two(A, B), T = two(C, D)",
        ),
        (
            "the unbound one is bound through the new one",
            "T = two(A, B), T = two(C, D)",
            "C = 1, D = 2, A = 5",
            "T = two(C, D), T = two(A, B)",
        ),
        (
            "the new variable is the older",
            "U = two(C, D), T = two(A, B), T = U",
            "A = 1, B = 2, C = 5",
            "T = two(A, B), T = U, U = two(C, D)",
        ),
    ] {
        answers(
            &format!(
                "
                :- pred forever(+int, -int).
                forever(N, X) :- forever(N, X).
                :- pred stuck(-int).
                stuck(X) :- {first}, {second}, forever(1, X), {end}.
                :- pred p(-t).
                p(leaf(X)) :- stuck(X).
                p(leaf(1)).
                "
            ),
            what,
            "{leaf(1)}",
        );
    }
}

/// An output pattern is put together, with a check whether the variable occurs in it, and found to
/// be the same term when its equation comes again at the end of the body.
#[test]
fn an_output_pattern_is_put_together() {
    answers(
        "
        :- pred up(+int, -list(int)).
        up(N, [N]) :- N >= 3.
        up(N, [N | T]) :- N < 3, up(N + 1, T).
        :- pred sum(+list(int), -int).
        sum([], 0).
        sum([H | T], X) :- sum(T, S), X = H + S.
        :- pred p(-t).
        p(leaf(S)) :- up(0, L), sum(L, S).
        p(two(H, S)) :- up(1, L), L = [H | T], sum(T, S), L = [H | T].
        ",
        "output patterns",
        "{leaf(6),two(1,5)}",
    );
}

#[test]
fn a_variable_that_occurs_twice_in_a_pattern_is_compared() {
    answers(
        "
        :- pred twice(+t, -int).
        twice(two(X, X), X).
        twice(node(two(X, Y), two(Y, X)), Y).
        :- pred p(-t).
        p(leaf(X)) :- twice(two(3, 3), X).
        p(leaf(X)) :- twice(two(3, 4), X).
        p(leaf(X)) :- A = 5, B = 6, twice(node(two(A, B), two(B, A)), X).
        p(leaf(X)) :- A = 7, B = 8, twice(node(two(A, B), two(A, B)), X).
        ",
        "twice in a pattern",
        "{leaf(3),leaf(6)}",
    );
}

/// The term is a term of the code in the first alternative, and a value of a set in the others:
/// the parts of the first must be unbound again when the others are taken apart.
#[test]
fn what_a_pattern_has_bound_is_undone_with_its_alternative() {
    answers(
        "
        :- pred source(+int, -t).
        source(N, two(N, M)) :- M = N + 1.
        source(_, T) :- member(T, {two(3, 4), two(5, 6), leaf(9)}).
        :- pred sum(+int, -int).
        sum(N, S) :- source(N, T), T = two(A, B), S = A + B.
        :- pred p(-t).
        p(leaf(S)) :- sum(1, S).
        ",
        "undone with the alternative",
        "{leaf(3),leaf(7),leaf(11)}",
    );
}

/// A part that is still unbound: the variable of the pattern and it are one, whichever is older.
#[test]
fn a_part_that_is_unbound_is_shared() {
    answers(
        "
        :- pred late(-int, -int).
        late(X, Y) :- T = node(C, D), T = node(A, B), C = leaf(4), D = leaf(5),
                      T = node(C, D), T = node(A, B), A = leaf(X), B = leaf(Y).
        :- pred p(-t).
        p(two(X, Y)) :- late(X, Y).
        ",
        "unbound parts",
        "{two(4,5)}",
    );
}

/// The operations of the clauses of `pred` in short, with the size of the frame of each. A register is `r`, a slot `s`,
/// a slot that nothing has bound yet `s?`, a term of the code `t`, of ground variables `g`, and a constant `c`.
fn operations(preds: &str, pred: &str) -> Vec<String> {
    let code = load(&format!("{TERMS}{preds}\nmain :- S = all(X : p(X)), out ! S."));
    let ix = code.preds.iter().position(|p| p.name.as_str() == pred).unwrap_or_else(|| panic!("`{pred}`"));
    let arg = |a: &Arg| match a {
        Arg::Reg(r) => format!("r{r}"),
        Arg::Slot(s) => format!("s{s}"),
        Arg::Fresh(s) => format!("s{s}?"),
        Arg::Const(_) => "c".into(),
        Arg::Term(_) => "t".into(),
        Arg::Ground(_) => "g".into(),
    };
    let args = |list: &[Arg]| list.iter().map(arg).collect::<Vec<_>>().join(" ");
    let dst = |d: &Dst| match d {
        Dst::Reg(r) => format!("=r{r}"),
        Dst::Slot(s) => format!("=s{s}"),
        Dst::Nowhere => "=_".into(),
    };
    let parts = |list: &[Part]| {
        let part = |p: &Part| match p {
            Part::First(d) => dst(d),
            Part::Same(a) => arg(a),
        };
        list.iter().map(part).collect::<Vec<_>>().join(" ")
    };
    let mut out = Vec::new();
    for clause in code.lists[code.entries[ix].all as usize..].iter().take_while(|c| **c != NONE) {
        let clause = &code.clauses[*clause as usize];
        let mut text = format!("{}:", clause.slots);
        for op in &code.ops[clause.at as usize..] {
            text += &match op {
                Op::Keep(r, s) => format!(" keep r{r}=s{s}"),
                Op::Move(to, from) => format!(" move {}{}", arg(from), dst(to)),
                Op::Take { from, parts: list, .. } => format!(" take {}({})", arg(from), parts(list)),
                Op::Match { of, parts: list, check, ground, .. } => {
                    let marks = [(*check, "?"), (*ground, "!")]
                        .iter()
                        .filter(|m| m.0)
                        .map(|m| m.1)
                        .collect::<String>();
                    format!(" match{marks} {}({})", arg(of), parts(list))
                }
                Op::Early { of, open, .. } => format!(" early {}({})", arg(of), args(open)),
                Op::Unify(a, b) => format!(" {} is {}", arg(a), arg(b)),
                Op::Compare(op, sides, _) => format!(" {op:?}({})", args(sides)),
                Op::Compute(op, sides, to, _) => format!(" {op:?}({}){}", args(sides), dst(to)),
                Op::Builtin(b, list, to) | Op::Change(b, list, to, _) => {
                    format!(" {}({}){}", b.name, args(list), to.as_ref().map(dst).unwrap_or_default())
                }
                Op::Call(call) => format!(" call({})", args(&call.args)),
                Op::Last(call) => format!(" last({})", args(&call.args)),
                Op::Not(call) => format!(" not({})", args(&call.args)),
                Op::Agg(agg) => format!(" agg {} {:?}({})", arg(&agg.dest), agg.tuple, args(&agg.atom.args)),
                Op::Done => " done".into(),
                Op::Answered => " answered".into(),
            };
            text += ";";
            // After an equation made early comes the last call, and then the other form of the end.
            if ops::ends(op) && !text.ends_with(");") | !text.contains(" early") | text.contains(" call") {
                break;
            }
        }
        out.push(text);
    }
    out
}

/// What a head takes apart goes to registers, and nowhere if nobody reads it.
#[test]
fn the_variables_of_a_head_are_first_occurrences() {
    let found = operations(
        "
        :- pred take(+t, -int).
        take(two(X, Y), Z) :- Z = X + Y.
        take(leaf(X), X).
        take(node(leaf(X), _), X).
        take(empty, 0).
        :- pred p(-t).
        p(leaf(X)) :- take(empty, X).
        ",
        "take",
    );
    assert_eq!(
        found,
        [
            "0: take r0(=r2 =r3); Add(r2 r3)=r4; r1 is r4; done;",
            "0: take r0(=r2); r1 is r2; done;",
            "0: take r0(=r4 =_); take r4(=r2); r1 is r2; done;",
            "0: take r0(); r1 is c; done;",
        ]
    );
}

/// A variable has a slot if a term names it, if a call is to bind it, or if it is read after a call; and an
/// equation that has held is not made again, so the last call of `app` is its last operation.
#[test]
fn a_variable_has_a_slot_only_if_something_names_its_cell() {
    let lists = "
        :- pred app(+list(t), +list(t), -list(t)).
        app([], M, M).
        app([H | T], M, [H | U]) :- app(T, M, U).
        :- pred nrev(+list(t), -list(t)).
        nrev([], []).
        nrev([H | T], R) :- nrev(T, S), app(S, [H], R).
        :- pred few(+list(t), -int).
        few(L, N) :- not nrev(L, []), N = count{X | nrev(L, X)}, N > 1.
        :- pred p(-t).
        p(leaf(N)) :- few([], N).
    ";
    assert_eq!(
        operations(lists, "app"),
        ["0: take r0(); r2 is r1; done;", "2: take r0(=s0 =r0); match r2(s0 =s1); last(r0 r1 s1);"]
    );
    assert_eq!(
        operations(lists, "nrev"),
        ["0: take r0(); match! r1(); done;", "3: keep r1=s0; take r0(=s1 =r0); call(r0 s2?); last(s2 g s0);"]
    );
    // The value of an aggregate is unified with its destination after the search of the atom, and is read again after it.
    assert_eq!(
        operations(lists, "few"),
        ["3: keep r0=s0; keep r1=s1; not(s0 c); agg s1 [2](s0 s2); Lt(c s1); done;"]
    );
}

/// The clauses for a constructor, for one that no guard names, and for an argument that is unbound.
#[test]
fn the_clauses_are_chosen_by_the_constructor() {
    let code = load(&format!(
        "{TERMS}
        :- pred take(+int, +t, -int).
        take(_, leaf(X), X).
        take(N, _, N).
        take(_, two(X, _), X).
        take(_, leaf(X), Y) :- Y = X + 1.
        :- pred p(-t).
        p(leaf(X)) :- take(1, leaf(2), X).
        main :- S = all(X : p(X)), out ! S."
    ));
    let ix = code.preds.iter().position(|p| p.name.as_str() == "take").expect("`take`");
    let entry = code.entries[ix];
    let first = code.lists[entry.all as usize];
    let list = |at: u32| -> Vec<u32> {
        code.lists[at as usize..].iter().take_while(|c| **c != NONE).map(|c| c - first).collect()
    };
    assert_eq!((entry.switch, entry.ctors, entry.more, entry.arity), (1, 3, false, 3));
    let by: Vec<Vec<u32>> = (0..entry.ctors).map(|c| list(code.by[(entry.by + c) as usize])).collect();
    assert_eq!(by, [vec![1], vec![0, 1, 3], vec![1, 2]]);
    assert_eq!((list(entry.rest), list(entry.all)), (vec![1], vec![0, 1, 2, 3]));
    assert!(code.heads.iter().any(|h| h.ctor == NO_CTOR && h.args(&code.parts).is_empty()));
    // Only for the first constructor one clause is alone, the second.
    let alone: Vec<(u32, u32)> =
        entry.alone.iter().filter(|a| a.ctor != ops::NO_ONE).map(|a| (a.ctor, a.at)).collect();
    assert_eq!(alone, [(0, code.clauses[first as usize + 1].at)]);
}
