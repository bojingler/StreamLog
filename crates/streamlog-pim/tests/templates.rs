//! What the template of `@gpu all` makes of an answer: the sets are those of `all` and `tabled all`, whatever stands in the template, whoever
//! computes the answer, and whatever the program does with the set it got.

use std::sync::Arc;
use std::time::Duration;
use streamlog_core::{Label, Outcome, Program, Term};
use streamlog_delta::{ColumnEngine, Cores, Cpu, Engine, Follow};
use streamlog_pim::{Config, Event, Machine};

fn load(src: &str) -> Program {
    let mut prog = streamlog_syntax::load_kl1(src).unwrap_or_else(|e| panic!("{e:?}\n{src}"));
    streamlog_check::elaborate(&mut prog).unwrap_or_else(|e| panic!("{e:?}\n{src}"));
    prog
}

/// Who computes the answers: the runtime itself, a device for each set anew, or one that follows the sets from the first one on.
#[derive(Clone, Copy, Debug)]
enum By {
    Itself,
    Cpu,
    Cores,
    Following,
}

fn sent(src: &str, by: By) -> Vec<Term> {
    let code = streamlog_pim::load(&load(src)).unwrap_or_else(|e| panic!("{e}"));
    let ext = code.extensions();
    let engine = |follow| {
        let engine = ColumnEngine::new(Cpu, &ext).expect("rows").with_instances(code.instances());
        Arc::new(engine.computing_instances().following(follow))
    };
    let following = engine(Follow::Always);
    let engine: Option<Arc<dyn Engine>> = match by {
        By::Itself => None,
        By::Cpu => Some(engine(Follow::Never)),
        By::Cores => {
            let engine = ColumnEngine::new(Cores::default(), &ext).expect("rows");
            let engine = engine.with_instances(code.instances()).computing_instances();
            Some(Arc::new(engine.following(Follow::Never)))
        }
        By::Following => Some(following.clone()),
    };
    let machine = Machine::start(code, Config { workers: 2, engine, ..Config::default() });
    let mut sent = Vec::new();
    loop {
        match machine.next_event(Duration::from_secs(120)) {
            Some(Event::Label(Label::Out(_, v))) => sent.push(v),
            Some(Event::Label(_)) => {}
            Some(Event::Halt(Outcome::Completed)) => {
                assert_eq!(following.sets_followed() > 0, matches!(by, By::Following));
                return sent;
            }
            other => panic!("{other:?} after {} terms", sent.len()),
        }
    }
}

fn compare(src: &str) -> Vec<Term> {
    let expected = sent(&src.replace("{all}", "tabled all"), By::Itself);
    for by in [By::Cpu, By::Cores, By::Following] {
        assert_eq!(sent(&src.replace("{all}", "@gpu all"), by), expected, "{by:?}");
    }
    expected
}

#[test]
fn a_template_of_any_form_is_put_around_the_rows() {
    // More parts than the direct way takes, and as many again below a constructor.
    let deep = |n: usize| format!("{}one(X){}", "in(".repeat(n), ", b)".repeat(n));
    let templates = [
        "one(X)".to_string(),
        "one(Y)".into(),
        "two(X, Y)".into(),
        "two(Y, X)".into(),
        "two(X, X)".into(),
        "two(c, Y)".into(),
        "in(two(Y, a), X)".into(),
        "in(in(one(Y), X), Y)".into(),
        "one(d)".into(),
        "in(V, X)".into(),
        "V".into(),
        deep(3),
        deep(20),
        deep(200),
    ];
    // Each query, and what stands for a variable that is not in it.
    let queries = [
        ("edge(X, Y)", None),
        ("edge(a, Y)", Some(("X", "a"))),
        ("path(E, X, Y)", None),
        ("path(E, X, c)", Some(("Y", "c"))),
        ("path(E, X, X)", Some(("Y", "X"))),
    ];
    let mut body = String::new();
    for (k, template) in templates.iter().enumerate() {
        for (l, (query, other)) in queries.iter().enumerate() {
            let template = other.map_or(template.clone(), |(v, t)| template.replace(v, t));
            body.push_str(&format!(",\n    S{k}x{l} = {{all}}({template} : {query}), out ! S{k}x{l}"));
        }
    }
    let src = format!(
        ":- data node = a | b | c | d.
:- data shape = one(node) | two(node, node) | in(shape, node).
:- table edge(-node, -node) = {{(d, a), (a, b), (b, c), (a, c), (c, b)}}.
:- pred path(+set(pair(node, node)), -node, -node).
path(E, X, Y) :- member(pair(X, Y), E).
path(E, X, Y) :- member(pair(X, Z), E), path(E, Z, Y).
:- ext out : ch(set(shape)).
main :- E = {{pair(d, a), pair(a, b), pair(b, c), pair(c, b)}}, V = two(d, a){body}.
"
    );
    let sent = compare(&src);
    assert_eq!(sent.len(), queries.len() * templates.len());
    assert!(sent.iter().all(|set| matches!(set, Term::Set(elems) if !elems.is_empty())));
}

/// Some hundred nodes, one link after the other comes or goes, and the program puts elements into the sets that it got and takes others out,
/// before it asks again.
#[test]
fn a_program_may_change_the_answers_it_got() {
    let src = "
:- data report = seen(set(int), set(int), int, int).
:- ext out : ch(report).
:- pred link(+set(pair(int, int)), -int, -int).
link(E, X, Y) :- member(pair(X, Y), E).
link(E, X, Y) :- member(pair(X, Z), E), link(E, Z, Y).
:- pred chain(+int, +set(pair(int, int)), -set(pair(int, int))).
chain(N, A, B) :- N =< 0, B = A.
chain(N, A, B) :- N > 0, set::insert(pair(N - 1, N), A, C), chain(N - 1, C, B).
:- pred change(+int, +set(pair(int, int)), -set(pair(int, int))).
change(R, E, F) :- R mod 3 == 0, set::insert(pair(298 - R, 299 - R), {}, G), set::diff(E, G, F).
change(R, E, F) :- R mod 3 == 1, set::insert(pair(R * 5, 300 + R), E, F).
change(R, E, F) :- R mod 3 == 2, F = E.
:- proc serve(+int, +set(pair(int, int))).
serve(R, E) :-
    if R < 24 then
        A = {all}(Y : link(E, 1, Y)),
        once set::insert(-1 - R, A, A1), once set::diff(A1, {2, 3, 40}, A2),
        B = {all}(Y : link(E, 1, Y)), C = {all}(X : link(E, X, 290)),
        once set::union(B, C, D), once set::card(D, N), once set::card(A2, M),
        out ! seen(B, C, N, M),
        once change(R, E, F), serve(R + 1, F)
    else true.
main :- once chain(300, {}, E), serve(0, E).
";
    assert_eq!(compare(src).len(), 24);
}
