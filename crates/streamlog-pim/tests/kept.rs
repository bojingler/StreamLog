//! What a program keeps of the relations that its load computes: those that its bulk queries can read, and no others. (They may
//! be most of the memory: a points-to analysis that is asked for three numbers derives hundreds of millions of rows.)

use std::time::Duration;
use streamlog_core::{Label, Outcome};
use streamlog_pim::{Config, Event, Machine};

const RULES: &str = "
:- ext out : ch(set(int)).
:- table edge(-int, -int) = {(1, 2), (2, 3), (3, 1), (4, 5)}.
:- pred path(-int, -int).
path(X, Y) :- edge(X, Y).
path(X, Z) :- edge(X, Y), path(Y, Z).
:- pred size(-int).
size(N) :- N = count{X, Y | path(X, Y)}.
:- pred beyond(+set(int), -int).
beyond(S, Y) :- member(X, S), path(X, Y).
";

/// The relations that the program keeps, by name, and what it sends first.
fn kept(main: &str) -> (Vec<String>, String) {
    let src = format!("{RULES}{main}\n");
    let mut prog = streamlog_syntax::load_kl1(&src).unwrap_or_else(|e| panic!("{e:?}\n{src}"));
    streamlog_check::elaborate(&mut prog).unwrap_or_else(|e| panic!("{e:?}\n{src}"));
    let code = streamlog_pim::load(&prog).unwrap_or_else(|e| panic!("{e}\n{src}"));
    let kept = code.extensions().keys().map(ToString::to_string).collect();
    let machine = Machine::start(code, Config { workers: 2, ..Config::default() });
    let mut sent = String::new();
    loop {
        match machine.next_event(Duration::from_secs(60)) {
            Some(Event::Label(Label::Out(_, v))) => sent = v.to_string(),
            Some(Event::Label(_)) => {}
            Some(Event::Halt(Outcome::Completed)) => return (kept, sent),
            other => panic!("{other:?}\n{src}"),
        }
    }
}

#[test]
fn only_what_a_bulk_query_can_read_is_kept() {
    for all in ["tabled all", "@gpu all"] {
        // The closure is computed for the number of its rows, and no query reads it.
        let (relations, sent) = kept(&format!("main :- S = {all}(N : size(N)), out ! S."));
        assert_eq!((relations.join(" "), sent.as_str()), ("size".into(), "{10}"), "{all}");
        let (relations, sent) = kept(&format!("main :- S = {all}(Y : path(4, Y)), out ! S."));
        assert_eq!((relations.join(" "), sent.as_str()), ("path".into(), "{5}"), "{all}");
        // An instance is computed during the run, from the relations of the load that it reaches.
        let main = format!(
            "main :- T = tabled all(N : size(N)), S = {all}(Y : beyond({{4, 1}}, Y)), out ! T, out ! S."
        );
        let (relations, sent) = kept(&main);
        assert_eq!((relations.join(" "), sent.as_str()), ("edge path size".into(), "{1,2,3,5}"), "{all}");
        // In a clause of a procedure, after an input, or in one branch only.
        let main = format!(
            ":- proc serve(+int).\nserve(K) :- if path(K, 1) then S = {all}(Y : edge(K, Y)), out ! S else out ! {{}}.\nmain :- serve(3)."
        );
        let (relations, sent) = kept(&main);
        assert_eq!((relations.join(" "), sent.as_str()), ("edge".into(), "{1}"), "{all}");
    }
    // Depth-first search reads the clauses.
    let (relations, sent) = kept("main :- S = all(Y : edge(4, Y)), out ! S.");
    assert_eq!((relations.join(" "), sent.as_str()), (String::new(), "{5}"));
}
