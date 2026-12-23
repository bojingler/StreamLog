//! The account of a schedule (`streamlog ref explore`): what the tasks of a deadlock did to one
//! another, and who waits for what at its end.

use streamlog_core::{Symbol, Term};
use streamlog_gen::{Rng, concurrent_program, concurrent_v013};
use streamlog_psi::account::{numbered, schedule_lines};
use streamlog_psi::{Exploration, Machine, every_run};
use streamlog_syntax::{Syntax, load};

/// The accounts of the deadlocks of a program. None of them is the bare moves.
fn deadlocks(src: &str, syntax: Syntax, inputs: &[(&str, i64)]) -> Vec<Vec<String>> {
    let mut prog = load(src, syntax).unwrap_or_else(|d| panic!("{d:?}\n{src}"));
    streamlog_check::elaborate(&mut prog).unwrap_or_else(|e| panic!("{e:?}\n{src}"));
    let machine = Machine::new(&prog).unwrap();
    let inputs: Vec<(Symbol, Term)> = inputs.iter().map(|(c, n)| (Symbol::from(*c), Term::int(*n))).collect();
    let options = Exploration { max_states: 3_000, validating: false, ..Exploration::default() };
    let runs = every_run(&machine, machine.initial(), &inputs, &options).unwrap();
    runs.deadlocks
        .iter()
        .map(|(_, moves)| {
            let lines = schedule_lines(&machine, moves, false);
            assert_ne!(lines, numbered(moves), "not told:\n{src}");
            assert_eq!(schedule_lines(&machine, moves, true), numbered(moves));
            lines
        })
        .collect()
}

/// Two tasks wait for one message, and an input is taken on the way.
#[test]
fn a_deadlock_is_told_by_what_the_tasks_did() {
    let src = "
:- ext in : ch(int), out : ch(int).
:- proc take(+ch(int)).
take(C) :- C ? X, out ! X.
main :- new C : ch(int, 1), spawn take(C), in ? N, C ! N, C ? _.
";
    let told = deadlocks(src, Syntax::Kl1, &[("in", 7)]);
    let taken = told.iter().find(|lines| lines.iter().any(|l| l.contains("shows out!7"))).unwrap();
    assert_eq!(
        taken[..],
        [
            "main (task 0) starts take (task 0.s0)",
            "main (task 0) takes the input in?7",
            "main (task 0) sends 7 on C@0#2",
            "take (task 0.s0) receives 7 from C@0#2",
            "take (task 0.s0) shows out!7",
            "take (task 0.s0) ends",
            "deadlock: 1 task remains, and none can move",
            "  task 0: waitc(C@0#2) at `C@0#2(_4) . 0`",
            "    the mailbox of `C@0#2` holds 0 of 1 messages",
        ]
    );
}

/// Every deadlock of random programs can be told, with groups, ends of channels and
/// capabilities in messages.
#[test]
fn the_deadlocks_of_random_programs_can_be_told() {
    let mut told = 0;
    for seed in 0..400 {
        let mut rng = Rng::new(seed);
        let src = if seed % 2 == 0 { concurrent_program(&mut rng, 6) } else { concurrent_v013(&mut rng, 6) };
        for lines in deadlocks(&src, Syntax::Formal, &[]) {
            assert!(lines.iter().any(|l| l.starts_with("deadlock: ")), "{lines:#?}\n{src}");
            told += 1;
        }
    }
    assert!(told > 20, "only {told} deadlocks");
}
