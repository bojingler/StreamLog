//! Mutation tests of the validator: configuration typing (specification §4.1) must reject
//! states that are not well-typed, including the ones the specification names (§4.1, and
//! the cases R8, R16, R19 and R21 of §4.5). A validator that accepts everything would pass
//! every other test in this crate.

use streamlog_check::check_program;
use streamlog_core::{Action, FutState, Goal, Name, Proc, Program, TaskId, Term, Ty};
use streamlog_psi::search::{Branch, stack_variant};
use streamlog_psi::{Enabled, Machine, State, Status, validate};
use streamlog_syntax::load_formal;

fn load(src: &str) -> Program {
    let prog = load_formal(src).unwrap_or_else(|d| panic!("{d:?}"));
    check_program(&prog).unwrap_or_else(|e| panic!("{e:?}"));
    prog
}

/// Steps the first task that can move, validating every state, until `stop` holds.
fn run_until(machine: &Machine<'_>, state: &mut State, mut stop: impl FnMut(&State) -> bool) {
    for _ in 0..10_000 {
        if stop(state) {
            return;
        }
        let (id, _) = machine
            .enabled_all(state)
            .into_iter()
            .find(|(_, e)| matches!(e, Enabled::Step(_)))
            .expect("a task that can move");
        machine.step(state, &id, None).unwrap();
        validate(machine, state).unwrap();
    }
    panic!("the stop condition was not reached");
}

fn searching(state: &State) -> bool {
    state.tasks.values().any(|t| matches!(t.status, Status::Srch(..)))
}

fn rejected(machine: &Machine<'_>, state: &State, because: &str) {
    match validate(machine, state) {
        Ok(()) => panic!("the validator accepted an ill-typed state (expected: {because})"),
        Err(why) => assert!(why.contains(because), "rejected, but not because of `{because}`: {why}"),
    }
}

#[test]
fn a_stack_entry_that_occurs_in_no_configuration_of_the_traversal() {
    // §4.1: ⟨once one(1) . 0, srch([⟨tup(2), 0⟩], ∅)⟩ is excluded.
    let prog = load("table one : -int rows (1)\nmain = once one(1) . 0");
    let machine = Machine::new(&prog).unwrap();
    let mut state = machine.initial();
    run_until(&machine, &mut state, searching);
    let mut bad = state.clone();
    let task = bad.tasks.values_mut().next().unwrap();
    let Status::Srch(stack, _) = &mut task.status else { panic!() };
    *stack = vec![Branch { r: Term::Tup(vec![Term::Int(2)]), goal: Goal::True }];
    rejected(&machine, &bad, "traversal witness");
}

#[test]
fn an_empty_stack_for_a_search_that_never_exhausts() {
    // §4.1 and R19: ⟨once loop(x) . P, srch([], ∅)⟩ for loop(x) :- loop(x) . 0. The
    // witness has a non-empty stack, so the candidate fails in one comparison; a validator
    // that looked for a justifying prefix would not return.
    let prog = load("pred loop : -int\nloop(x) :- loop(x) . 0\nmain = (exists x:int) once loop(x) . 0");
    let machine = Machine::new(&prog).unwrap();
    let mut state = machine.initial();
    run_until(&machine, &mut state, searching);
    let id = TaskId::root();
    for _ in 0..25 {
        machine.step(&mut state, &id, None).unwrap();
        validate(&machine, &state).unwrap();
    }
    let mut bad = state.clone();
    let Status::Srch(stack, _) = &mut bad.tasks.get_mut(&id).unwrap().status else { panic!() };
    assert!(!stack.is_empty());
    stack.clear();
    rejected(&machine, &bad, "traversal witness");

    // A search status without its witness cannot be validated at all.
    let mut bare = state.clone();
    bare.tasks.get_mut(&id).unwrap().witness = None;
    rejected(&machine, &bare, "without a traversal witness");
}

#[test]
fn r8_the_exhausted_traversal_of_a_one_row_query() {
    let prog = load("table one : -int rows (1)\nmain = (exists x:int) once one(x) . 0");
    let machine = Machine::new(&prog).unwrap();
    let mut state = machine.initial();
    run_until(&machine, &mut state, searching);
    let mut witness = state.tasks[&TaskId::root()].witness.clone().unwrap();
    while witness.advance(&prog).unwrap() {}
    // (I3), exhausted case: the whole tree is visited and Y lists its one success leaf.
    assert!(witness.stack.is_empty());
    assert_eq!(witness.yielded.len(), 1);
}

#[test]
fn r21_a_status_can_agree_with_many_configurations_of_the_traversal() {
    let prog = load(
        "pred p : -int\np(x) :- (x = 1) . 0\np(x) :- p(x) . 0\n\
         main = (exists d:set(int)) (exists x:int) (d = all(x : p(x))) . 0",
    );
    let machine = Machine::new(&prog).unwrap();
    let mut state = machine.initial();
    run_until(&machine, &mut state, searching);
    let task = &state.tasks[&TaskId::root()];
    let Proc::Act(Action::All(_, _, template, _), _) = &task.proc else { panic!() };
    let mut witness = task.witness.clone().unwrap();
    let mut after_yield = Vec::new();
    for _ in 0..60 {
        let before = witness.yielded.len();
        assert!(witness.advance(&prog).unwrap(), "the traversal of p(x) is infinite");
        if witness.yielded.len() > before {
            after_yield.push(witness.clone());
        }
    }
    assert!(after_yield.len() >= 3);
    for pair in after_yield.windows(2) {
        // The same stack labels up to ≐, with one more copy of the answer in Y …
        assert!(stack_variant(&pair[0].stack, &pair[1].stack));
        assert_eq!(pair[1].yielded.len(), pair[0].yielded.len() + 1);
        // … and the same collected set {1}: every one of them justifies srch(Ξ, {1}).
        assert_eq!(pair[0].collected(template), pair[1].collected(template));
    }
    assert_eq!(after_yield[0].collected(template).into_iter().collect::<Vec<_>>(), vec![Term::Int(1)]);
}

const N9: &str = "ext out : ch(int)\nproc fill : prom(int)\nfill(u) :- (u := 7) . 0\n\
                  main = (new phi:int) spawn fill(phi!) . wait phi(r) . out<r> . 0";

fn the_future(state: &State) -> Name {
    state.futures.keys().next().expect("an allocated future").clone()
}

#[test]
fn r16_a_capability_at_a_type_other_than_the_payload_type() {
    // Δ(φ) = fut(string) while the task that owns φ! binds an integer through it.
    let prog = load(N9);
    let machine = Machine::new(&prog).unwrap();
    let mut state = machine.initial();
    run_until(&machine, &mut state, |s| !s.futures.is_empty());
    let phi = the_future(&state);
    let mut bad = state.clone();
    bad.world.insert(phi, Ty::fut(Ty::Str));
    assert!(validate(&machine, &bad).is_err());
}

#[test]
fn the_ownership_equation() {
    let prog = load(N9);
    let machine = Machine::new(&prog).unwrap();
    let mut state = machine.initial();
    // After R-SPAWN the child is the sole owner of φ!, and the parent stands at its wait.
    run_until(&machine, &mut state, |s| s.tasks.len() == 2);
    let phi = the_future(&state);
    let child = TaskId::root().spawned(0);
    assert!(state.tasks.contains_key(&child));

    // An unresolved future without an owner.
    let mut bad = state.clone();
    bad.tasks.remove(&child);
    rejected(&machine, &bad, "has no owner");

    // Two owners.
    let mut bad = state.clone();
    let copy = bad.tasks[&child].clone();
    bad.tasks.insert(TaskId::root().spawned(7), copy);
    rejected(&machine, &bad, "is held by both");

    // An owner of a future that is already resolved.
    let mut bad = state.clone();
    bad.futures.insert(phi.clone(), FutState::Some(Term::Int(1)));
    rejected(&machine, &bad, "is already resolved");

    // A capability for a future that is not allocated.
    let mut bad = state.clone();
    bad.futures.remove(&phi);
    assert!(validate(&machine, &bad).is_err());

    // A status that does not match the head of the process.
    let mut bad = state.clone();
    bad.tasks.get_mut(&child).unwrap().status = Status::WaitF(phi.clone());
    rejected(&machine, &bad, "does not match the head");

    // A future bound to a value that is not of its payload type.
    let mut done = state.clone();
    run_until(&machine, &mut done, |s| matches!(s.futures.values().next(), Some(FutState::Some(_))));
    let mut bad = done.clone();
    bad.futures.insert(phi, FutState::Some(Term::Str("seven".into())));
    assert!(validate(&machine, &bad).is_err());
}

#[test]
fn mailboxes() {
    let prog = load(
        "data atom = done\next out : ch(atom)\n\
         main = (new c:atom, 2) c<done> . c(x) . out<x> . 0",
    );
    let machine = Machine::new(&prog).unwrap();
    let mut state = machine.initial();
    run_until(&machine, &mut state, |s| s.mailboxes.values().any(|m| m.queue.len() == 1));
    let c = state.mailboxes.keys().next().unwrap().clone();
    let message = state.mailboxes[&c].queue[0].clone();

    // More messages than the capacity.
    let mut bad = state.clone();
    let queue = &mut bad.mailboxes.get_mut(&c).unwrap().queue;
    queue.push_back(message.clone());
    queue.push_back(message);
    rejected(&machine, &bad, "with capacity");

    // A message that is not of the payload type.
    let mut bad = state.clone();
    bad.mailboxes.get_mut(&c).unwrap().queue.push_back(Term::Int(1));
    assert!(validate(&machine, &bad).is_err());

    // A mailbox for an environment channel.
    let mut bad = state.clone();
    let mailbox = bad.mailboxes[&c].clone();
    bad.mailboxes.insert(Name::Ext("out".into()), mailbox);
    rejected(&machine, &bad, "environment channel");

    // A name in Δ that nothing allocated.
    let mut bad = state.clone();
    bad.mailboxes.remove(&c);
    assert!(validate(&machine, &bad).is_err());
}
