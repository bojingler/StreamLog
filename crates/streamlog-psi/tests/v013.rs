//! Specification v0.13 on the reference machine: the regression cases R35–R42 of §4.5, and
//! mutations of the validator for the owners that v0.13 adds (the messages in the queues
//! and the groups, §4.1).

use streamlog_check::elaborate;
use streamlog_core::{Action, ErrorValue, FutState, Label, Name, Proc, Program};
use streamlog_psi::machine::{abandoned, closed, doomed, reach};
use streamlog_psi::{Enabled, Machine, Rule, State, Status, validate};
use streamlog_syntax::load_formal;

fn load(src: &str) -> Program {
    let mut prog = load_formal(src).unwrap_or_else(|d| panic!("{d:?}"));
    elaborate(&mut prog).unwrap_or_else(|e| panic!("{e:?}"));
    prog
}

/// Steps the first task that can move, validating every state, until `stop` holds; returns
/// the labels of the steps taken.
fn run_until(machine: &Machine<'_>, state: &mut State, mut stop: impl FnMut(&State) -> bool) -> Vec<Label> {
    let mut labels = Vec::new();
    for _ in 0..10_000 {
        if stop(state) {
            return labels;
        }
        let (id, _) = machine
            .enabled_all(state)
            .into_iter()
            .find(|(_, e)| matches!(e, Enabled::Step(_)))
            .expect("a task that can move");
        labels.push(machine.step(state, &id, None).unwrap().label);
        validate(machine, state).unwrap();
    }
    panic!("the stop condition was not reached");
}

fn the_channel(state: &State) -> Name {
    state.mailboxes.keys().next().expect("a channel").clone()
}

#[test]
fn r35_an_end_in_a_queue_is_reachable_only_through_a_receiver() {
    // §4.5, R35: `M(c) = (box(c⁺), 1)` and one task, first `⟨c⁻(x) . 0, run⟩`, then `⟨0, run⟩`.
    let prog = load("data box = box(snd(box))\nmain = (νc:box, 1) c⁺⟨box(c⁺)⟩ . c⁻(x) . 0");
    let machine = Machine::new(&prog).unwrap();
    let mut state = machine.initial();
    run_until(&machine, &mut state, |s| s.mailboxes.values().any(|m| !m.queue.is_empty()));
    let c = the_channel(&state);
    let r = reach(&state);
    assert!(!closed(&r, &c) && !abandoned(&r, &c), "the receiver reaches the message and with it c⁺");

    let mut second = state.clone();
    second.tasks.values_mut().next().unwrap().proc = Proc::Nil;
    let r = reach(&second);
    assert!(closed(&r, &c) && abandoned(&r, &c), "c⁺ occurs in the state, but no name of c is reachable");
    Machine::settle(&mut second);
    assert!(second.mailboxes[&c].queue.is_empty(), "settling empties the queue of an abandoned channel");
}

const B38: &str = "Ext: out : ch(int)
proc ask : +snd(int ; prom(int)) × prom(int)
ask(s, u) :- (νφ:int) s⟨7 ; φ!⟩ . (u := 0) . wait φ(r) . out⟨r⟩ . 0
proc idle : +rcv(int ; prom(int)) × +fut(int)
idle(i, g) :- wait g(z) . stop(i) . 0
proc stop : +rcv(int ; prom(int))
stop(i) :- 0
main = (νc:int ; prom(int), 1) (νγ:int) spawn idle(c⁻, γ) . ask(c⁺, γ!) . 0";

#[test]
fn r36_a_message_owns_its_capability_until_settling_poisons_it() {
    // §4.5, R36: the state of B38 after the client's send, then the server's step to `0`.
    let prog = load(B38);
    let machine = Machine::new(&prog).unwrap();
    let mut state = machine.initial();
    run_until(&machine, &mut state, |s| s.mailboxes.values().any(|m| !m.queue.is_empty()));
    let c = the_channel(&state);
    let phi = state.mailboxes[&c].queue[0].caps[0].clone();
    assert_eq!(state.futures[&phi], FutState::None);
    assert!(state.tasks.values().all(|t| !t.proc.fwc().contains(&phi)), "no task holds φ!");
    // Well-typed with the message as the owner (`run_until` validated it); a validator that
    // knows only tasks as owners rejects it.
    let mut orphan = state.clone();
    orphan.mailboxes.get_mut(&c).unwrap().queue[0].caps.clear();
    let why = validate(&machine, &orphan).unwrap_err();
    assert!(why.contains("capabilities") || why.contains("no owner"), "{why}");

    // The server's step to `0` makes `c` abandoned; settling, in that step, poisons φ.
    let labels = run_until(&machine, &mut state, |s| s.futures.get(&phi) != Some(&FutState::None));
    assert_eq!(state.futures[&phi], FutState::Err(ErrorValue::Dropped));
    assert!(state.mailboxes[&c].queue.is_empty());
    assert!(labels.iter().all(|l| matches!(l, Label::Tau)), "{labels:?}");
}

#[test]
fn r37_a_waiting_receiver_on_a_closed_channel_is_woken() {
    // §4.5, R37: `M(c) = (ε, 1)`, no mark, and the single task `⟨c⁻(x) . 0, waitc(c)⟩`.
    for (src, deadlocked) in [("main = (νc:int, 1) c⁻(x) . 0", false), ("main = (νc:int, 1) c(x) . 0", true)]
    {
        let prog = load(src);
        let machine = Machine::new(&prog).unwrap();
        let mut state = machine.initial();
        run_until(&machine, &mut state, |s| !s.mailboxes.is_empty());
        let c = the_channel(&state);
        let task = state.tasks.values_mut().next().unwrap();
        task.status = Status::WaitC(c.clone());
        validate(&machine, &state).unwrap();
        let id = state.tasks.keys().next().unwrap().clone();
        if deadlocked {
            // The task holds `c`: the channel is not closed, as in v0.12.
            assert_eq!(machine.enabled(&state, &id), Enabled::Suspended);
            assert!(machine.is_terminal(&state));
        } else {
            assert_eq!(machine.enabled(&state, &id), Enabled::Step(Rule::Wake));
            assert!(!machine.is_terminal(&state));
            machine.step(&mut state, &id, None).unwrap();
            assert_eq!(machine.enabled(&state, &id), Enabled::Step(Rule::RecvEnd));
            let fired = machine.step(&mut state, &id, None).unwrap();
            assert_eq!(fired.label, Label::Err(ErrorValue::Closed));
        }
    }
}

const B44: &str = "Ext: out : ch(int),  outo : ch(std::outcome)
proc duo : +fut(int)
duo(f) :- spawn stuck(f) . (1 = 2) . 0
proc stuck : +fut(int)
stuck(f) :- wait f(x) . out⟨x⟩ . 0
main = (νψ:int) (νφ:std::outcome) group φ! duo(ψ) . wait φ(o) . outo⟨o⟩ . (ψ! := 0) . 0";

#[test]
fn r38_the_outcome_of_a_failed_group_waits_for_its_last_member() {
    // §4.5, R38: the state of B44 after the failure of `duo`.
    let prog = load(B44);
    let machine = Machine::new(&prog).unwrap();
    let mut state = machine.initial();
    let labels = run_until(&machine, &mut state, |s| s.groups.values().any(|g| g.mark.is_some()));
    assert_eq!(labels.last(), Some(&Label::Caught(ErrorValue::Fail)));
    let (_, group) = state.groups.iter().next().unwrap();
    let phi = group.future.clone();
    assert_eq!(state.futures[&phi], FutState::None, "the group holds φ! until its last member has gone");
    let member = state
        .tasks
        .iter()
        .find(|(_, t)| t.group.is_some())
        .map(|(id, _)| id.clone())
        .expect("the member `stuck` remains");
    assert!(doomed(&state, &state.tasks[&member]));
    // R-WAKE if it is suspended, then R-KILL: its only steps.
    loop {
        match machine.enabled(&state, &member) {
            Enabled::Step(Rule::Wake) => {
                machine.step(&mut state, &member, None).unwrap();
            }
            Enabled::Step(Rule::Kill) => {
                assert_eq!(state.futures[&phi], FutState::None);
                let fired = machine.step(&mut state, &member, None).unwrap();
                assert_eq!(fired.label, Label::Tau, "R-KILL is silent");
                break;
            }
            other => panic!("a doomed member has {other:?}"),
        }
        validate(&machine, &state).unwrap();
    }
    validate(&machine, &state).unwrap();
    assert_eq!(
        state.futures[&phi],
        FutState::Some(ErrorValue::outcome(Some(&ErrorValue::Fail))),
        "settling of the R-KILL step resolves φ"
    );
    assert!(state.groups.is_empty());
}

#[test]
fn the_validator_knows_the_groups() {
    // §4.1, `Δ ⊢ 𝔾` and the ownership equation with groups as owners.
    let prog = load(B44);
    let machine = Machine::new(&prog).unwrap();
    let mut state = machine.initial();
    run_until(&machine, &mut state, |s| !s.groups.is_empty());
    let h = state.groups.keys().next().unwrap().clone();

    // A group whose capability a task holds as well: two owners.
    let mut both = state.clone();
    let maker = both.tasks.values_mut().find(|t| t.group.is_none()).unwrap();
    maker.proc = Proc::act(
        streamlog_core::Action::Bind(
            streamlog_core::Cap::Fut(both.groups[&h].future.clone()),
            ErrorValue::outcome(None),
        ),
        maker.proc.clone(),
    );
    let why = validate(&machine, &both).unwrap_err();
    assert!(why.contains("held by both"), "{why}");

    // A group without a member.
    let mut empty = state.clone();
    for t in empty.tasks.values_mut() {
        t.group = None;
    }
    let why = validate(&machine, &empty).unwrap_err();
    assert!(why.contains("no member"), "{why}");

    // A task in a group that does not exist.
    let mut lost = state.clone();
    lost.groups.clear();
    let why = validate(&machine, &lost).unwrap_err();
    assert!(why.contains("does not exist"), "{why}");

    // An outcome that is not a `std::outcome`.
    let mut wrong = state.clone();
    wrong.groups.get_mut(&h).unwrap().future = Name::Ext("out".into());
    let why = validate(&machine, &wrong).unwrap_err();
    assert!(why.contains("std::outcome"), "{why}");
}

/// The completed traces of every run, as `streamlog ref explore` shows them, and whether a
/// fair run never ends.
fn every_trace(src: &str) -> (Vec<String>, bool) {
    let prog = load(src);
    let machine = Machine::new(&prog).unwrap();
    let runs =
        streamlog_psi::every_run(&machine, machine.initial(), &[], &streamlog_psi::Exploration::default())
            .unwrap();
    assert!(runs.incomplete.is_none(), "{runs:?}");
    (runs.traces.iter().map(|t| streamlog_psi::show_trace(t)).collect(), runs.endless.is_some())
}

#[test]
fn r39_a_send_may_go_through_where_a_receive_end_survives_out_of_reach() {
    // §4.5, R39 (v0.13.2): after the bind, `c⁻` lies only in the value of `ψ`, which no task
    // holds: `c` is abandoned but not plainly abandoned, and R-SEND applies beside R-SEND-GONE.
    let r39 = "Ext: out : ch(int)\nmain = (νc:int, 1) (νψ:rcv(int)) (ψ! := c⁻) . c⁺⟨1⟩ . out⟨0⟩ . 0";
    let prog = load(r39);
    let machine = Machine::new(&prog).unwrap();
    let mut state = machine.initial();
    run_until(&machine, &mut state, |s| {
        s.tasks.values().any(|t| matches!(&t.proc, Proc::Act(streamlog_core::Action::Send(..), _)))
    });
    let c = the_channel(&state);
    assert!(abandoned(&reach(&state), &c), "no task holds ψ");
    assert!(!streamlog_psi::machine::plainly_abandoned(&state, &c), "c⁻ occurs in Φ(ψ)");
    let id = state.tasks.keys().next().unwrap().clone();
    assert_eq!(machine.enabled(&state, &id), Enabled::Step(Rule::SendGone));
    assert_eq!(machine.alternatives(&state, &id), [Rule::SendGone, Rule::Send]);
    // R-SEND: the message is dropped by the settling of the same step.
    let mut sent = state.clone();
    machine.step_with(&mut sent, &id, Rule::Send).unwrap();
    validate(&machine, &sent).unwrap();
    assert!(sent.mailboxes[&c].queue.is_empty(), "settling drops the message at once");
    assert_eq!(every_trace(r39), (vec!["out!0 ✓".to_string(), "err(closed) ✓".to_string()], false));

    // B46: without the bind, `c` is plainly abandoned from the start; only R-SEND-GONE.
    let b46 = "Ext: out : ch(int)\nmain = (νc:int, 1) c⁺⟨1⟩ . out⟨0⟩ . 0";
    assert_eq!(every_trace(b46), (vec!["err(closed) ✓".to_string()], false));
}

#[test]
fn r40_a_procedure_body_brings_a_channel_of_ext_that_no_task_held() {
    // §4.5, R40 (v0.13.3, erratum E7): the third case of Lemma 11. `out` is reachable after
    // R-PROC, although it was not before and the step allocated nothing.
    let prog = load("Ext: out : ch(int)\nproc emit : +int\nemit(n) :- out⟨n⟩ . 0\nmain = emit(1) . 0");
    let machine = Machine::new(&prog).unwrap();
    let mut state = machine.initial();
    let id = state.tasks.keys().next().unwrap().clone();
    assert_eq!(machine.enabled(&state, &id), Enabled::Step(Rule::Proc));
    assert!(reach(&state).is_empty(), "no process mentions out");
    machine.step(&mut state, &id, None).unwrap();
    validate(&machine, &state).unwrap();
    let out = Name::Ext(streamlog_core::Symbol::new("out"));
    assert_eq!(reach(&state).into_iter().collect::<Vec<_>>(), [(out, None)], "the body mentions it");
    assert!(
        state.mailboxes.is_empty() && state.futures.is_empty(),
        "nothing was allocated, and out has no mailbox"
    );
}

/// The traces of every run from a state of `prog`, whatever the state is.
fn traces_from(prog: &Program, state: State) -> Vec<String> {
    let machine = Machine::new(prog).unwrap();
    let exploration = streamlog_psi::Exploration { validating: false, ..Default::default() };
    let runs = streamlog_psi::every_run(&machine, state, &[], &exploration).unwrap();
    assert!(runs.incomplete.is_none(), "{runs:?}");
    runs.traces.iter().map(|t| streamlog_psi::show_trace(t)).collect()
}

#[test]
fn r41_a_well_typed_state_is_settled() {
    // §4.5, R41 (v0.13.8, erratum E8): an abandoned channel holds `⟨0 ; φ!⟩`, a task waits for φ,
    // and the designated task has not started its query. A receiver brings the message into the
    // queue; without it the channel is abandoned.
    let state_of = |all: &str| {
        let prog = load(&format!(
            "pred p : −int\n\
             main = (νc:int ; prom(int), 1) (νφ:int) c⟨0 ; φ!⟩ .\n\
             \x20 (c(y ; u) . (u := y) . 0 | (wait φ(z) . 0 | (∃x:int) ({{1}} = {all}(x : p(x))) . 0))"
        ));
        let machine = Machine::new(&prog).unwrap();
        let mut state = machine.initial();
        // Every step but those of the receiver and of the query; the waiter suspends.
        while let Some(id) = state.tasks.iter().find_map(|(id, t)| {
            let last = matches!(t.proc, Proc::Act(Action::Recv(..) | Action::All(..), _));
            (!last && matches!(machine.enabled(&state, id), Enabled::Step(_))).then(|| id.clone())
        }) {
            machine.step(&mut state, &id, None).unwrap();
            validate(&machine, &state).unwrap();
        }
        assert_eq!(state.tasks.len(), 3);
        assert!(state.tasks.values().any(|t| matches!(t.status, Status::WaitF(_))));
        state.tasks.retain(|_, t| !matches!(t.proc, Proc::Act(Action::Recv(..), _)));
        let c = the_channel(&state);
        assert!(abandoned(&reach(&state), &c) && state.mailboxes[&c].queue.len() == 1);
        (prog, state)
    };
    let (prog, all) = state_of("all");
    let machine = Machine::new(&prog).unwrap();
    let why = validate(&machine, &all).unwrap_err();
    assert!(why.contains("is abandoned") && why.contains("not settled"), "{why}");
    // It is the only condition the state misses: settled, it is well-typed.
    let mut settled = all.clone();
    Machine::settle(&mut settled);
    validate(&machine, &settled).unwrap();
    // Why it is a condition: the first step of the search settles the state, and the waiter may
    // fail before the search ends. `tabled all` fails in the step that settles, so Theorem 4(b)
    // does not hold for this state although the search is finite …
    let first = |prog: &Program, state: State, label: &str| {
        traces_from(prog, state).iter().any(|t| t.starts_with(label))
    };
    let (tabled_prog, tabled) = state_of("tabled all");
    assert!(first(&prog, all, "err(poisoned(dropped))"));
    assert!(!first(&tabled_prog, tabled.clone(), "err(poisoned(dropped))"));
    // … and it holds for the settled one.
    let mut settled_tabled = tabled;
    Machine::settle(&mut settled_tabled);
    let sorted = |mut traces: Vec<String>| {
        traces.sort();
        traces
    };
    let both = sorted(traces_from(&prog, settled));
    assert_eq!(both, sorted(traces_from(&tabled_prog, settled_tabled)));
    assert_eq!(both, ["err(fail) err(poisoned(dropped)) ✓", "err(poisoned(dropped)) err(fail) ✓"]);
}

#[test]
fn r42_a_divergent_search_ends_with_its_group() {
    // §4.5, R42 (v0.13.8, erratum E9): a group with two members, one searching for ever and one
    // that fails. The failure is caught, R-KILL removes the other, and the program halts.
    let program = |all: &str| {
        format!(
            "pred loop : −int\nloop(x) :- loop(x) . 0\n\
             proc search : +int\nsearch(n) :- (∃x:int) ({{}} = {all}(x : loop(x))) . 0\n\
             proc two : +int\ntwo(n) :- spawn search(n) . (0 = n) . 0\n\
             main = (νφ:std::outcome) group φ! two(1) . 0"
        )
    };
    assert_eq!(every_trace(&program("all")).0, ["caught(fail) ✓"]);
    // `tabled all` ends, and the program halts with the same trace: that it can halt does not
    // tell the two apart in a group.
    assert_eq!(every_trace(&program("tabled all")).0, ["caught(fail) ✓"]);
    // In no group the search goes on for ever, and no run is complete.
    let (traces, endless) =
        every_trace("pred loop : −int\nloop(x) :- loop(x) . 0\nmain = (∃x:int) ({} = all(x : loop(x))) . 0");
    assert!(traces.is_empty() && endless, "{traces:?}");
}

#[test]
fn a_sender_does_not_send_to_an_abandoned_channel_for_ever() {
    // §3.7, clause (iii) (v0.13.2): R-SEND may go through at an abandoned channel, but no fair
    // run takes it infinitely often, so the only fair runs end with `err(closed)`.
    let (traces, endless) = every_trace(
        "Ext: out : ch(int)
proc again : +snd(int)
again(o) :- o⟨1⟩ . again(o) . 0
main = (νc:int, 1) (νψ:rcv(int)) (ψ! := c⁻) . again(c⁺) . 0",
    );
    assert_eq!(traces, ["err(closed) ✓"]);
    assert!(!endless, "a run that sends to nobody for ever is not fair");
}
