//! Groups of tasks on the parallel runtime (specification v0.13, §3.3 *Groups*, §5
//! *Groups*), beyond the controls B40–B45 that `streamlog conform` runs.
//!
//! A member that only computes, with no effect outside its task, is removed after a failure
//! in its group at its next step (a safe point, F1), so the group ends and reports. Without
//! that removal the effect guard alone would leave it running for ever, and its maker
//! waiting for ever.

use std::sync::Arc;
use std::time::Duration;
use streamlog_check::elaborate;
use streamlog_core::{Label, Outcome};
use streamlog_pim::code::Code;
use streamlog_pim::{Config, Event, Machine};
use streamlog_syntax::load_formal;

fn load(src: &str) -> Arc<Code> {
    let mut prog = load_formal(src).unwrap_or_else(|ds| panic!("{ds:?}"));
    elaborate(&mut prog).unwrap_or_else(|es| panic!("{es:?}"));
    streamlog_pim::load(&prog).unwrap_or_else(|e| panic!("{e}"))
}

/// The visible labels of a run that must complete within a few seconds.
fn completed(code: &Arc<Code>, workers: usize, quantum: u32) -> Vec<String> {
    let machine =
        Machine::start(code.clone(), Config { collect: Some(1), workers, quantum, ..Config::default() });
    let mut labels = Vec::new();
    loop {
        let Some(event) = machine.next_event(Duration::from_secs(5)) else {
            panic!("{workers} workers, quantum {quantum}: no end within 5 s, so a member was never removed");
        };
        match event {
            Event::Label(label @ (Label::Out(..) | Label::Caught(_) | Label::Err(_))) => {
                labels.push(label.to_string())
            }
            Event::Halt(outcome) => {
                assert_eq!(outcome, Outcome::Completed, "{workers} workers, quantum {quantum}: {labels:?}");
                return labels;
            }
            other => panic!("unexpected {other:?}"),
        }
    }
}

#[test]
fn a_member_that_only_computes_is_removed_after_a_failure() {
    let code = load(
        "Ext: outo : ch(std::outcome)
proc spin : +int
spin(n) :- spin(n) . 0
proc twin : +int
twin(n) :- spawn spin(n) . (1 = 2) . 0
P₀ = (νφ:std::outcome) group φ! twin(0) . wait φ(o) . outo⟨o⟩ . 0",
    );
    for (workers, quantum) in [(1, 256), (1, 1), (4, 1), (16, 7)] {
        assert_eq!(
            completed(&code, workers, quantum),
            ["caught(fail)", "outo!std::failed(std::fail)"],
            "{workers} workers, quantum {quantum}"
        );
    }
}

#[test]
fn a_member_that_searches_for_ever_is_removed_after_a_failure() {
    // §4.5, R42 (v0.13.8): "an implementation that cannot remove a member from a divergent search
    // never ends the group". The second predicate has two clauses, so that several workers share
    // its search; the queries are those of Theorem 4(c).
    for clauses in ["loop(x) :- loop(x) . 0", "loop(x) :- loop(x) . 0\nloop(x) :- loop(x) . (x = 1) . 0"] {
        for query in ["(∃x:int) ({} = all(x : loop(x))) . 0", "(∃x:int) once loop(x) . 0"] {
            let code = load(&format!(
                "pred loop : −int\n{clauses}\n\
                 proc search : +int\nsearch(n) :- {query}\n\
                 proc two : +int\ntwo(n) :- spawn search(n) . (0 = n) . 0\n\
                 P₀ = (νφ:std::outcome) group φ! two(1) . 0"
            ));
            for (workers, quantum) in [(1, 256), (1, 1), (4, 1), (16, 7)] {
                assert_eq!(
                    completed(&code, workers, quantum),
                    ["caught(fail)"],
                    "{query}, {workers} workers, quantum {quantum}"
                );
            }
        }
    }
}

#[test]
fn a_group_below_a_failed_group_reports_aborted() {
    // The outer group fails while the inner one has a member that waits for ever; the inner
    // group is marked `aborted`, its member removed, and both report.
    let code = load(
        "Ext: outo : ch(std::outcome)
proc idle : +fut(int)
idle(f) :- wait f(x) . 0
proc nest : +fut(int)
nest(f) :- (νψ:std::outcome) group ψ! idle(f) . (1 = 2) . wait ψ(o) . outo⟨o⟩ . 0
P₀ = (νγ:int) (νφ:std::outcome) group φ! nest(γ) . wait φ(o) . outo⟨o⟩ . (γ! := 0) . 0",
    );
    for (workers, quantum) in [(1, 256), (4, 1), (16, 7)] {
        let labels = completed(&code, workers, quantum);
        assert_eq!(
            labels,
            ["caught(fail)", "outo!std::failed(std::fail)"],
            "{workers} workers, quantum {quantum}"
        );
    }
}

/// A receive wakes one blocked sender. If that one is removed with its group before it runs, the
/// next must be woken (`crate::model` has the same for every interleaving of two workers). Up to
/// 0.4.15 about one run in a hundred of this program ended in `δ`, with a blocked sender beside an
/// empty mailbox.
#[test]
fn a_removed_member_takes_no_wake_with_it() {
    let code = load(
        "proc feed : +snd(int)\n\
         feed(o) :- o⟨1⟩ . 0\n\
         proc crew : +snd(int)\n\
         crew(o) :- spawn feed(o) . (1 = 2) . 0\n\
         proc drain : +rcv(int)\n\
         drain(i) :- on i(x) then drain(i) . 0 else 0\n\
         main = (νc:int, 1) spawn feed(c⁺) . (νw:std::outcome) group w! crew(c⁺) .\n\
                spawn feed(c⁺) . spawn feed(c⁺) . spawn drain(c⁻) . 0\n",
    );
    for run in 0..2_000 {
        let labels = completed(&code, [8, 4, 2][run % 3], [256, 1][run % 2]);
        assert!(
            labels == ["caught(fail)"] || labels == ["caught(fail)", "err(poisoned(aborted))"],
            "{labels:?}"
        );
    }
}
