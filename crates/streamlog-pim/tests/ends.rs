//! Channel ends and capabilities in messages on the parallel runtime (specification v0.13,
//! §3.1 *Closing and abandonment*, §3.3, §5), beyond the controls B35–B39 that
//! `streamlog conform` runs.
//!
//! The runtime decides closing and abandonment from its books of who holds which names
//! (`streamlog_pim::holders`). Each program here has exactly one trace on the reference
//! machine, under every interleaving (`streamlog ref explore`); the runtime must show it
//! on every run, with one worker and with many.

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

/// Runs the program several times in each configuration; every run must complete within a
/// few seconds with exactly these visible labels.
fn always(src: &str, expected: &[&str]) {
    let code = load(src);
    for (workers, quantum) in [(1, 256), (1, 1), (4, 1), (16, 7), (16, 256)] {
        for round in 0..8 {
            let machine = Machine::start(
                code.clone(),
                Config { collect: Some(1), workers, quantum, ..Config::default() },
            );
            let mut labels = Vec::new();
            loop {
                let Some(event) = machine.next_event(Duration::from_secs(5)) else {
                    panic!(
                        "{workers} workers, quantum {quantum}, round {round}: no end within 5 s: {labels:?}"
                    );
                };
                match event {
                    Event::Label(label @ (Label::Out(..) | Label::Caught(_) | Label::Err(_))) => {
                        labels.push(label.to_string())
                    }
                    Event::Halt(outcome) => {
                        assert_eq!(
                            outcome,
                            Outcome::Completed,
                            "{workers} workers, quantum {quantum}: {labels:?}"
                        );
                        break;
                    }
                    other => panic!("unexpected {other:?}"),
                }
            }
            assert_eq!(labels, expected, "{workers} workers, quantum {quantum}, round {round}");
        }
    }
}

const PROD_CONSUME: &str = "proc prod : +snd(int)
prod(o) :- o⟨1⟩ . o⟨2⟩ . o⟨3⟩ . 0
proc consume : +rcv(int) × +int
consume(i, a) :- on i(x) then (∃b:int) once int::add(a, x, b) . consume(i, b) . 0 else out⟨a⟩ . 0
";

#[test]
fn a_send_with_room_on_an_abandoned_channel_fails() {
    // B46 (v0.13.2): `c⁻` occurs nowhere, so `c` is plainly abandoned and only R-SEND-GONE
    // applies, although the mailbox has room. The runtime decides abandonment exactly at
    // every send on an end, so it fails also where v0.13.2 would let the send go through
    // (R39); `spec/ERRATA.md`, E6.
    always("Ext: out : ch(int)\nP₀ = (νc:int, 1) c⁺⟨1⟩ . out⟨0⟩ . 0", &["err(closed)"]);
}

#[test]
fn an_end_only_in_its_own_queue_is_not_reachable() {
    // R35: after the first send, `c⁻` is only in the queue of `c`, which only a holder of
    // `c` or `c⁻` reaches. The channel is abandoned, its queue emptied, the second send fails.
    always(
        "Ext: out : ch(int)
data rb = rb(rcv(rb))
P₀ = (νc:rb, 1) (νd:rb, 1) c⁺⟨rb(c⁻)⟩ . c⁺⟨rb(d⁻)⟩ . out⟨0⟩ . 0",
        &["err(closed)"],
    );
}

#[test]
fn a_capability_travels_in_a_message() {
    always(
        "Ext: out : ch(int)
proc serve : +rcv(int ; prom(int))
serve(i) :- i(x ; u) . (u := x) . 0
P₀ = (νc:int ; prom(int), 1) (νφ:int) spawn serve(c⁻) . c⁺⟨5 ; φ!⟩ . wait φ(r) . out⟨r⟩ . 0",
        &["out!5"],
    );
}

#[test]
fn an_end_received_in_a_message_keeps_its_channel_open() {
    // `c⁺` travels to `relay` in a message on `d`; while it is in the queue of `d`, and
    // after `relay` has received it, `c` is not closed. A runtime that books the receive late
    // closes it in between, and the consumer reports 0.
    always(
        &format!(
            "Ext: out : ch(int)
data sb = sb(snd(int))
{PROD_CONSUME}proc relay : +rcv(sb)
relay(j) :- j(b) . (∃o:snd(int)) (b = sb(o)) . prod(o) . 0
P₀ = (νd:sb, 1) (νc:int, 1) spawn relay(d⁻) . spawn consume(c⁻, 0) . d⁺⟨sb(c⁺)⟩ . 0"
        ),
        &["out!6"],
    );
}

#[test]
fn a_blocked_sender_is_woken_when_its_channel_is_abandoned() {
    always(
        "Ext: out : ch(int)
proc drop1 : +rcv(int)
drop1(i) :- i(x) . 0
P₀ = (νc:int, 1) spawn drop1(c⁻) . c⁺⟨1⟩ . c⁺⟨2⟩ . c⁺⟨3⟩ . out⟨0⟩ . 0",
        &["err(closed)"],
    );
}

#[test]
fn a_stream_with_many_producers_ends_once_after_every_message() {
    // Sixteen producers on copies of `c⁺`: the stream ends when the last of them has gone,
    // and not before. (The reference machine explores two producers: `out!12` only.)
    always(
        &format!(
            "Ext: out : ch(int)
{PROD_CONSUME}proc many : +snd(int) × +int
many(o, n) :- if ord::eq(n, 0) then 0 else (∃m:int) once int::sub(n, 1, m) . spawn prod(o) . many(o, m) . 0
P₀ = (νc:int, 4) spawn consume(c⁻, 0) . many(c⁺, 16) . 0"
        ),
        &["out!96"],
    );
}

/// The record of a run: its lines in order, and the id of the first channel it allocated.
fn recorded(src: &str, workers: usize) -> (Vec<String>, String) {
    let code = load(src);
    let mut machine = Machine::start(
        code,
        Config { collect: Some(1), workers, quantum: 1, recording: true, ..Config::default() },
    );
    loop {
        match machine.next_event(Duration::from_secs(5)) {
            Some(Event::Halt(_)) => break,
            Some(_) => {}
            None => panic!("no end within 5 s"),
        }
    }
    let lines: Vec<String> = machine.record().lines().map(str::to_string).collect();
    let chan = lines
        .iter()
        .find_map(|l| l.strip_prefix("alloc ").and_then(|r| r.split(' ').nth(1)))
        .filter(|id| !id.starts_with('f'))
        .unwrap_or_else(|| panic!("no channel allocated: {lines:?}"))
        .to_string();
    (lines, chan)
}

#[test]
fn a_recorded_run_logs_its_losses_and_what_it_read_from_the_books() {
    // C39 (`plans/0.4-w4-tools.md`): the order of the losses and of the decisions read from
    // the books, which the replay of programs with ends needs.
    for workers in [1, 4] {
        // R-SEND-GONE: the send read the channel as abandoned; then the failing task dropped
        // the send end it held.
        let (lines, c) = recorded("Ext: out : ch(int)\nP₀ = (νc:int, 1) c⁺⟨1⟩ . out⟨0⟩ . 0", workers);
        let gone = lines.iter().position(|l| *l == format!("gone 0 {c}"));
        let dropped = lines.iter().position(|l| *l == format!("drop 0 {c}+"));
        assert!(gone.is_some() && dropped.is_some() && gone < dropped, "{lines:?}");

        // Every send of the producer read the channel as held, a blocked one again when it was
        // woken (R-SEND-BLK reads it too); the consumer's `on` read it as closed only after
        // the producer's last send had dropped `c⁺`, booked in that send's critical section.
        let (lines, c) = recorded(
            &format!(
                "Ext: out : ch(int)\n{PROD_CONSUME}P₀ = (νc:int, 1) spawn consume(c⁻, 0) . prod(c⁺) . 0"
            ),
            workers,
        );
        let held: Vec<&String> = lines.iter().filter(|l| l.starts_with("held ")).collect();
        let sends = lines.iter().filter(|l| **l == format!("chan {c} send 0")).count();
        assert_eq!(sends, 3, "{lines:?}");
        assert!(held.len() >= sends, "{lines:?}");
        assert!(held.iter().all(|l| l.ends_with(&format!(" {c}"))), "{lines:?}");
        let end = lines.iter().position(|l| l.starts_with("end ") && l.ends_with(&format!(" {c}")));
        let dropped = lines
            .iter()
            .position(|l| l.starts_with("drop ") && l.split(' ').skip(2).any(|o| o == format!("{c}+")));
        assert!(end.is_some() && dropped.is_some() && dropped < end, "{lines:?}");
        assert!(lines.iter().any(|l| *l == "event 0.s0 out!6"), "{lines:?}");
    }
}
