//! Record and replay (W4; `docs/syntax.md`, *Record and replay*): `streamlog run --record
//! <file>` writes what the parallel runtime did, and `streamlog replay <program> <file>`
//! runs the reference machine along it and checks that the run is one of its executions.
//!
//! The record names tasks by their paths (`Task::path`, the reference machine's `TaskId`)
//! and holds, for each channel, the order of its R-SEND and R-RECV steps; the visible labels
//! in their order, each with its task; and the channels each task allocated, in order, by
//! which the replay pairs the runtime's numbers with the reference machine's names. Every
//! other step of a task is its own and commutes with every other task's, so the replay
//! takes those freely, in turn. Futures need no entry: one binder, and every reader after it.

use crate::machine::{Enabled, Machine, Rule, State};
use crate::validate;
use std::collections::{BTreeMap, BTreeSet, VecDeque};
use streamlog_core::{Action, Label, Name, Proc, Program, Term};

/// The first line of a record.
pub const HEADER: &str = "% streamlog record 1";

/// A record, read.
#[derive(Default, Debug)]
struct Record {
    /// Per task, the runtime's numbers of the channels it allocated, in order.
    allocs: BTreeMap<String, VecDeque<u32>>,
    /// Per channel (the runtime's number), its steps: the task, and whether a send.
    chans: BTreeMap<u32, VecDeque<(String, bool)>>,
    /// The visible labels, each with its task.
    events: VecDeque<(String, String)>,
    /// The exit status of the run.
    status: u8,
}

fn read(text: &str) -> Result<Record, String> {
    let mut r = Record::default();
    let mut lines = text.lines();
    if lines.next() != Some(HEADER) {
        return Err(format!("not a record: the first line is not `{HEADER}`"));
    }
    let mut status = None;
    for (n, line) in lines.enumerate() {
        let bad = || format!("line {}: `{line}` is no entry of a record", n + 2);
        let mut words = line.splitn(3, ' ');
        match (words.next(), words.next(), words.next()) {
            (Some("alloc"), Some(who), Some(id)) => {
                r.allocs.entry(who.to_string()).or_default().push_back(id.parse().map_err(|_| bad())?)
            }
            (Some("chan"), Some(id), Some(rest)) => {
                let (op, who) = rest.split_once(' ').ok_or_else(bad)?;
                let send = match op {
                    "send" => true,
                    "recv" => false,
                    _ => return Err(bad()),
                };
                r.chans.entry(id.parse().map_err(|_| bad())?).or_default().push_back((who.to_string(), send));
            }
            (Some("event"), Some(who), Some(label)) => {
                r.events.push_back((who.to_string(), label.to_string()))
            }
            (Some("status"), Some(s), None) => status = Some(s.parse().map_err(|_| bad())?),
            (Some(w), ..) if w.starts_with('%') => {}
            (None, ..) => {}
            _ => return Err(bad()),
        }
    }
    r.status = status.ok_or("the record has no `status` line: the run did not end")?;
    Ok(r)
}

/// The channel a task's R-SEND or R-RECV is about to use.
fn channel_of(s: &State, id: &streamlog_core::TaskId) -> Option<Name> {
    let task = s.tasks.get(id)?;
    let Proc::Act(Action::Send(k, ..) | Action::Recv(k, ..), _) = &task.proc else { return None };
    match k {
        Term::Name(n) | Term::End(n, _) => Some(n.clone()),
        _ => None,
    }
}

/// Rules whose step shows a label, as far as the replay needs to know before it takes one;
/// after every step the label itself is compared with the record.
fn visible(rule: Rule) -> bool {
    matches!(
        rule,
        Rule::Out
            | Rule::UnifyFail
            | Rule::OnceNo
            | Rule::AllFail
            | Rule::GpuFail
            | Rule::TabFail
            | Rule::WaitErr
            | Rule::SendGone
            | Rule::RecvEnd
    )
}

/// Replays the record on the reference machine. `Ok` with a summary if the run of the
/// parallel runtime is an execution of the reference machine; `Err` with the first step
/// at which it is not.
///
/// `input` reads the value of a recorded input `c?v` (the text `v`) at the program's types;
/// the command line passes the reader of `streamlog_syntax`.
pub fn replay(
    prog: &Program,
    text: &str,
    max_steps: usize,
    validating: bool,
    input: &dyn Fn(&str) -> Result<Term, String>,
) -> Result<String, String> {
    if let Some(feature) = prog.v013_feature() {
        return Err(format!("records of programs with {feature} (v0.13) are not made yet"));
    }
    let mut r = read(text)?;
    let machine = Machine::new(prog)?;
    let mut s = machine.initial();
    // The reference machine's names of the channels, paired with the runtime's numbers.
    let mut numbers: BTreeMap<Name, u32> = BTreeMap::new();
    let mut known: BTreeSet<Name> = s.mailboxes.keys().cloned().collect();
    let (mut steps, mut turn) = (0usize, 0usize);
    let expected = |r: &Record| -> String {
        let mut parts = Vec::new();
        if let Some((who, label)) = r.events.front() {
            parts.push(format!("the event {label} of task {who}"));
        }
        for (id, q) in &r.chans {
            if let Some((who, send)) = q.front() {
                parts.push(format!(
                    "a {} on channel {id} by task {who}",
                    if *send { "send" } else { "receive" }
                ));
            }
        }
        if parts.is_empty() { "nothing more".to_string() } else { parts.join("; ") }
    };
    loop {
        if let Some(outcome) = machine.halt(&s) {
            let shown = Label::Halt(outcome).to_string();
            let ok = match outcome {
                streamlog_core::Outcome::Completed => r.status <= 1,
                streamlog_core::Outcome::Deadlocked => r.status == 2 || r.status == 3,
            };
            if !ok || !r.events.is_empty() || r.chans.values().any(|q| !q.is_empty()) {
                return Err(format!(
                    "the reference machine halted with {shown} after {steps} steps; the record expects {} and status {}",
                    expected(&r),
                    r.status
                ));
            }
            return Ok(format!(
                "the run is an execution of the reference machine: {steps} steps, outcome {shown}"
            ));
        }
        let all = machine.enabled_all(&s);
        let n = all.len();
        let mut chosen: Option<(streamlog_core::TaskId, Rule, Option<Term>)> = None;
        // Local steps first, each task in turn, so that no task is left behind.
        for pass in 0..2 {
            for k in 0..n {
                let (id, e) = &all[(turn + k) % n];
                let who = id.to_string();
                let pick = match e {
                    Enabled::Step(rule @ (Rule::Send | Rule::Recv)) if pass == 1 => {
                        let c = channel_of(&s, id);
                        match c.as_ref().and_then(|c| numbers.get(c)) {
                            Some(number) => r
                                .chans
                                .get(number)
                                .and_then(|q| q.front())
                                .is_some_and(|(w, send)| *w == who && *send == (*rule == Rule::Send))
                                .then_some((*rule, None)),
                            None => None,
                        }
                    }
                    Enabled::Step(rule) if visible(*rule) => (pass == 1
                        && r.events.front().is_some_and(|(w, _)| *w == who))
                    .then_some((*rule, None)),
                    Enabled::Step(Rule::Send | Rule::Recv) => None,
                    Enabled::Step(rule) if pass == 0 => Some((*rule, None)),
                    Enabled::Input(c) if pass == 1 => match r.events.front() {
                        Some((w, label)) if *w == who => match label.strip_prefix(&format!("{c}?")) {
                            Some(v) => {
                                let v = input(v)
                                    .map_err(|d| format!("the input `{label}` of the record: {d}"))?;
                                Some((Rule::In, Some(v)))
                            }
                            None => None,
                        },
                        _ => None,
                    },
                    _ => None,
                };
                if let Some((rule, input)) = pick {
                    chosen = Some((id.clone(), rule, input));
                    turn = (turn + k + 1) % n.max(1);
                    break;
                }
            }
            if chosen.is_some() {
                break;
            }
        }
        let Some((id, rule, input)) = chosen else {
            // Waiting: the run ended at the end of its input (status 4) with nothing left.
            if r.status == 4 && r.events.is_empty() && r.chans.values().all(VecDeque::is_empty) {
                return Ok(format!(
                    "the run is an execution of the reference machine: {steps} steps, then waiting for input"
                ));
            }
            return Err(format!(
                "after {steps} steps the reference machine can take no step that the record allows; it expects {}",
                expected(&r)
            ));
        };
        let who = id.to_string();
        let channel = matches!(rule, Rule::Send | Rule::Recv).then(|| channel_of(&s, &id)).flatten();
        let fired = machine.step(&mut s, &id, input.as_ref())?;
        steps += 1;
        if steps > max_steps {
            return Err(format!("the replay took more than {max_steps} steps"));
        }
        match fired.rule {
            Rule::NewC => {
                let fresh: Vec<Name> = s.mailboxes.keys().filter(|c| !known.contains(*c)).cloned().collect();
                for c in fresh {
                    let number =
                        r.allocs.get_mut(&who).and_then(VecDeque::pop_front).ok_or_else(|| {
                            format!("task {who} allocates a channel the record does not have")
                        })?;
                    known.insert(c.clone());
                    numbers.insert(c, number);
                }
            }
            Rule::Send | Rule::Recv => {
                if let Some(number) = channel.and_then(|c| numbers.get(&c).copied()) {
                    r.chans.get_mut(&number).and_then(VecDeque::pop_front);
                }
            }
            _ => {}
        }
        if !matches!(fired.label, Label::Tau) {
            let label = fired.label.to_string();
            match r.events.pop_front() {
                Some((w, l)) if w == who && l == label => {}
                other => {
                    return Err(format!(
                        "step {steps}: task {who} shows {label} by {}, and the record has {}",
                        fired.rule,
                        other.map_or("no more events".to_string(), |(w, l)| format!("{l} of task {w}"))
                    ));
                }
            }
        }
        if validating {
            validate(&machine, &s)
                .map_err(|why| format!("configuration typing fails after step {steps}: {why}"))?;
        }
    }
}
