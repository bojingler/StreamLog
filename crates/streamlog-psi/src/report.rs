//! Diagnostics of the implementation contract (specification §5): the deadlock report and
//! the description of a run that was ended from outside. They go to a diagnostic channel;
//! they are not part of any trace.

use crate::machine::{Enabled, Machine, State, Status};
use std::fmt::Write;
use streamlog_core::{FutState, Name, TaskId};

fn shortened(text: String) -> String {
    const LIMIT: usize = 96;
    if text.chars().count() <= LIMIT {
        text
    } else {
        let head: String = text.chars().take(LIMIT).collect();
        format!("{head} …")
    }
}

/// The task that holds the write capability of `f`, if any.
fn owner(s: &State, f: &Name) -> Option<TaskId> {
    s.tasks.iter().find(|(_, task)| task.proc.fwc().contains(f)).map(|(id, _)| id.clone())
}

/// The deadlock diagnostic: every task that remains and the resource it is blocked on;
/// for a future, the task that owns its write capability; for a channel, the occupancy
/// and capacity of its mailbox; and a cycle of tasks waiting on one another through
/// futures, if there is one.
pub fn deadlock_report(s: &State) -> String {
    let mut out = String::new();
    let n = s.tasks.len();
    let _ = writeln!(
        out,
        "deadlock: {n} task{} remain{}, and none can move",
        if n == 1 { "" } else { "s" },
        if n == 1 { "s" } else { "" }
    );
    for (id, task) in &s.tasks {
        let at = shortened(task.proc.to_string());
        match &task.status {
            Status::WaitF(f) => {
                let _ = writeln!(out, "  task {id}: waitf({f}) at `{at}`");
                let state = match s.futures.get(f) {
                    Some(FutState::None) => "unresolved",
                    Some(_) => "resolved",
                    None => "not allocated",
                };
                match owner(s, f) {
                    Some(o) if &o == id => {
                        let _ = writeln!(out, "    `{f}` is {state}; this task itself owns `{f}!`");
                    }
                    Some(o) => {
                        let _ = writeln!(out, "    `{f}` is {state}; task {o} owns `{f}!`");
                    }
                    None => {
                        let _ = writeln!(out, "    `{f}` is {state}; no task owns `{f}!`");
                    }
                }
            }
            Status::WaitC(c) | Status::Blk(c) => {
                let kind = if matches!(task.status, Status::WaitC(_)) { "waitc" } else { "blk" };
                let _ = writeln!(out, "  task {id}: {kind}({c}) at `{at}`");
                if let Some(m) = s.mailboxes.get(c) {
                    let _ = writeln!(
                        out,
                        "    the mailbox of `{c}` holds {} of {} messages",
                        m.queue.len(),
                        m.capacity
                    );
                }
            }
            other => {
                let _ = writeln!(out, "  task {id}: {other:?} at `{at}`");
            }
        }
    }
    // A cycle through futures: each task waits on a future that the next one owns.
    for start in s.tasks.keys() {
        let mut path = vec![start.clone()];
        let mut current = start.clone();
        while let Some(Status::WaitF(f)) = s.tasks.get(&current).map(|t| &t.status) {
            let Some(next) = owner(s, f) else { break };
            if &next == start {
                let names: Vec<String> =
                    path.iter().chain(std::iter::once(start)).map(ToString::to_string).collect();
                let _ = writeln!(out, "  cycle: task {}", names.join(" → task "));
                return out;
            }
            if path.contains(&next) {
                break;
            }
            path.push(next.clone());
            current = next;
        }
    }
    out
}

/// The diagnostic of a run that is ended from outside (X4): whether the state was
/// quiescent at that moment, and on which environment channels tasks were receiving.
pub fn interruption_report(machine: &Machine<'_>, s: &State, errors: bool) -> String {
    let receiving: Vec<String> = machine
        .enabled_all(s)
        .into_iter()
        .filter_map(|(_, e)| match e {
            Enabled::Input(c) => Some(c.to_string()),
            _ => None,
        })
        .collect();
    let state = if machine.is_quiescent(s) {
        format!(
            "the run was waiting: the state was quiescent, with tasks receiving on {}",
            receiving.join(", ")
        )
    } else {
        "the run was still running: the state was not quiescent".to_string()
    };
    let errors = if errors { "an `err` label had been emitted" } else { "no `err` label had been emitted" };
    format!("{state}; {errors}; {} task(s) remained\n", s.tasks.len())
}
