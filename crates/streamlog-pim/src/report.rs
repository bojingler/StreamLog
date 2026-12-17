//! Diagnostics of the implementation contract (specification §5): the deadlock report and
//! the description of a run that was ended from outside or stopped by a limit. They go to
//! a diagnostic channel; they are not part of any trace.

use crate::rt::{Remaining, Resource, Shared, lock};
use crate::task::Status;
use std::fmt::Write;
use streamlog_core::FutState;

/// How a channel or a future is called in a diagnostic: its written name and its number.
fn name(rt: &Shared, id: u32) -> String {
    match rt.resource(id) {
        Some(Resource::Fut(f)) => format!("{}#{}", f.base, f.id),
        Some(Resource::Chan(c)) => format!("{}#{}", c.base, c.id),
        None => format!("#{id}"),
    }
}

fn line(rt: &Shared, out: &mut String, task: &Remaining, all: &[Remaining]) {
    let at = rt.code.describe(task.node);
    match task.status {
        Status::WaitF(f) => {
            let phi = name(rt, f);
            let _ = writeln!(out, "  task {}: waitf({phi}) at {at}", task.id);
            let state = match rt.future(f).map(|fut| lock(&fut.inner).state.clone()) {
                Some(FutState::None) => "unresolved",
                Some(_) => "resolved",
                None => "not allocated",
            };
            match all.iter().find(|t| t.owned.contains(&f)) {
                Some(o) if o.id == task.id => {
                    let _ = writeln!(out, "    `{phi}` is {state}; this task itself owns `{phi}!`");
                }
                Some(o) => {
                    let _ = writeln!(out, "    `{phi}` is {state}; task {} owns `{phi}!`", o.id);
                }
                None => {
                    let _ = writeln!(out, "    `{phi}` is {state}; no task owns `{phi}!`");
                }
            }
        }
        Status::WaitC(c) | Status::Blk(c) => {
            let kind = if matches!(task.status, Status::WaitC(_)) { "waitc" } else { "blk" };
            let ch = name(rt, c);
            let _ = writeln!(out, "  task {}: {kind}({ch}) at {at}", task.id);
            if let Some(chan) = rt.channel(c) {
                let held = lock(&chan.inner).queue.len();
                let _ = writeln!(out, "    the mailbox of `{ch}` holds {held} of {} messages", chan.capacity);
            }
        }
        Status::Parked(ix) => {
            let c = &rt.code.ext[ix as usize].0;
            let _ = writeln!(out, "  task {}: receiving on the environment channel `{c}`, at {at}", task.id);
        }
        Status::Run => {
            let _ = writeln!(out, "  task {}: runnable, at {at}", task.id);
        }
    }
}

/// The deadlock diagnostic: every task that remains and the resource it is blocked on;
/// for a future, the task that owns its write capability; for a channel, the occupancy
/// and capacity of its mailbox; and a cycle of tasks waiting on one another through
/// futures, if there is one.
pub fn deadlock_report(rt: &Shared) -> String {
    let tasks = rt.remaining();
    let mut out = String::new();
    let n = tasks.len();
    let _ = writeln!(
        out,
        "deadlock: {n} task{} remain{}, and none can move",
        if n == 1 { "" } else { "s" },
        if n == 1 { "s" } else { "" }
    );
    for task in &tasks {
        line(rt, &mut out, task, &tasks);
    }
    // A cycle through futures: each task waits on a future that the next one owns.
    let owner = |f: u32| tasks.iter().find(|t| t.owned.contains(&f));
    for start in &tasks {
        let mut path = vec![start.id.clone()];
        let mut current = start;
        while let Status::WaitF(f) = current.status {
            let Some(next) = owner(f) else { break };
            if next.id == start.id {
                let names: Vec<String> =
                    path.iter().chain(std::iter::once(&start.id)).map(ToString::to_string).collect();
                let _ = writeln!(out, "  cycle: task {}", names.join(" → task "));
                return out;
            }
            if path.contains(&next.id) {
                break;
            }
            path.push(next.id.clone());
            current = next;
        }
    }
    out
}

/// The diagnostic of a run that did not halt: it was ended from outside (X4) or stopped by
/// a resource limit (X5). It says whether the state was quiescent at that moment, on which
/// environment channels tasks were receiving, and whether an `err` label had been emitted.
/// Call it after the workers have stopped.
pub fn interruption_report(rt: &Shared) -> String {
    let census = rt.census();
    let mut receiving: Vec<String> = rt
        .remaining()
        .iter()
        .filter_map(|t| match t.status {
            Status::Parked(ix) => Some(rt.code.ext[ix as usize].0.to_string()),
            _ => None,
        })
        .collect();
    receiving.sort();
    receiving.dedup();
    let state = if census.active == 0 && census.parked > 0 {
        format!(
            "the run was waiting: the state was quiescent, with tasks receiving on {}",
            receiving.join(", ")
        )
    } else {
        "the run was still running: the state was not quiescent".to_string()
    };
    let errors =
        if census.errors { "an `err` label had been emitted" } else { "no `err` label had been emitted" };
    format!("{state}; {errors}; {} task(s) remained\n", census.live)
}

/// Every task that exists and where it stands, for the diagnostic of a resource stop.
pub fn task_list(rt: &Shared) -> String {
    let tasks = rt.remaining();
    let mut out = String::new();
    for task in &tasks {
        line(rt, &mut out, task, &tasks);
    }
    out
}
