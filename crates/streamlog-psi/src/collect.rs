//! What a state of the reference machine need not hold any longer.
//!
//! The specification never deallocates: every channel and future a run ever made stays in
//! `Φ`, `M` and `Δ` (§3.1), and a task keeps the types of all variables it ever opened (§4.1).
//! A machine that takes one step after another can live with that. The replay
//! (`crate::replay`) copies states, compares them and types each of them, so there a store
//! that only grows makes every step dearer than the one before.
//!
//! [`collect`] drops what no rule can read any more, and keeps the state typed. No
//! transition, no label and no outcome changes, and neither does what the rules ask of the
//! whole store:
//!
//! - **A mailbox** goes if neither the channel nor an end of it is in `reach(S)` and its queue
//!   is empty (settling has emptied it, §3.1). Only a task that holds `c`, `c⁺` or `c⁻` has a
//!   rule that reads `M(c)`, and a name that is out of reach stays so (Lemma 11).
//! - **A future** goes if it is resolved, not in `reach(S)`, and **its value names nothing
//!   that is in `reach(S)`**. The last condition is no caution: a channel is *plainly*
//!   abandoned only if its receive end occurs nowhere in the state, a future that nobody
//!   reaches included (§3.3, v0.13.2), and where it is not, a send that finds room may still go
//!   through. A name out of reach is never sent on again, so what an unreachable value says of
//!   it does not matter.
//! - Whatever the value of a future that stays names stays too, so that it can be typed.
//! - **An unresolved future stays**, reached or not: the group that is to resolve it may be all
//!   that holds it. Any other out of reach has no owner, which the invariant of ownership
//!   (§4.1) excludes and the validator is to see.
//! - **The type of a variable** goes once the variable is not free in the task's process.
//!
//! What goes at one state would go at every later one, so the result does not depend on when
//! a state was collected before: equal states stay equal (`tests/replay.rs` holds both
//! statements on generated programs, step by step).

use crate::machine::{State, reach};
use std::collections::BTreeSet;
use streamlog_core::{FutState, Name};

/// How much [`collect`] looks at: the channels, the futures and the recorded types.
pub fn store_size(s: &State) -> usize {
    s.mailboxes.len() + s.futures.len() + s.tasks.values().map(|t| t.var_types.len()).sum::<usize>()
}

/// Drops from the state what nothing can read again (see the module), and returns the
/// channels that went.
pub fn collect(s: &mut State) -> Vec<Name> {
    let reached: BTreeSet<Name> = reach(s).into_iter().map(|(n, _)| n).collect();
    let mut todo: Vec<Name> = reached.iter().cloned().collect();
    let mut names = BTreeSet::new();
    for (f, state) in s.futures.iter().filter(|(f, _)| !reached.contains(*f)) {
        let stays = match state {
            FutState::None => true,
            FutState::Some(v) => {
                names.clear();
                v.collect_names(&mut names);
                !names.is_disjoint(&reached)
            }
            FutState::Err(_) => false,
        };
        if stays {
            todo.push(f.clone());
        }
    }
    todo.extend(s.mailboxes.iter().filter(|(_, m)| !m.queue.is_empty()).map(|(c, _)| c.clone()));
    // With everything that what stays names.
    let mut stay = BTreeSet::new();
    while let Some(n) = todo.pop() {
        if stay.contains(&n) {
            continue;
        }
        names.clear();
        if let Some(FutState::Some(v)) = s.futures.get(&n) {
            v.collect_names(&mut names);
        }
        for m in s.mailboxes.get(&n).into_iter().flat_map(|m| &m.queue) {
            m.value.collect_names(&mut names);
            names.extend(m.caps.iter().cloned());
        }
        todo.extend(names.iter().filter(|m| !stay.contains(*m)).cloned());
        stay.insert(n);
    }
    let gone = s.mailboxes.keys().filter(|c| !stay.contains(*c)).cloned().collect();
    s.mailboxes.retain(|c, _| stay.contains(c));
    s.futures.retain(|f, _| stay.contains(f));
    s.world.retain(|n, _| n.is_ext() || stay.contains(n));
    for task in s.tasks.values_mut().filter(|t| !t.var_types.is_empty()) {
        let free = task.proc.free_vars();
        task.var_types.retain(|x, _| free.contains(x));
    }
    gone
}
