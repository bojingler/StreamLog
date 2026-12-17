//! Who holds which names: the books from which the runtime decides whether a channel is
//! closed or abandoned (specification v0.13, §3.1; §5 *Closing and abandonment*).
//!
//! `reach(S)` is defined by the names in the processes of the tasks, the values of the
//! futures they reach, and the messages of the channels they can receive from. The books
//! mirror that graph: for every task the names its process holds (`Task::holdings`, from
//! the live slots of its frames), for every mailbox the names in its messages, for every
//! resolved future the names in its value. One lock guards them, innermost in the lock order
//! (after any resource), so a decision reads a consistent graph without stopping the world.
//!
//! **Never early.** A name that moves from a store to a task (a receive) is booked for the
//! task in the same critical section in which it leaves the queue, and a task that creates
//! another books the new task before it runs. So the books never show a name unreachable
//! while §3.1 counts it reachable, and no channel is closed or abandoned earlier than §3.1
//! says.
//!
//! **Late by internal steps only.** A task books what it no longer holds after its step and
//! before its next one (and before it leaves the worker). Any chain from that step to another
//! task passes through a later step of the same task, so an execution of the reference
//! machine can always take the dropping step before what the other tasks did meanwhile.
//!
//! **Exact where it shows.** A send on `c⁺` that finds room decides abandonment from the
//! books at that moment (`plans/0.4-w6-slice3-pim.md`, *The question of exactness*); so does
//! a receive on `c⁻` that finds the queue empty, for closing.
//!
//! Only runs of programs that use ends or capabilities in messages keep books
//! (`Program::v013_channel_feature`): a channel used through its one name is never closed
//! while a task waits on it and never abandoned while one sends on it, and dropping the
//! queue of such a channel cannot be observed.

use crate::sync::Mutex;
use std::collections::{BTreeSet, HashMap, HashSet};
use streamlog_core::{Name, Pole, Term};

/// A name as it occurs: a channel or future by its number, or an end of a channel.
pub type Occ = (u32, Option<Pole>);

/// The allocated names in a value, ends with their pole.
pub fn names_in(t: &Term, out: &mut BTreeSet<Occ>) {
    t.any_subterm(true, |u| {
        match u {
            Term::Name(Name::Alloc(_, _, id)) => {
                out.insert((*id, None));
            }
            Term::End(Name::Alloc(_, _, id), p) => {
                out.insert((*id, Some(*p)));
            }
            _ => {}
        }
        false
    });
}

#[derive(Default)]
pub struct Books {
    tasks: HashMap<u64, BTreeSet<Occ>>,
    queues: HashMap<u32, BTreeSet<Occ>>,
    futures: HashMap<u32, BTreeSet<Occ>>,
    /// How many tasks hold each name.
    held: HashMap<Occ, usize>,
    /// Channels found closed or abandoned: both are stable (Lemma 11).
    closed: HashSet<u32>,
    abandoned: HashSet<u32>,
}

impl Books {
    /// The names a task holds now. Returns whether it holds fewer than before.
    pub fn set_task(&mut self, task: u64, now: BTreeSet<Occ>) -> bool {
        let before = self.tasks.remove(&task).unwrap_or_default();
        for occ in now.difference(&before) {
            *self.held.entry(*occ).or_insert(0) += 1;
        }
        let mut lost = false;
        for occ in before.difference(&now) {
            lost = true;
            if let Some(n) = self.held.get_mut(occ) {
                *n -= 1;
                if *n == 0 {
                    self.held.remove(occ);
                }
            }
        }
        if !now.is_empty() {
            self.tasks.insert(task, now);
        }
        lost
    }

    /// The task has gone: it holds nothing any more.
    pub fn remove_task(&mut self, task: u64) -> bool {
        self.set_task(task, BTreeSet::new())
    }

    /// The names in the messages of a mailbox. Returns whether it holds a name it held no
    /// longer.
    pub fn set_queue(&mut self, chan: u32, names: BTreeSet<Occ>) -> bool {
        let before =
            if names.is_empty() { self.queues.remove(&chan) } else { self.queues.insert(chan, names) };
        match (before, self.queues.get(&chan)) {
            (None, _) => false,
            (Some(before), None) => !before.is_empty(),
            (Some(before), Some(now)) => before.iter().any(|o| !now.contains(o)),
        }
    }

    /// The names in the value of a resolved future.
    pub fn set_future(&mut self, fut: u32, names: BTreeSet<Occ>) {
        if !names.is_empty() {
            self.futures.insert(fut, names);
        }
    }

    /// `reach(S)` (§3.1): from the names the tasks hold, through the values of the futures
    /// reached and the messages of the channels reached as `c` or `c⁻`.
    fn reach(&self) -> HashSet<Occ> {
        let mut seen: HashSet<Occ> = HashSet::new();
        let mut todo: Vec<Occ> = self.held.keys().copied().collect();
        while let Some(occ) = todo.pop() {
            if !seen.insert(occ) {
                continue;
            }
            let (n, pole) = occ;
            if pole.is_none() {
                if let Some(names) = self.futures.get(&n) {
                    todo.extend(names.iter().filter(|o| !seen.contains(o)));
                }
            }
            if pole != Some(Pole::Send) {
                if let Some(names) = self.queues.get(&n) {
                    todo.extend(names.iter().filter(|o| !seen.contains(o)));
                }
            }
        }
        seen
    }

    /// Whether the channel is closed: neither `c` nor `c⁺` is reachable.
    pub fn closed(&mut self, c: u32) -> bool {
        if self.closed.contains(&c) {
            return true;
        }
        if self.held.contains_key(&(c, None)) || self.held.contains_key(&(c, Some(Pole::Send))) {
            return false;
        }
        let reach = self.reach();
        let closed = !reach.contains(&(c, None)) && !reach.contains(&(c, Some(Pole::Send)));
        if closed {
            self.closed.insert(c);
        }
        closed
    }

    /// Whether the channel is abandoned: neither `c` nor `c⁻` is reachable.
    pub fn abandoned(&mut self, c: u32) -> bool {
        if self.abandoned.contains(&c) {
            return true;
        }
        if self.held.contains_key(&(c, None)) || self.held.contains_key(&(c, Some(Pole::Recv))) {
            return false;
        }
        let reach = self.reach();
        let abandoned = !reach.contains(&(c, None)) && !reach.contains(&(c, Some(Pole::Recv)));
        if abandoned {
            self.abandoned.insert(c);
        }
        abandoned
    }
}

/// The books of a run that keeps them.
#[derive(Default)]
pub struct Registry {
    pub books: Mutex<Books>,
}
