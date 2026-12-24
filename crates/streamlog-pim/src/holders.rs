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
//! before its next one. After an internal step nobody can tell: any chain from it to another
//! task passes through a later step of the same task, so an execution of the reference machine
//! can take the dropping step just when it is booked. A step that itself reaches another task
//! books its losses before the other can act: a send and a receive in their critical sections,
//! R-SPAWN, R-GROUP and R-PAR before the new task can run, and R-ERROR in one with the label
//! that shows it, before anyone is woken. (Before 0.3.42 the last two were late: a send could go
//! through on a channel that nobody could read any more. `crate::model` checks the orders.)
//!
//! **Exact where it shows.** A send on `c⁺` that finds room decides abandonment from the
//! books at that moment (`plans/0.4-w6-slice3-pim.md`, *The question of exactness*); so does
//! a receive on `c⁻` that finds the queue empty, for closing.
//!
//! **The books log (C39).** A recorded run (`Config::recording`) also keeps, under the same
//! lock, the order of every loss and of every decision read from the books: the replay on
//! the reference machine takes each dropping step at its entry and each decision at its own
//! (`plans/0.4-w4-tools.md`, *C39*). A send books its losses in its own critical section, as
//! a receive does, so the log never shows a decision that read a name as held after the
//! send that dropped it had put its message where another task could take it.
//!
//! Only runs of programs that use ends or capabilities in messages keep books
//! (`Program::v013_channel_feature`): a channel used through its one name is never closed
//! while a task waits on it and never abandoned while one sends on it, and dropping the
//! queue of such a channel cannot be observed.

use crate::path::Path;
use crate::sync::Mutex;
use std::collections::{BTreeSet, HashMap, HashSet};
use streamlog_core::{Name, Pole, TaskId, Term};

/// A name as it occurs: a channel or future by its number, or an end of a channel.
pub type Occ = (u32, Option<Pole>);

/// The allocated names in a value, ends with their pole.
pub fn names_in(t: &Term, out: &mut BTreeSet<Occ>) {
    t.each_name(|u| match u {
        Term::Name(Name::Alloc(_, _, id)) => {
            out.insert((*id, None));
        }
        Term::End(Name::Alloc(_, _, id), p) => {
            out.insert((*id, Some(*p)));
        }
        _ => {}
    });
}

/// An entry of the books log of a recorded run (C39).
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Entry {
    /// The task no longer holds these occurrences (booked after its step, or at removal).
    Drop(TaskId, Vec<Occ>),
    /// A send on an end found the channel not abandoned (R-SEND or R-SEND-BLK).
    Held(TaskId, u32),
    /// A send on an end found the channel abandoned (R-SEND-GONE).
    Gone(TaskId, u32),
    /// A receive or `on` on an end found the queue empty and the channel closed (R-RECV-END,
    /// R-ON-END, R-ON-ERR). A receive that suspends is not an entry.
    End(TaskId, u32),
}

/// An occurrence as a record writes it: `12`, `12+` (the send end), `12-` (the receive end).
pub fn occ_text((n, pole): &Occ) -> String {
    match pole {
        None => n.to_string(),
        Some(Pole::Send) => format!("{n}+"),
        Some(Pole::Recv) => format!("{n}-"),
    }
}

impl std::fmt::Display for Entry {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            Entry::Drop(who, occs) => {
                write!(f, "drop {who}")?;
                for o in occs {
                    write!(f, " {}", occ_text(o))?;
                }
                Ok(())
            }
            Entry::Held(who, c) => write!(f, "held {who} {c}"),
            Entry::Gone(who, c) => write!(f, "gone {who} {c}"),
            Entry::End(who, c) => write!(f, "end {who} {c}"),
        }
    }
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
    /// The books log, in a recorded run (C39).
    pub log: Option<Vec<Entry>>,
}

impl Books {
    /// Everything about the resources collected (`collect`): their numbers go to new
    /// resources, which must start with no holder, no message, no value and no decision.
    pub fn forget(&mut self, ids: &HashSet<u32>) {
        self.queues.retain(|c, _| !ids.contains(c));
        self.futures.retain(|f, _| !ids.contains(f));
        self.closed.retain(|c| !ids.contains(c));
        self.abandoned.retain(|c| !ids.contains(c));
        self.held.retain(|(n, _), _| !ids.contains(n));
        for held in self.tasks.values_mut() {
            held.retain(|(n, _)| !ids.contains(n));
        }
    }

    /// The names a task holds now. Returns whether it holds fewer than before.
    pub fn set_task(&mut self, task: u64, who: &Path, now: BTreeSet<Occ>) -> bool {
        let before = self.tasks.remove(&task).unwrap_or_default();
        for occ in now.difference(&before) {
            *self.held.entry(*occ).or_insert(0) += 1;
        }
        let mut lost = false;
        for occ in before.difference(&now) {
            lost = true;
            if let Some(log) = &mut self.log {
                match log.last_mut() {
                    Some(Entry::Drop(w, occs))
                        if *w == who.id() && !occs.is_empty() && occs.last() < Some(occ) =>
                    {
                        occs.push(*occ)
                    }
                    _ => log.push(Entry::Drop(who.id(), vec![*occ])),
                }
            }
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
    pub fn remove_task(&mut self, task: u64, who: &Path) -> bool {
        self.set_task(task, who, BTreeSet::new())
    }

    /// Decision (a) of C39: a send on the end `c⁺` reads whether the channel is abandoned.
    pub fn decide_send(&mut self, who: &Path, c: u32) -> bool {
        let gone = self.abandoned(c);
        if let Some(log) = &mut self.log {
            log.push(if gone { Entry::Gone(who.id(), c) } else { Entry::Held(who.id(), c) });
        }
        gone
    }

    /// Decision (b) of C39: a receive or `on` on the end `c⁻` that finds the queue empty
    /// reads whether the channel is closed.
    pub fn decide_receive(&mut self, who: &Path, c: u32) -> bool {
        let closed = self.closed(c);
        if closed {
            if let Some(log) = &mut self.log {
                log.push(Entry::End(who.id(), c));
            }
        }
        closed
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

impl Registry {
    /// Books for a run; with the books log if the run is recorded.
    pub fn new(recording: bool) -> Registry {
        Registry { books: Mutex::new(Books { log: recording.then(Vec::new), ..Books::default() }) }
    }
}
