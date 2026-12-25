//! Reclaiming futures and channels that nothing can reach (W5; `plans/0.4-w5-memory.md`).
//!
//! A run allocates a future at every `ν` of a future and a channel at every `ν` of a
//! channel, and before this collection kept every one of them: a loop that makes one of
//! each per round reached the memory limit of 8 GiB in about 25 seconds. A collection
//! frees what no task, mailbox or future can reach any more.
//!
//! **When.** The table of resources asks for a collection when its live count has doubled
//! since the last one, and has grown by at least `Config::collect` (`Shared::register`).
//! Then no worker takes new work, every worker ends its turn at its next safe point (a
//! task or a job of an or-parallel search goes back to the run queue), and the worker that
//! ends the last turn collects (`Shared::next_work`). Between collections nothing is paid.
//!
//! **What is marked.** `reach(S)` of §3.1, from above: the names in every task (all cells of
//! its store, not only the live slots; its answers so far, its input, the answer delivered
//! to it, the tuples of its sub-searches, the futures it owns, the futures of its groups,
//! and the record of its or-parallel search with the stores of its parts), the parts of
//! searches on the list of jobs, the prefix futures the host may inspect, and from every
//! marked channel the messages in its queue, from every marked future its value. A channel
//! whose queue holds a message with capabilities is kept as it is: settling, not the
//! collection, empties an abandoned queue and poisons its capabilities with `dropped`.
//! Marking more than `reach(S)` keeps a resource longer; it never frees one too early.
//!
//! **Every task is seen, or nothing is freed.** At a collection the tasks are on the run
//! queue, in the wait queues of futures and channels, parked at a receive on an `Ext`
//! channel, or staged with the batcher. Two other threads move tasks meanwhile: the host
//! (an input) and the batcher's timer (an answer). A task is briefly in neither place.
//! The count of tasks that exist does not change while no worker runs, so the collection
//! counts the distinct tasks it saw: if one is missing, it frees nothing and is wanted
//! again later.
//!
//! **Numbers.** A freed number goes to the free list of the table and is given to the next
//! allocation. Nothing holds it any more, so nothing can confuse the two resources. The
//! holder books of programs with ends forget everything about it (`holders::Books::forget`).

use crate::store::{Content, Store};
use crate::task::Task;
use streamlog_core::{Name, Term};

/// The resources found reachable so far, and those whose contents are still to be visited.
pub struct Marks {
    marked: Vec<bool>,
    todo: Vec<u32>,
}

impl Marks {
    /// Marks for a table of `slots` numbers.
    pub fn new(slots: usize) -> Marks {
        Marks { marked: vec![false; slots], todo: Vec::new() }
    }

    pub fn is_marked(&self, id: u32) -> bool {
        self.marked.get(id as usize).copied().unwrap_or(false)
    }

    /// The resource `id` is reachable.
    pub fn id(&mut self, id: u32) {
        if let Some(m) = self.marked.get_mut(id as usize) {
            if !*m {
                *m = true;
                self.todo.push(id);
            }
        }
    }

    /// The next marked resource whose contents are still to be visited.
    pub fn next_to_visit(&mut self) -> Option<u32> {
        self.todo.pop()
    }

    /// The names in a term.
    pub fn term(&mut self, t: &Term) {
        t.each_name(|u| {
            if let Term::Name(Name::Alloc(_, _, id)) | Term::End(Name::Alloc(_, _, id), _) = u {
                self.id(*id);
            }
        });
    }

    /// The names in every cell of a store.
    pub fn store(&mut self, store: &Store) {
        for cell in &store.cells {
            match cell.see() {
                Content::Val(place) => self.term(&store.vals[place as usize]),
                Content::Cap(f) => self.id(f),
                // A term of the code is closed: it holds no allocated name.
                Content::Unbound
                | Content::Ref(_)
                | Content::Code(..)
                | Content::Ground(..)
                | Content::Int(_) => {}
            }
        }
    }

    /// Everything a task holds.
    pub fn task(&mut self, task: &Task) {
        self.store(&task.store);
        for t in &task.answers {
            self.term(t);
        }
        if let Some(t) = &task.input {
            self.term(t);
        }
        if let Some(answer) = &task.delivered {
            for i in 0..answer.len() {
                for w in 0..answer.width(i) {
                    self.term(&answer.constant(i, w));
                }
            }
        }
        for f in &task.owned {
            self.id(*f);
        }
        if let Some(search) = &task.search {
            search.for_each_term(|t| self.term(t));
        }
        let mut group = task.group.as_ref();
        while let Some(g) = group {
            self.id(g.future);
            group = g.parent.as_ref();
        }
        if let Some(record) = &task.record {
            record.visit(self);
        }
    }
}
