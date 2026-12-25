//! The run queues of the workers.
//!
//! Every worker has a queue of its own, a *lane*, so that workers that all have work do not
//! meet at one lock. The tasks that its turns make runnable (spawned, or woken by a message or
//! a value) go into it, and the worker takes the newest one next. What other threads make
//! runnable (an input, an answer of a device) goes to the shared queue of [`crate::rt`],
//! first-in first-out, which also keeps the jobs of or-parallel searches and what is needed
//! to sleep, to pause and to collect.
//!
//! **Why the newest.** What it works on is still in the worker's cache, and a tree of tasks is
//! worked off branch by branch: with the oldest first, all the tasks of one level existed at the
//! same time, for a million leaves two million tasks. A worker without work takes the
//! *older* half of another one's tasks: they have most work before them, and the other worker
//! needs them last.
//!
//! **Fairness** (§5, F2: every runnable task is eventually scheduled). The newest first alone
//! would never return to the first task. So a worker takes the oldest of its tasks every
//! [`OLDEST`] turns, and since only finitely many are older than a given one, that one is
//! reached. A task whose turn ended because it had used up its quantum does not count as new:
//! those wait in a first-in first-out queue, which is served when there is no new task and every
//! [`SPENT`] turns anyway. And every worker serves another queue first now and then
//! ([`elsewhere`]): the shared one often, and those of the others seldom, so that the tasks of a
//! worker that is held up in a long step are reached although no other runs out of work.
//!
//! **Waking.** A worker that finds nothing sleeps (`Shared::next_work`). One that queues a
//! task calls a sleeper, but not at once if it is the only task in its lane: most often the
//! task that sent the message or the value is about to wait, and its worker takes the new one
//! itself, sooner than a thread wakes up. The worker calls after a few more transitions,
//! or before one that may take long or may itself wait ([`overdue`]).

use crate::code::NodeId;
use crate::engine::Lists;
use crate::rt::lock;
use crate::store;
use crate::sync::{AtomicU64, Latch, Ordering};
use crate::task::Task;
use std::cell::{Cell, RefCell};
use std::collections::VecDeque;
use streamlog_core::Term;

/// The tasks in a worker's queue, each part from the oldest to the newest.
#[derive(Default)]
pub struct Tasks {
    /// Those that were spawned or woken.
    new: VecDeque<Box<Task>>,
    /// Those that used up their quantum.
    spent: VecDeque<Box<Task>>,
}

/// Which task of its queue a worker takes at a turn; another one if there is none of these.
#[derive(Clone, Copy)]
enum Pick {
    Newest,
    Oldest,
    Spent,
}

impl Tasks {
    fn len(&self) -> usize {
        self.new.len() + self.spent.len()
    }

    pub fn iter(&self) -> impl Iterator<Item = &Task> {
        self.new.iter().chain(&self.spent).map(|task| &**task)
    }

    fn take(&mut self, pick: Pick) -> Option<Box<Task>> {
        match pick {
            Pick::Newest => self.new.pop_back().or_else(|| self.spent.pop_front()),
            Pick::Oldest => self.new.pop_front().or_else(|| self.spent.pop_front()),
            Pick::Spent => self.spent.pop_front().or_else(|| self.new.pop_back()),
        }
    }
}

/// A worker's queue. On a cache line of its own, since each is written by another worker.
#[repr(align(128))]
pub struct Lane {
    tasks: Latch<Tasks>,
    /// The number of tasks: written under the lock, read without it.
    len: AtomicU64,
}

impl Lane {
    pub fn new() -> Lane {
        Lane { tasks: Latch::new(Tasks::default()), len: AtomicU64::new(0) }
    }

    pub fn is_empty(&self) -> bool {
        self.len.load(Ordering::SeqCst) == 0
    }

    /// Puts in a task that was spawned or woken; how many tasks there are now.
    pub fn push(&self, task: Box<Task>) -> usize {
        self.with(|tasks| {
            tasks.new.push_back(task);
            tasks.len()
        })
    }

    /// Puts in a task that has used up its quantum.
    pub fn push_spent(&self, task: Box<Task>) {
        self.with(|tasks| tasks.spent.push_back(task));
    }

    /// The task that the worker takes at this turn from its own queue.
    pub fn next(&self) -> Option<Box<Task>> {
        self.take(pick())
    }

    /// The oldest task, for another worker.
    pub fn oldest(&self) -> Option<Box<Task>> {
        self.take(Pick::Oldest)
    }

    fn take(&self, pick: Pick) -> Option<Box<Task>> {
        if self.is_empty() { None } else { self.with(|tasks| tasks.take(pick)) }
    }

    /// Puts in `task`, which has used up its quantum, and takes the next one, which is `task` if
    /// there is no other; and whether tasks are left.
    pub fn exchange(&self, task: Box<Task>) -> (Option<Box<Task>>, bool) {
        self.with(|tasks| {
            tasks.spent.push_back(task);
            (tasks.take(pick()), tasks.len() > 0)
        })
    }

    /// The older half of the tasks for another worker, at least one if there is any, and at most
    /// `most` of each kind.
    pub fn half(&self, most: usize) -> Tasks {
        if self.is_empty() {
            return Tasks::default();
        }
        let half =
            |tasks: &mut VecDeque<Box<Task>>| tasks.drain(..tasks.len().div_ceil(2).min(most)).collect();
        self.with(|tasks| Tasks { new: half(&mut tasks.new), spent: half(&mut tasks.spent) })
    }

    /// Puts in what was taken from another worker, and takes the first to run.
    pub fn next_of(&self, mut more: Tasks) -> Option<Box<Task>> {
        let next = more.take(Pick::Oldest)?;
        if more.len() > 0 {
            self.with(|tasks| {
                tasks.new.append(&mut more.new);
                tasks.spent.append(&mut more.spent);
            });
        }
        Some(next)
    }

    /// Something done with the tasks under the lock.
    pub fn with<T>(&self, f: impl FnOnce(&mut Tasks) -> T) -> T {
        let mut tasks = lock(&self.tasks);
        let result = f(&mut tasks);
        self.len.store(tasks.len() as u64, Ordering::SeqCst);
        result
    }
}

/// What a thread knows of itself.
struct Here {
    /// The number of its lane, if it is a worker.
    lane: Cell<Option<usize>>,
    /// It is in a turn of a task.
    turn: Cell<bool>,
    /// The transitions it may still take before it calls a sleeper for the task that it has
    /// queued; 0 when no call is due.
    grace: Cell<u32>,
    /// The turns it has taken work for, to serve another queue now and then.
    ticks: Cell<usize>,
    /// The numbers it may still give to tasks: the next one, and the end of its block.
    ids: Cell<(u64, u64)>,
    /// How many tasks it has counted too many in the census, of those that exist and of the
    /// active ones ([`Credit`]).
    credit: [Cell<u64>; 2],
}

/// The two counts of the census that change with every task.
///
/// If every worker wrote them for each task that comes, waits or goes, they would wait for each
/// other's cache lines most of the time. So a worker counts some tasks in advance and keeps
/// that credit, from which it takes and to which it gives. A count is thus never too low, and
/// it is exact once the workers have settled (`Shared::settle`), which each does before it
/// looks for work in a place where it may have to wait.
#[derive(Clone, Copy)]
pub enum Credit {
    Live,
    Active,
}

/// The credit of the calling thread, changed by `change`, which also gives the result.
pub fn credit<T>(of: Credit, change: impl FnOnce(u64) -> (u64, T)) -> T {
    HERE.with(|here| {
        let cell = &here.credit[of as usize];
        let (now, result) = change(cell.get());
        cell.set(now);
        result
    })
}

/// How many numbers for tasks a worker takes at a time.
const IDS: u64 = 64;

/// A number for a task: of the worker's block, or from `take`, which gives the first of so many
/// new ones.
pub fn number(take: impl FnOnce(u64) -> u64) -> u64 {
    HERE.with(|here| {
        if here.lane.get().is_none() {
            return take(1);
        }
        let (mut next, mut end) = here.ids.get();
        if next == end {
            next = take(IDS);
            end = next + IDS;
        }
        here.ids.set((next + 1, end));
        next
    })
}

crate::sync::thread_local! {
    // Loom's macro takes no `const` block.
    #[allow(clippy::missing_const_for_thread_local)]
    static HERE: Here = Here {
        lane: Cell::new(None),
        turn: Cell::new(false),
        grace: Cell::new(0),
        ticks: Cell::new(0),
        ids: Cell::new((0, 0)),
        credit: [Cell::new(0), Cell::new(0)],
    }
}

/// What a worker keeps for the next use instead of giving it back to the allocator: the room of
/// ended tasks, of the store that a loop leaves for its next round, and of ended searches. All of
/// it is empty, so nothing that a program holds lives longer for it, and there is little of it
/// but for the room of one large search ([`keep_room`]).
#[derive(Default)]
struct Spare {
    // The boxes are what is kept: tasks go around in them.
    #[allow(clippy::vec_box)]
    tasks: Vec<Box<Task>>,
    cells: Vec<store::Cell>,
    vals: Vec<Term>,
    lists: Lists,
}

crate::sync::thread_local! {
    static SPARE: RefCell<Spare> = RefCell::new(Spare::default());
    /// The largest room that a store left on this thread, without a cell in it.
    // Loom's macro takes no `const` block.
    #[allow(clippy::missing_const_for_thread_local)]
    static ROOM: RefCell<Vec<store::Cell>> = RefCell::new(Vec::new());
}

/// Moves the cells into the room that was kept, if it is larger than theirs.
///
/// A search that calls ten thousand clauses fills megabytes, and a loop makes such a search in every
/// round. Taken from the system each time, this memory grows by doubling and comes one page after
/// another; under Windows the workers wait for each other there.
pub fn take_room(cells: &mut Vec<store::Cell>) {
    ROOM.with(|room| {
        let room = &mut *room.borrow_mut();
        if room.capacity() > cells.capacity() {
            room.append(cells);
            std::mem::swap(room, cells);
        }
    });
}

/// Empties the cells, and keeps their room if it is larger than what is kept, and not larger than a
/// search needs before it gives back what it cannot reach. Only a worker keeps it, which ends with its
/// run: the host that stops a run releases its tasks on a thread of its own, which may live long and
/// searches nothing.
pub fn keep_room(cells: &mut Vec<store::Cell>) {
    const MOST: usize = 1 << 18;
    cells.clear();
    if cells.capacity() <= MOST && mine().is_some() {
        // A thread that ends keeps nothing more.
        let _ = ROOM.try_with(|room| {
            let room = &mut *room.borrow_mut();
            if cells.capacity() > room.capacity() {
                std::mem::swap(room, cells);
            }
        });
    }
}

/// How many ended tasks a worker keeps.
const TASKS: usize = 64;

/// A task that is about to start at `node`, in the room of an ended one if there is one.
pub fn new_task(id: u64, node: NodeId) -> Box<Task> {
    match SPARE.with(|spare| spare.borrow_mut().tasks.pop()) {
        Some(mut task) => {
            (task.id, task.node) = (id, node);
            task
        }
        None => Box::new(Task::new(id, node)),
    }
}

/// The task has ended. What it holds is released now.
pub fn end_task(mut task: Box<Task>) {
    task.clear();
    SPARE.with(|spare| {
        let tasks = &mut spare.borrow_mut().tasks;
        if tasks.len() < TASKS && task.is_small() {
            tasks.push(task);
        }
    });
}

/// The room for so many values is kept for the next round of a loop, and no larger one.
const MOST_VALUES: usize = 64;

/// Calls `f` with an empty list of cells and one of values for the next round of a loop; what `f`
/// leaves in them is released.
pub fn with_cells<T>(f: impl FnOnce(&mut Vec<store::Cell>, &mut Vec<Term>) -> T) -> T {
    SPARE.with(|spare| {
        let Spare { cells, vals, .. } = &mut *spare.borrow_mut();
        let result = f(cells, vals);
        if cells.capacity() >= store::LARGE {
            keep_room(cells);
        }
        cells.clear();
        vals.clear();
        if vals.capacity() > MOST_VALUES {
            *vals = Vec::new();
        }
        result
    })
}

/// Empty lists for a search.
pub fn lists() -> Lists {
    SPARE.with(|spare| std::mem::take(&mut spare.borrow_mut().lists))
}

/// The lists of a search that has ended.
pub fn end_lists(mut lists: Lists) {
    if lists.clear() {
        SPARE.with(|spare| spare.borrow_mut().lists = lists);
    }
}

/// How many transitions a worker takes before it calls a sleeper for a task it queued.
const GRACE: u32 = 8;

/// Every how many turns a worker serves the shared queue first.
const SHARED: usize = 16;

/// Every how many turns it serves the queue of another worker first. Seldom: such a task comes with
/// memory that the other worker has in its cache, and so does all it will make runnable.
const OTHERS: usize = 1024;

/// Every how many turns it takes the oldest of its tasks.
const OLDEST: usize = 64;

/// Every how many turns it takes a task that has used up its quantum although there are others.
const SPENT: usize = 8;

/// The calling thread is the worker with this number.
pub fn enter(number: usize) {
    HERE.with(|here| here.lane.set(Some(number)));
}

/// The lane of the calling thread, if it is a worker.
pub fn mine() -> Option<usize> {
    HERE.with(|here| here.lane.get())
}

/// A turn of a task begins or ends. No call is due at either end: the worker looks at its lane
/// itself.
pub fn turn(on: bool) {
    HERE.with(|here| {
        here.turn.set(on);
        here.grace.set(0);
    });
}

/// The calling worker has queued the only task of its lane: whether it need not call a
/// sleeper now, because it is in a turn and will (`overdue`).
pub fn may_defer() -> bool {
    HERE.with(|here| {
        let turn = here.turn.get();
        if turn && here.grace.get() == 0 {
            here.grace.set(GRACE);
        }
        turn
    })
}

/// Before a transition, which is `short` if it surely neither takes long nor waits: whether a
/// call that was put off is due now.
#[inline]
pub fn overdue(short: bool) -> bool {
    HERE.with(|here| {
        let left = here.grace.get();
        if left == 0 {
            return false;
        }
        here.grace.set(if short { left - 1 } else { 0 });
        !short || left == 1
    })
}

/// Which queue to serve before one's own at this turn, if any.
pub enum Elsewhere {
    Shared,
    Lane(usize),
}

/// Counts a turn of the worker `me` of `lanes`: every [`SHARED`] turns it serves the shared queue
/// first, and every [`OTHERS`] turns one of the other lanes, each in its turn.
pub fn elsewhere(me: usize, lanes: usize) -> Option<Elsewhere> {
    let tick = HERE.with(|here| {
        here.ticks.set(here.ticks.get().wrapping_add(1));
        here.ticks.get()
    });
    if tick % SHARED == 0 {
        Some(Elsewhere::Shared)
    } else if tick % OTHERS == SHARED / 2 && lanes > 1 {
        Some(Elsewhere::Lane((me + 1 + (tick / OTHERS) % (lanes - 1)) % lanes))
    } else {
        None
    }
}

/// Which of its own tasks the worker takes at the turn that [`elsewhere`] has counted. (The turns
/// of the four rules differ.)
fn pick() -> Pick {
    let tick = HERE.with(|here| here.ticks.get());
    if tick % OLDEST == 2 {
        Pick::Oldest
    } else if tick % SPENT == SPENT / 2 {
        Pick::Spent
    } else {
        Pick::Newest
    }
}

#[cfg(all(test, not(loom)))]
mod tests {
    use super::*;

    fn int(n: i64) -> store::Cell {
        store::Cell::int(n).expect("an integer of few bits")
    }

    /// What an ended task held is released when it ends, not when its room is used again, and a new
    /// task finds nothing of it.
    #[test]
    fn an_ended_task_leaves_nothing_but_room() {
        let held: std::sync::Arc<[Term]> = vec![Term::int(1), Term::int(2)].into();
        let mut task = new_task(7, 3);
        let cell = task.store.value(Term::Set(held.clone()));
        task.store.cells = vec![cell, int(5)];
        task.answers.push(Term::Set(held.clone()));
        task.owned.push(9);
        task.frames.push(crate::task::Frame { ret: 1, base: 1 });
        task.spawned = 4;
        assert_eq!(std::sync::Arc::strong_count(&held), 3);
        let room = task.store.cells.as_ptr();
        end_task(task);
        assert_eq!(std::sync::Arc::strong_count(&held), 1);
        let next = new_task(8, 4);
        assert_eq!(next.store.cells.as_ptr(), room, "the room is used again");
        assert_eq!(format!("{next:?}"), format!("{:?}", Task::new(8, 4)));
    }

    /// Room that is large, or more than a worker needs, goes back to the allocator, and a frame
    /// gets room of about its size: a million tasks may wait with theirs.
    #[test]
    fn little_room_is_kept() {
        let mut large = new_task(1, 1);
        large.store.cells = Vec::with_capacity(100_000);
        end_task(large);
        assert!(new_task(2, 1).store.cells.capacity() < 100_000);
        for id in 0..3 * TASKS as u64 {
            end_task(Box::new(Task::new(id, 1)));
        }
        assert_eq!(SPARE.with(|spare| spare.borrow().tasks.len()), TASKS);
        for (had, slots, has) in [(0, 5, 5), (4, 5, 5), (18, 5, 18), (19, 5, 5), (400, 3, 3)] {
            let mut cells = Vec::with_capacity(had);
            store::room(&mut cells, slots);
            assert_eq!(cells.capacity(), has, "room for {slots} in one of {had}");
        }
        with_cells(|cells, vals| {
            cells.push(int(1));
            vals.extend(vec![Term::int(1); MOST_VALUES + 1]);
        });
        with_cells(|cells, vals| assert!(cells.is_empty() && vals.is_empty() && vals.capacity() == 0));
        let mut lists = Lists::default();
        assert!(lists.clear());
    }

    /// The room of a large store serves the next one that grows, which keeps its cells; what the first
    /// one held is released when it ends, and a room that no search needs goes back to the allocator.
    #[test]
    fn the_room_of_a_large_search_serves_the_next() {
        // A thread that is no worker keeps nothing.
        drop(store::Store::with_cells(Vec::with_capacity(50_000), Vec::new(), 0));
        with_cells(|cells, _| *cells = Vec::with_capacity(50_000));
        assert_eq!(ROOM.with(|room| room.borrow().capacity()), 0);
        enter(0);

        let held: std::sync::Arc<[Term]> = vec![Term::int(1), Term::int(2)].into();
        let mut store = store::Store::default();
        store.cells = Vec::with_capacity(50_000);
        let cell = store.value(Term::Set(held.clone()));
        store.cells.push(cell);
        let room = store.cells.as_ptr();
        drop(store);
        assert_eq!(std::sync::Arc::strong_count(&held), 1);

        // A small one leaves it alone.
        let mut small = store::Store::with_cells(vec![int(7)], Vec::new(), 0);
        small.widen(100);
        assert_ne!(small.cells.as_ptr(), room);
        let mut next = store::Store::with_cells(Vec::with_capacity(store::LARGE), Vec::new(), 0);
        next.cells.extend((0..store::LARGE as i64).map(int));
        next.widen(5);
        assert_eq!(next.cells.as_ptr(), room);
        assert_eq!(next.cells.len(), store::LARGE);
        assert!(next.cells.iter().enumerate().all(|(i, c)| *c == int(i as i64)));
        // It is lent to one at a time.
        let mut other = store::Store::with_cells(Vec::with_capacity(store::LARGE), Vec::new(), 0);
        other.widen(store::LARGE + 1);
        assert_ne!(other.cells.as_ptr(), room);
        drop(next);
        drop(other);
        assert_eq!(ROOM.with(|room| room.borrow().capacity()), 50_000, "the larger one is kept");
        // The cells that a loop leaves for its next round are kept in the same way.
        with_cells(|cells, _| *cells = Vec::with_capacity(60_000));
        assert_eq!(ROOM.with(|room| room.borrow().capacity()), 60_000);
        drop(store::Store::with_cells(Vec::with_capacity((1 << 18) + 1), Vec::new(), 0));
        assert_eq!(ROOM.with(|room| room.borrow().capacity()), 60_000);
    }

    /// F2 across the queues: whatever the worker, every other queue is served first again and
    /// again, after a number of turns that depends only on the number of workers.
    #[test]
    fn every_other_queue_has_its_turn() {
        for lanes in [1, 2, 3, 7, 16] {
            for me in 0..lanes {
                let mut seen = vec![0; lanes];
                let mut shared = 0;
                for _ in 0..OTHERS * lanes {
                    match elsewhere(me, lanes) {
                        Some(Elsewhere::Lane(other)) => seen[other] += 1,
                        Some(Elsewhere::Shared) => shared += 1,
                        None => {}
                    }
                }
                assert_eq!(shared, lanes * OTHERS / SHARED);
                assert_eq!(seen[me], 0, "its own is served at every other turn");
                assert!((0..lanes).all(|other| other == me || seen[other] > 0), "{me} of {lanes}: {seen:?}");
            }
        }
    }

    /// F2 within a queue: each task is reached, however many come after it, and one that has used up
    /// its quantum sooner than one that was passed over.
    #[test]
    fn every_task_of_a_queue_has_its_turn() {
        let lane = Lane::new();
        let task = |id| Box::new(Task::new(id, 1));
        for id in 0..10 {
            lane.push(task(id));
            lane.push_spent(task(100 + id));
        }
        let (mut old, mut spent) = (Vec::new(), Vec::new());
        for turn in 0..10 * OLDEST {
            // Two new ones for every turn.
            lane.push(task(1000));
            lane.push(task(1000));
            elsewhere(0, 1);
            match lane.next().expect("there are tasks").id {
                1000 => {}
                id @ 100.. => spent.push((id, turn)),
                id => old.push(id),
            }
        }
        assert_eq!(old, (0..10).collect::<Vec<_>>());
        assert_eq!(spent.iter().map(|(id, _)| *id).collect::<Vec<_>>(), (100..110).collect::<Vec<_>>());
        assert!(spent.iter().all(|(_, turn)| *turn < 11 * SPENT), "{spent:?}");
    }

    /// Tasks that use up one quantum after the other take turns, and one that was woken comes first.
    #[test]
    fn tasks_that_use_up_their_quantum_take_turns() {
        let lane = Lane::new();
        let mut task = Box::new(Task::new(0, 1));
        lane.push_spent(Box::new(Task::new(1, 1)));
        lane.push_spent(Box::new(Task::new(2, 1)));
        let mut order = Vec::new();
        for turn in 0..9 {
            if turn == 4 {
                lane.push(Box::new(Task::new(7, 1)));
            }
            elsewhere(0, 1);
            task = lane.exchange(task).0.expect("there are three tasks");
            order.push(task.id);
        }
        assert_eq!(order, [1, 2, 0, 1, 7, 2, 0, 1, 7]);
    }

    /// Without rules for the turn, the newest; and another worker gets the older half.
    #[test]
    fn the_newest_task_is_next_and_the_oldest_ones_go_to_others() {
        let lane = Lane::new();
        for id in 0..5 {
            lane.push(Box::new(Task::new(id, 1)));
        }
        lane.push_spent(Box::new(Task::new(9, 1)));
        let ids = |lane: &Lane| lane.with(|tasks| tasks.iter().map(|task| task.id).collect::<Vec<_>>());
        let other = Lane::new();
        assert_eq!(other.next_of(lane.half(64)).map(|task| task.id), Some(0));
        assert_eq!((ids(&other), ids(&lane)), (vec![1, 2, 9], vec![3, 4]));
        assert_eq!(lane.take(Pick::Newest).map(|task| task.id), Some(4));
        assert_eq!(other.half(1).len(), 2);
        assert_eq!((ids(&other), other.is_empty()), (vec![2], false));
    }

    /// A call that was put off comes after a few short steps, or before a long one, and once.
    #[test]
    fn a_call_is_put_off_only_for_a_moment() {
        assert!(!may_defer(), "outside of a turn nothing is put off");
        turn(true);
        assert!(!overdue(true));
        assert!(may_defer());
        assert_eq!((0..100).filter(|_| overdue(true)).count(), 1);
        assert!(may_defer());
        assert!(overdue(false));
        assert!(!overdue(false));
        assert!(may_defer());
        turn(false);
        assert!(!overdue(false), "the end of a turn settles it");
    }
}
