//! Groups of tasks (specification v0.13, §3.1, §3.3 *Groups*, §5 *Groups*).
//!
//! A group is made by `group w q(ē)`: its first member is the task that runs the call, and
//! the tasks that members create are members. It holds the capability `w` and resolves its
//! future, `std::done` or `std::failed(⌜e⌝)`, when its last member has gone, and never
//! earlier.
//!
//! **Members.** A group counts its member tasks and the groups directly below it that have
//! not ended. When the count reaches zero the group ends: it resolves its future and leaves
//! the group above it, which may end in turn.
//!
//! **Marks.** A member that fails marks its group with its error, and every unmarked group
//! below it with `aborted`, all under their locks, taken from the top down (lock order: a
//! group before the groups below it, and every group before any resource). A task whose
//! group is marked is *doomed*. A member takes the lock of its group around every step that
//! has an effect outside the task (a send or receive, a bind, a wait, an output, the creation
//! of a task or a group, raising an error), and is removed instead if the group is marked
//! (R-KILL): so no effect follows a failure in the order of the run. Steps without such an
//! effect may still be taken until the member notices the mark at its next step; nobody can
//! see them. The failing task shows `caught(e)` before it releases the lock of its group, and a
//! doomed member passes that lock before it is removed, so nothing that a removal causes is seen
//! before the failure. Suspended members are woken when their group is marked, and removed at their
//! next step.

use crate::path::Path;
use crate::rt::{Resource, Shared, lock};
use crate::sync::{AtomicBool, Latch, Ordering};
use crate::task::{Status, Task};
use std::sync::{Arc, Weak};
use streamlog_core::{ErrorValue, FutState};

pub struct Group {
    /// The group of the task that made this one; `None` for `⊤`.
    pub parent: Option<Arc<Group>>,
    /// The future whose capability the group holds.
    pub future: u32,
    /// Whether the group has a mark: read without the lock for the check at every step.
    pub marked: AtomicBool,
    pub inner: Latch<GroupInner>,
}

pub struct GroupInner {
    pub mark: Option<ErrorValue>,
    /// Member tasks of this group, and groups directly below it that have not ended.
    pub members: usize,
    pub children: Vec<Weak<Group>>,
}

impl std::fmt::Debug for Group {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(f, "group(future {})", self.future)
    }
}

impl Group {
    /// A new group with one member, the task that R-GROUP makes. `parent` is the lock of the
    /// maker's group, which the maker holds for its step; `None` if the maker is in no group.
    pub fn new(parent: Option<(&Arc<Group>, &mut GroupInner)>, future: u32) -> Arc<Group> {
        let group = Arc::new(Group {
            parent: parent.as_ref().map(|(g, _)| Arc::clone(g)),
            future,
            marked: AtomicBool::new(false),
            inner: Latch::new(GroupInner { mark: None, members: 1, children: Vec::new() }),
        });
        if let Some((_, inner)) = parent {
            inner.members += 1;
            inner.children.push(Arc::downgrade(&group));
        }
        group
    }

    /// Whether the group has a mark (the task is doomed).
    pub fn is_marked(&self) -> bool {
        self.marked.load(Ordering::SeqCst)
    }
}

/// A member leaves its group: it ended, failed or was removed. A group whose count reaches
/// zero ends and resolves its future, and leaves the group above it, which may end in turn: all
/// that is one step (§3.1: a state is settled after every rule), so the locks of these groups are
/// held together, and no failure comes between the end of a group and that of the one above it.
///
/// `ended` is the identity of a member that has come to its end (R-END). The step is counted for the
/// record ([`Shared::did`]) if its group has no mark: a member of a marked group is removed
/// (R-KILL), which at its end differs in nothing that can be seen.
pub fn leave(rt: &Shared, group: &Arc<Group>, ended: Option<&Path>) {
    let count = |inner: &GroupInner| {
        if let Some(path) = ended.filter(|_| inner.mark.is_none()) {
            rt.did_as(path);
        }
    };
    {
        let mut inner = lock(&group.inner);
        if inner.members > 1 || group.parent.is_none() {
            count(&inner);
            inner.members -= 1;
            if inner.members == 0 {
                let mark = inner.mark.clone();
                drop(inner);
                rt.resolve(group.future, FutState::Some(ErrorValue::outcome(mark.as_ref())));
            }
            return;
        }
    }
    // The last member of a group within a group: the locks from the top down, as everywhere.
    let mut chain = vec![Arc::clone(group)];
    while let Some(parent) = chain.last().and_then(|g| g.parent.clone()) {
        chain.push(parent);
    }
    let mut inners: Vec<_> = chain.iter().rev().map(|g| lock(&g.inner)).collect();
    count(inners.last().expect("the group itself"));
    let mut outcomes = Vec::new();
    for (group, inner) in chain.iter().zip(inners.iter_mut().rev()) {
        inner.members -= 1;
        if inner.members > 0 {
            break;
        }
        outcomes.push((group.future, ErrorValue::outcome(inner.mark.as_ref())));
    }
    drop(inners);
    for (future, outcome) in outcomes {
        rt.resolve(future, FutState::Some(outcome));
    }
}

/// The marks of a failure in `group` (R-ERROR, §3.3): `e` on the group, `aborted` on every
/// unmarked group below it, from the top down, each under its lock while the locks above it
/// are held. `inner` is the group's own lock, which the caller holds. Returns the groups
/// marked, the failing one first.
pub fn mark(group: &Arc<Group>, inner: &mut GroupInner, e: &ErrorValue) -> Vec<Arc<Group>> {
    inner.mark = Some(e.clone());
    group.marked.store(true, Ordering::SeqCst);
    let mut marked = vec![Arc::clone(group)];
    mark_below(&inner.children, &mut marked);
    marked
}

fn mark_below(children: &[Weak<Group>], marked: &mut Vec<Arc<Group>>) {
    for child in children.iter().filter_map(Weak::upgrade) {
        let mut inner = lock(&child.inner);
        if inner.mark.is_none() {
            inner.mark = Some(ErrorValue::Aborted);
            child.marked.store(true, Ordering::SeqCst);
        }
        marked.push(Arc::clone(&child));
        mark_below(&inner.children, marked);
    }
}

/// Whether the task is a member of one of the groups given.
fn member_of(task: &Task, groups: &[Arc<Group>]) -> bool {
    task.group.as_ref().is_some_and(|g| groups.iter().any(|h| Arc::ptr_eq(g, h)))
}

/// R-WAKE for every suspended or parked member of the groups given, which are marked: each
/// is doomed, and is removed at its next step (§3.3: a doomed task that is suspended has
/// R-WAKE). Called after the marks are set, with no lock held.
pub fn wake_doomed(rt: &Shared, groups: &[Arc<Group>]) {
    let mut woken: Vec<Box<Task>> = Vec::new();
    for resource in rt.busy_resources() {
        match resource {
            Resource::Fut(fut) => {
                let mut inner = lock(&fut.inner);
                let (doomed, rest): (Vec<_>, Vec<_>) =
                    std::mem::take(&mut inner.waiters).into_iter().partition(|t| member_of(t, groups));
                inner.waiters = rest;
                if inner.waiters.is_empty() {
                    rt.not_busy(fut.id);
                }
                rt.woken(doomed.len());
                woken.extend(doomed);
            }
            Resource::Chan(chan) => {
                let mut guard = lock(&chan.inner);
                let inner = &mut *guard;
                for queue in [&mut inner.receivers, &mut inner.senders] {
                    let (doomed, rest): (Vec<_>, Vec<_>) =
                        std::mem::take(queue).into_iter().partition(|t| member_of(t, groups));
                    *queue = rest.into_iter().collect();
                    rt.woken(doomed.len());
                    woken.extend(doomed);
                }
            }
        }
    }
    for ext in &rt.ext {
        let mut ext = lock(ext);
        let (doomed, rest): (Vec<_>, Vec<_>) =
            std::mem::take(&mut ext.parked).into_iter().partition(|t| member_of(t, groups));
        ext.parked = rest.into_iter().collect();
        for _ in &doomed {
            rt.unparked();
        }
        woken.extend(doomed);
    }
    for mut task in woken {
        task.status = Status::Run;
        rt.dispatch(task);
    }
}
