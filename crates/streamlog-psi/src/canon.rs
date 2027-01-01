//! States up to renaming (specification §3.1), for the exploration of every interleaving.
//!
//! Two states that differ only in the identities of their tasks, the names allocated, the
//! variables, and in what nothing can reach any more have the same future up to a renaming:
//! the same transitions with the same labels. The exploration keys its states by the
//! canonical form computed here, so that a loop that allocates a fresh channel on every
//! round, or a procedure `p(x) :- p(x)` whose call takes a fresh variant every time, closes a
//! cycle.
//!
//! - **Tasks** are taken in the order given, which the exploration keeps by **age** (the
//!   order of creation; `crate::fair`). Their identities are left out: the position is the
//!   number.
//! - **Allocated names** are numbered in the order in which they first occur, reading the
//!   tasks in that order and then, breadth first, the messages of the mailboxes and the
//!   values of the futures reached so far.
//! - **Unreachable store entries are dropped**: a mailbox or future that no task can name, by
//!   its process, its status or its search, nor through a message or value reachable from
//!   one. The specification never deallocates them, and no transition can read them again.
//!   One thing of them still counts (v0.13.2): a channel that is abandoned is not *plainly*
//!   so while `c` or `c⁻` occurs in such a value, and then R-SEND applies beside
//!   R-SEND-GONE. So for each channel that is kept it is noted whether that is the case.
//!   The name context `world` is cut down alike.
//! - **Variables** and the placeholders of `ν` binders not yet executed are numbered by first
//!   occurrence: one numbering for a task's process and the types recorded for its
//!   variables, and one for each branch of a search stack (§3.4: each branch is a copy with
//!   variables of its own).
//! - **Groups** (v0.13) are numbered in the order in which they first occur, reading each
//!   task's group and the groups above it, in the order of the tasks. A group's future is
//!   renamed like any name; one that nothing else reaches gets a name of its own.
//! - **Bookkeeping is left out**: the traversal witness, which grows with every answer, the
//!   types of a search's goals, and the counters from which fresh variables, names and
//!   identities are drawn. No rule reads them (§4.1). Of the sub-traversal that S-NOT or
//!   S-AGG has not yet decided only the number of its sub-steps is kept, which identifies it.

use crate::machine::{GroupId, State, Status, ancestry, term_names};
use crate::search::Branch;
use std::collections::{BTreeSet, HashMap};
use streamlog_core::{Cap, FutState, Mapper, Name, Pole, Proc, TaskId, Term, Ty, Var};

/// A task up to renaming: its process, its status, the types of the variables of its
/// process, how far the undecided sub-traversal of S-NOT or S-AGG at the top of its search
/// has come (`crate::search::Pending`: determined by its start, so its count of sub-steps
/// identifies it; without it a long sub-traversal would look like a cycle), and the number
/// of its group.
type CanonicalTask = (Proc, Status, Vec<(Var, Ty)>, u64, Option<usize>);

/// A message up to renaming: its value and the futures of its capabilities.
type CanonicalMessage = (Term, Vec<Name>);

/// A state up to renaming.
#[derive(Clone, PartialEq, Eq, Hash, Debug)]
pub struct Canonical {
    /// Each task in the order given.
    tasks: Vec<CanonicalTask>,
    /// The reachable mailboxes: name, messages, capacity, mark.
    mailboxes: Vec<(Name, Vec<CanonicalMessage>, u32, Option<streamlog_core::ErrorValue>)>,
    futures: Vec<(Name, FutState)>,
    /// The channels among them of which `c` or `c⁻` occurs in a value that nobody can reach.
    held: BTreeSet<Name>,
    world: Vec<(Name, Ty)>,
    /// The groups by number: the number of the parent, the future, the mark.
    groups: Vec<(Option<usize>, Name, Option<streamlog_core::ErrorValue>)>,
}

#[derive(Default)]
struct Renamer {
    /// Allocated names, for the whole state, and in the order met.
    names: HashMap<Name, Name>,
    met: Vec<Name>,
    /// Variables and `ν` placeholders, for the current scope: a process or a branch.
    vars: HashMap<Var, Var>,
    placeholders: HashMap<Name, Name>,
}

impl Renamer {
    fn scope(&mut self) {
        self.vars.clear();
        self.placeholders.clear();
    }

    fn var(&mut self, x: &Var) -> Var {
        let next = self.vars.len() as u32;
        self.vars.entry(x.clone()).or_insert_with(|| Var { base: x.base.clone(), id: next }).clone()
    }

    fn name(&mut self, n: &Name) -> Name {
        match n {
            Name::Ext(_) => n.clone(),
            Name::Bound(base, _) => {
                let next = self.placeholders.len() as u32;
                self.placeholders.entry(n.clone()).or_insert_with(|| Name::Bound(base.clone(), next)).clone()
            }
            Name::Alloc(base, _, _) => {
                if let Some(c) = self.names.get(n) {
                    return c.clone();
                }
                let c = Name::Alloc(base.clone(), TaskId::root(), self.met.len() as u32);
                self.names.insert(n.clone(), c.clone());
                self.met.push(n.clone());
                c
            }
        }
    }
}

impl Mapper for Renamer {
    fn term(&mut self, t: &Term) -> Term {
        match t {
            Term::Var(x) => Term::Var(self.var(x)),
            Term::Name(n) => Term::Name(self.name(n)),
            Term::End(n, p) => Term::End(self.name(n), *p),
            Term::Ctor(c, args) => Term::Ctor(c.clone(), args.iter().map(|a| self.term(a)).collect()),
            Term::Tup(args) => Term::Tup(args.iter().map(|a| self.term(a)).collect()),
            Term::Asc(b) => Term::Asc(Box::new((self.term(&b.0), b.1.clone()))),
            Term::Set(elems) => Term::Set(elems.iter().map(|e| self.term(e)).collect::<Vec<_>>().into()),
            Term::Int(_) | Term::Rat(_) | Term::Str(_) => t.clone(),
        }
    }
    fn cap(&mut self, c: &Cap) -> Cap {
        match c {
            Cap::Fut(n) => Cap::Fut(self.name(n)),
            Cap::Var(x) => Cap::Var(self.var(x)),
        }
    }
    fn bind_var(&mut self, x: &Var) -> Var {
        self.var(x)
    }
    fn bind_name(&mut self, n: &Name) -> Name {
        self.name(n)
    }
}

/// The canonical form of `state`, its tasks taken in the order of `tasks` (every task of the
/// state, each once).
pub fn canonical(state: &State, tasks: &[TaskId]) -> Canonical {
    let mut r = Renamer::default();
    let mut out = Vec::with_capacity(tasks.len());
    // Groups by first occurrence: a task's group, then the groups above it.
    let mut group_order: Vec<GroupId> = Vec::new();
    for id in tasks {
        if let Some(h) = &state.tasks[id].group {
            for g in ancestry(state, h) {
                if !group_order.contains(&g) {
                    group_order.push(g);
                }
            }
        }
    }
    let number = |h: &GroupId| group_order.iter().position(|g| g == h);
    for id in tasks {
        let task = &state.tasks[id];
        r.scope();
        let proc = task.proc.map(&mut r);
        let mut types: Vec<(Var, Ty)> =
            task.var_types.iter().filter_map(|(x, ty)| Some((r.vars.get(x)?.clone(), ty.clone()))).collect();
        types.sort();
        let status = match &task.status {
            Status::Run => Status::Run,
            Status::WaitF(n) => Status::WaitF(r.name(n)),
            Status::WaitC(n) => Status::WaitC(r.name(n)),
            Status::Blk(n) => Status::Blk(r.name(n)),
            Status::Srch(stack, answers) => {
                let stack = stack
                    .iter()
                    .map(|b| {
                        r.scope();
                        let rt = r.term(&b.r);
                        Branch { r: rt, goal: b.goal.map(&mut r) }
                    })
                    .collect();
                r.scope();
                Status::Srch(stack, answers.iter().map(|a| r.term(a)).collect())
            }
        };
        out.push((
            proc,
            status,
            types,
            task.pending.as_ref().map_or(0, |p| p.steps),
            task.group.as_ref().and_then(number),
        ));
    }
    // The futures of the groups are reached through their groups.
    for h in &group_order {
        if let Some(g) = state.groups.get(h) {
            r.name(&g.future);
        }
    }
    // The store, breadth first from what the tasks name; what is not reached is dropped.
    let (mut mailboxes, mut futures) = (Vec::new(), Vec::new());
    let mut i = 0;
    while let Some(n) = r.met.get(i).cloned() {
        i += 1;
        let c = r.names[&n].clone();
        if let Some(mb) = state.mailboxes.get(&n) {
            let queue = mb
                .queue
                .iter()
                .map(|m| (r.term(&m.value), m.caps.iter().map(|f| r.name(f)).collect()))
                .collect();
            mailboxes.push((c.clone(), queue, mb.capacity, mb.mark.clone()));
        }
        if let Some(f) = state.futures.get(&n) {
            let f = match f {
                FutState::Some(t) => FutState::Some(r.term(t)),
                other => other.clone(),
            };
            futures.push((c, f));
        }
    }
    // Mailboxes of environment channels, if the machine keeps any, are always reachable.
    for (n, mb) in &state.mailboxes {
        if let Name::Ext(_) = n {
            let queue = mb
                .queue
                .iter()
                .map(|m| (r.term(&m.value), m.caps.iter().map(|f| r.name(f)).collect()))
                .collect();
            mailboxes.push((n.clone(), queue, mb.capacity, mb.mark.clone()));
        }
    }
    // What nobody can reach, and the channels that can still be received from by a name in it.
    let mut lost = BTreeSet::new();
    for (n, f) in &state.futures {
        if let (FutState::Some(v), false) = (f, r.names.contains_key(n)) {
            term_names(v, &mut lost);
        }
    }
    for (n, mb) in &state.mailboxes {
        if !matches!(n, Name::Ext(_)) && !r.names.contains_key(n) {
            mb.queue.iter().for_each(|m| term_names(&m.value, &mut lost));
        }
    }
    let held = lost
        .iter()
        .filter(|(_, pole)| *pole != Some(Pole::Send))
        .filter_map(|(n, _)| r.names.get(n).cloned())
        .collect();
    let mut world: Vec<(Name, Ty)> = state
        .world
        .iter()
        .filter_map(|(n, ty)| match n {
            Name::Ext(_) => Some((n.clone(), ty.clone())),
            _ => Some((r.names.get(n)?.clone(), ty.clone())),
        })
        .collect();
    world.sort();
    let groups = group_order
        .iter()
        .filter_map(|h| {
            let g = state.groups.get(h)?;
            Some((g.parent.as_ref().and_then(number), r.names.get(&g.future)?.clone(), g.mark.clone()))
        })
        .collect();
    Canonical { tasks: out, mailboxes, futures, held, world, groups }
}
