//! Identifiers: symbols, variables, names and task identities (spec §1.1, §3.1).

use std::cmp::Ordering;
use std::collections::HashSet;
use std::fmt;
use std::sync::{Arc, Mutex, OnceLock, PoisonError};

/// An identifier as written in a program.
///
/// Symbols are interned: every spelling is stored once, for the life of the process, and
/// a symbol is a reference to it. Copying or dropping a symbol therefore touches no
/// shared counter. That matters on the parallel runtime: every constructor term carries
/// the name of its constructor, and workers that build and drop terms of the same
/// constructors would otherwise all write to one reference count. The spellings of a
/// process are those of the programs it loads, so what is kept is small and bounded.
///
/// Symbols are ordered by spelling, as strings are. Two of the same spelling are the same string,
/// so whether they are equal is told by its place alone.
#[derive(Clone, Eq)]
pub struct Symbol(&'static str);

impl PartialOrd for Symbol {
    fn partial_cmp(&self, other: &Symbol) -> Option<Ordering> {
        Some(self.cmp(other))
    }
}

impl Ord for Symbol {
    #[inline]
    fn cmp(&self, other: &Symbol) -> Ordering {
        if self == other { Ordering::Equal } else { self.0.cmp(other.0) }
    }
}

impl PartialEq for Symbol {
    fn eq(&self, other: &Symbol) -> bool {
        std::ptr::eq(self.0, other.0)
    }
}

impl std::hash::Hash for Symbol {
    fn hash<H: std::hash::Hasher>(&self, state: &mut H) {
        self.0.as_ptr().hash(state);
    }
}

/// Every spelling that has been made a symbol.
static SPELLINGS: OnceLock<Mutex<HashSet<&'static str>>> = OnceLock::new();

impl Symbol {
    pub fn new(s: &str) -> Self {
        let mut spellings =
            SPELLINGS.get_or_init(Default::default).lock().unwrap_or_else(PoisonError::into_inner);
        if let Some(known) = spellings.get(s) {
            return Symbol(known);
        }
        let kept: &'static str = Box::leak(s.to_owned().into_boxed_str());
        spellings.insert(kept);
        Symbol(kept)
    }
    pub fn as_str(&self) -> &str {
        self.0
    }
}

impl From<&str> for Symbol {
    fn from(s: &str) -> Self {
        Symbol::new(s)
    }
}

impl fmt::Display for Symbol {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(self.0)
    }
}

impl fmt::Debug for Symbol {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(self.0)
    }
}

/// A logic variable. Variables are local to a task (§1.1); value variables and promise
/// variables are one syntactic class (§2.1). Every binder carries its own `id`, so two
/// binders never denote the same variable even when they are spelled alike: shadowing in
/// the source is resolved by α-renaming when the program is lowered.
#[derive(Clone, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct Var {
    pub base: Symbol,
    pub id: u32,
}

impl Var {
    pub fn new(base: &str, id: u32) -> Self {
        Var { base: Symbol::new(base), id }
    }
}

impl fmt::Debug for Var {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "{}_{}", self.base, self.id)
    }
}

/// A task identity (§3.1). Identities are never reused and are not observable. They are
/// represented as the path by which the task came to exist, which makes them independent
/// of the schedule: R-PAR gives the two components the children `L` and `R`, and R-SPAWN
/// gives the k-th task spawned by `i` the child `s<k>`.
///
/// The initial task's path is empty and `None`, no allocation. The parallel runtime gives the
/// names of all futures and channels that identity, so a count of its holders would be written
/// by every worker all the time. `None` comes before every path, as the empty one does.
#[derive(Clone, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct TaskId(Option<Arc<[u32]>>);

impl TaskId {
    /// The step to the left component of R-PAR, in the list of steps an identity is made from.
    pub const LEFT: u32 = 0;
    /// The step to the right component.
    pub const RIGHT: u32 = 1;
    /// The step to the `k`-th task spawned, from 0.
    pub fn spawn(k: u32) -> u32 {
        k + 2
    }

    pub fn root() -> Self {
        TaskId(None)
    }
    fn steps(&self) -> &[u32] {
        self.0.as_deref().unwrap_or_default()
    }
    fn child(&self, step: u32) -> Self {
        self.steps().iter().copied().chain([step]).collect()
    }
    pub fn left(&self) -> Self {
        self.child(Self::LEFT)
    }
    pub fn right(&self) -> Self {
        self.child(Self::RIGHT)
    }
    pub fn spawned(&self, k: u32) -> Self {
        self.child(Self::spawn(k))
    }
}

/// The task that these steps lead to from the initial one.
impl FromIterator<u32> for TaskId {
    fn from_iter<I: IntoIterator<Item = u32>>(steps: I) -> Self {
        let mut steps = steps.into_iter().peekable();
        TaskId(steps.peek().is_some().then(|| steps.collect()))
    }
}

impl fmt::Display for TaskId {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str("0")?;
        for step in self.steps() {
            match step {
                0 => f.write_str(".L")?,
                1 => f.write_str(".R")?,
                k => write!(f, ".s{}", k - 2)?,
            }
        }
        Ok(())
    }
}

impl fmt::Debug for TaskId {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "{self}")
    }
}

/// A channel or future name (§1.1). Names are global and allocated at runtime.
#[derive(Clone, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum Name {
    /// An environment channel declared in `Ext`.
    Ext(Symbol),
    /// A name bound by a `ν` that has not been executed: a placeholder, identified up to
    /// α-conversion. It has no store entry (§3.1, closed states).
    Bound(Symbol, u32),
    /// A name allocated by R-NEWC or R-NEWF: the task that executed the binder and the
    /// binder's id within that task. Fresh by construction, and schedule-independent.
    Alloc(Symbol, TaskId, u32),
}

impl Name {
    pub fn base(&self) -> &Symbol {
        match self {
            Name::Ext(b) | Name::Bound(b, _) | Name::Alloc(b, _, _) => b,
        }
    }
    pub fn is_ext(&self) -> bool {
        matches!(self, Name::Ext(_))
    }
}

impl fmt::Debug for Name {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Name::Ext(b) => write!(f, "{b}"),
            Name::Bound(b, id) => write!(f, "{b}_{id}"),
            Name::Alloc(b, t, id) => write!(f, "{b}@{t}#{id}"),
        }
    }
}

/// A supply of fresh identifiers for one scope unit (a task, or the resolver).
#[derive(Clone, PartialEq, Eq, PartialOrd, Ord, Hash, Debug, Default)]
pub struct Supply(pub u32);

impl Supply {
    pub fn fresh(&mut self) -> u32 {
        let id = self.0;
        self.0 += 1;
        id
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// Not the order in which they were made, nor that of their places in memory.
    #[test]
    fn symbols_are_ordered_by_spelling() {
        let spellings = ["zz", "b", "a", "ab", "y", "", "aa", "ä", "z", "ba"];
        let mut symbols: Vec<Symbol> = spellings.iter().chain(&spellings).map(|s| Symbol::new(s)).collect();
        symbols.sort();
        let mut expected: Vec<&str> = spellings.iter().chain(&spellings).copied().collect();
        expected.sort_unstable();
        assert_eq!(symbols.iter().map(Symbol::as_str).collect::<Vec<_>>(), expected);
    }

    #[test]
    fn the_initial_task_is_the_empty_path_and_comes_first() {
        assert_eq!(std::iter::empty().collect::<TaskId>(), TaskId::root());
        assert_eq!(TaskId::root().to_string(), "0");
        let first = TaskId::root().left();
        assert!(TaskId::root() < first && first < first.left() && first.left() < TaskId::root().right());
        assert_eq!(first.right().spawned(3).to_string(), "0.L.R.s3");
    }
}
