//! How `streamlog plan`, `run --bulk-report` and `run --counters` name the ways in which the bulk engine evaluates a predicate.
//!
//! The skill streamlog-bulk-queries tells which form of a program gets which (`references/choosing-a-form.md`), and `tests/skills.rs`, which reads this
//! file too, wants an example there for each name: so a new way of evaluation comes with a word on when to use it.

/// Products of bit matrices.
pub const DENSE: &str = "dense";
/// A closure, for one value of the argument that is passed on after the other.
pub const EACH_VALUE: &str = "for each value";
/// Lists by the first argument.
pub const BY_ROWS: &str = "row by row";
/// Looks into indices, and a set of the rows.
pub const BY_INDEX: &str = "by indices";

/// Of a relation over a set that a task holds: what a query with constants needs.
pub const IN_PART: &str = "only for the constants asked for";
/// What another atom of a clause above a recursion needs.
pub const THROUGH: &str = "from a part of a recursion below";
/// From the relation over the set before.
pub const FOLLOWED: &str = "followed from the one before";
