//! `ext(p)` on a device: the least model of the function-free clauses of the GPU-eligible
//! predicates (specification §3.6), computed bottom-up through the primitives of
//! `docs/implementation/device-contract.md`.
//!
//! [`Rules`] is the program as this module sees it: tables, and rules whose atoms hold
//! variables and constants. An atom on one of the tests `ord::lt`, `ord::le`, `ord::eq`,
//! `ord::ne` (§1.8) is no relation: it selects among the instances of its rule by the
//! canonical order and binds nothing (§3.6), so its variables are bound by the atoms
//! before it. [`naive`] is the definition, the iteration of `T_p` from the
//! empty relations over rows of terms. [`evaluate`] is the semi-naive evaluation on a
//! device, and is tested against it.
//!
//! **On the device.** The constants are numbered in the canonical order, as for batches;
//! a column of type `int` holds the numbers themselves instead (*typed columns*, below).
//! Every table has a first column of zeros before its own columns. That column makes an
//! empty key a key (a join on no variable is a join on the zeros: the product), gives a
//! predicate without arguments a table, and is what `project` puts there anyway.
//!
//! A rule is evaluated atom after atom. An atom selects its rows (`matches`, `scan`,
//! `compact`, `project`: constants and repeated variables) and is joined to the rows so
//! far on the variables they share (`join`, `gather`, `assemble`); columns that nothing
//! further needs are dropped. A test is applied (`filter`) as soon as the atoms that bind
//! its variables have been joined; codes ascend in the canonical order, so comparing codes
//! compares the constants. The head rows of all rules of a predicate are put together,
//! sorted, made distinct (`sort`, `gather`, `unique`), and the rows the relation already
//! has are removed (`difference`): what is left is the delta of the round. From the second
//! round on, a rule is evaluated once for each of its atoms on a derived predicate, with
//! that atom reading the delta and the others the full relations, so no derivation is
//! repeated from old rows alone.
//!
//! **Negated atoms** (specification v0.12, §3.6). An atom may be negated: it holds of the
//! rows so far whose values at its variables are no row of its relation. Its variables are
//! bound by the atoms before it, and it binds nothing, as a test does. Its relation belongs
//! to a component below (the rules are stratified), so it is read complete. On the device it
//! is an anti-join: the rows of the relation that fit the atom, as columns of its
//! variables, sorted and made distinct (`sort`, `gather`, `unique`), and the rows so far
//! whose values at those variables are none of them (`difference`, then `scan`, `compact`,
//! `gather`). [`naive`] evaluates the strata one after the other.
//!
//! **Typed columns** (ROADMAP, *Decided*, item 34). A column whose type is `int` in the
//! signature of its predicate ([`Rules::types`]) holds the number `n` itself, as the code
//! `n + 2³¹`: the order of the codes is the order of the numbers, which is the canonical
//! order of `int` (§1.8), so joins, sorts and tests work on them as on ranks, and a number
//! needs no rank in the dictionary. Every other column, `rat` and type parameters among
//! them, holds ranks. A variable takes the kind of the columns it occurs in, which typing
//! makes one; rules in which it would take two are refused. The numbers from −2³¹ to
//! 2³¹ − 2 have codes (2³² − 1 is `NONE`); a table or a head with a number outside them is an
//! error, and the evaluation goes to the CPU, by terms, as on any other error. So is a constant outside them that a computation or
//! a sum is to give: that may be so, and the device could not tell. In a body atom such a constant matches no row, and a test
//! against one is decided at once.
//!
//! **By components.** The derived predicates are evaluated by the strongly connected
//! components of their dependency graph (`p` depends on `q` if a rule for `p` has an atom
//! on `q`), each after the components it depends on, whose relations it then reads as
//! complete. Components that do not depend on each other are evaluated at the same time,
//! on threads of their own, all on the one device. Every component is a least fixpoint of
//! its own, so the result is the least model whatever the order; only the rounds and the
//! inferences count per component. A table that no component still reads, and that nobody asked
//! for, is given back before the next ones begin.
//!
//! **From where another evaluation left off** ([`evaluate_from`]). The relations that an
//! evaluation computes can stay on the device as [`Columns`]: the codes, and the dictionary
//! they are codes of. A later evaluation reads them as they are. Its own dictionary has more
//! constants, as a rule; then the ranks change, but not their order, so the columns are
//! translated by one `gather` each, and the rows still ascend.
//!
//! **On several devices** ([`evaluate_spread`]). A component begins on the device where its
//! first round would be finished first, and may go on elsewhere after any round
//! ([`Journey`]): between two rounds it is its relations and their last deltas, which are
//! the same rows on every device.

use crate::apart::{Steps, Takes, for_each_value, sampled, values_with_rows};
use crate::chains::{Chain, Chains, Fixed, Link};
use crate::columnar::Dictionary;
use crate::device::{
    ADD, ANY, CODE, COLUMN, CONST, COUNT, DIV, Device, EQ, GREATEST, LE, LEAST, LT, MOD, MUL, Multiplier, NE,
    NONE, Products, Res, SAME, SUB, SUM, TOO_LARGE, ZERO, affordable,
};
use crate::engine::Rows;
use crate::lookups;
use crate::matrix::{Adding, Adds, Bits, Domain, ELEMENTS, List, Loops, Sum};
use crate::pace::{Journey, Offer, Pace, Trials, Work, soonest};
use crate::tuples::{Codes, Extensions, Tuples, Wrong, tuple_cmp};
use std::borrow::Cow;
use std::cell::Cell;
use std::collections::{BTreeMap, BTreeSet};
use std::sync::atomic::{AtomicUsize, Ordering};
use std::sync::{Arc, Mutex};
use streamlog_core::ranks::Cells;
use streamlog_core::threads::{fill_parts, in_parts, parts_for};
use streamlog_core::{Column, Integer, Symbol, Term, Ty, canon_cmp};

/// The operation of an atom on an integer built-in with an output (§1.8): `ADD`, `SUB`,
/// `MUL`, `DIV` or `MOD` of the device contract (`arith`), or `None`. Such an atom
/// `int::add(a, b, c)` computes `c` from `a` and `b`, which atoms before it bind; it is no
/// relation and reads none.
pub fn computed_of(pred: &Symbol) -> Option<u32> {
    match pred.as_str() {
        "int::add" => Some(ADD),
        "int::sub" => Some(SUB),
        "int::mul" => Some(MUL),
        "int::div" => Some(DIV),
        "int::mod" => Some(MOD),
        _ => None,
    }
}

/// The operation of an atom on a test (§1.8): `LT`, `LE`, `EQ` or `NE` of the device
/// contract, or `None` if the atom is on a relation.
pub fn test_of(pred: &Symbol) -> Option<u32> {
    match pred.as_str() {
        "ord::lt" => Some(LT),
        "ord::le" => Some(LE),
        "ord::eq" => Some(EQ),
        "ord::ne" => Some(NE),
        _ => None,
    }
}

/// Whether the operation holds between two values in the order `o` of the first to the
/// second.
pub(crate) fn holds(op: u32, o: std::cmp::Ordering) -> bool {
    use std::cmp::Ordering;
    match op {
        LT => o == Ordering::Less,
        LE => o != Ordering::Greater,
        EQ => o == Ordering::Equal,
        _ => o != Ordering::Equal,
    }
}

/// An argument of an atom: a variable of the rule, by number, or a constant.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Slot {
    Var(usize),
    Const(Term),
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Atom {
    pub pred: Symbol,
    pub args: Vec<Slot>,
    /// A negated atom `¬q(ū)` of the body (specification v0.12): its relation has no row
    /// of its values. Never a test, never the head.
    pub negated: bool,
    /// An aggregate over the atom (specification v0.12): `result = op{tuple | q(ū)}`.
    /// Never negated, never a test or a computation, never the head.
    pub aggregate: Option<Aggregate>,
}

/// `result = op{z̄ | q(ū)}` (specification v0.12, §1.4, S-AGG): the variables `z̄` of the
/// tuple occur in the atom only, and the other variables of the atom are its group, which
/// the atoms before it bind. The value is taken over the distinct tuples of the rows of
/// `q` that fit the atom under the group: `COUNT`, their number; `SUM`, the sum of their
/// first components, which are integers; `LEAST` and `GREATEST`, the least and the
/// greatest first component in `≺`, which a group without rows has not, so it derives
/// nothing (a count and a sum of no rows are 0).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Aggregate {
    /// `COUNT`, `SUM`, `LEAST` or `GREATEST` of the device contract (`reduce`).
    pub op: u32,
    /// Where the value goes: a variable, which the aggregate binds unless an atom before
    /// it does, or a constant.
    pub result: Slot,
    /// The variables of the tuple.
    pub tuple: Vec<usize>,
}

impl Atom {
    /// The atom `pred(args)`, neither negated nor aggregated.
    pub fn new(pred: &Symbol, args: Vec<Slot>) -> Atom {
        Atom { pred: pred.clone(), args, negated: false, aggregate: None }
    }
}

/// `head :- body`. Every variable of the head occurs in the body.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Rule {
    pub head: Atom,
    pub body: Vec<Atom>,
}

/// The GPU-eligible part of a program.
#[derive(Clone, Debug, Default)]
pub struct Rules {
    /// The rows of every table.
    pub tables: BTreeMap<Symbol, Rows>,
    /// The number of arguments of every predicate, tables and derived predicates.
    pub arity: BTreeMap<Symbol, usize>,
    pub rules: Vec<Rule>,
    /// The tables whose rows were computed elsewhere from rules this module does not
    /// evaluate (the aggregates and computed values of specification v0.12, on the CPU), and
    /// not written in the program: for reports only, they are tables here.
    pub computed: BTreeSet<Symbol>,
    /// The type of every column of a predicate, from its signature. A column of type `int`
    /// holds numbers on the device (*typed columns*); a predicate without an entry has
    /// ranks in every column.
    pub types: BTreeMap<Symbol, Vec<Ty>>,
    /// Whether a component may take the dense plan (A8).
    pub dense: Dense,
    /// The derived predicates whose rows an evaluation gives back; every one if `None`. The
    /// others are computed as the wanted ones need them, and never downloaded.
    /// ([`evaluate_from`] downloads none, and is told which ones stay on the device.)
    pub wanted: Option<BTreeSet<Symbol>>,
    /// The predicates whose rows an earlier evaluation left on the device
    /// ([`evaluate_from`]): neither tables nor derived here.
    pub given: BTreeSet<Symbol>,
    /// Whether a recursion that is evaluated value by value, for some values only ([`crate::demand`]), also says
    /// what all of them would take ([`ApartReport::whole`]): a sample of them is gone through for that.
    pub weigh: bool,
}

/// Whether a component of `ext(p)` may take the dense plan (A8, `plans/0.4-w5-dense.md`): a
/// recursion over a binary relation whose rounds are products of bit matrices
/// (`Device::product`) instead of joins. Whichever plan runs, the rows, the rounds and the
/// inferences are the same.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub enum Dense {
    /// Between two rounds, as soon as it pays: with 64 to 65,536 constants, when a round of joins
    /// works through as many rows as a matrix has elements, or a relation that is multiplied has
    /// that many.
    #[default]
    Auto,
    /// Never: always the joins.
    Never,
    /// From the second round on, whenever the component has the form and at most `DENSE_MAX`
    /// constants, and with every product on a device (tests, `device check`).
    Always,
    /// Never; but where every recursive rule keeps the same argument, the component is evaluated for
    /// each of its values, which [`Dense::Auto`] does beyond 65,536 constants (tests).
    Apart,
    /// Never; but where every recursive rule is a chain of binary atoms, the component is evaluated row by row ([`crate::chains`]), however
    /// many predicates and constants it has (tests).
    Chains,
    /// As [`Dense::Auto`], but by joins until the matrices pay: neither row by row, nor for each value, nor by indices (tests).
    Joined,
    /// Never; but every component that the indices take is evaluated with them ([`crate::lookups`]), however few constants it has (tests).
    Lookups,
}

/// The most constants that every device multiplies matrices of, and the most with
/// [`Dense::Always`]: a matrix of 32 MB.
pub const DENSE_MAX: usize = 16_384;

/// The fewest and the most constants of a component that goes over to the dense plan by itself:
/// a matrix of 512 MB. Fewer than 64 are the affair of the joins, which `streamlog plan` shows
/// step by step.
const DENSE_LEAST: usize = 64;
const DENSE_MOST: usize = 65_536;

/// When a component goes over to the dense plan. A round of joins sorts and compares every row that it
/// derives, and copies all that is held when it adds what is new; a round of the dense plan goes
/// through the elements of some matrices, however many of their bits are set. So the plan pays as
/// soon as the rows of a round, each counted as so many elements, are as many as a matrix has.
/// What is held never becomes less, so it stays so. That is why a relation of few pairs may start
/// with joins and go over: its closure is often a large part of all pairs.
const HELD: f64 = 8.0;
const DERIVED: f64 = 32.0;

/// An inference row by row, where nothing is sorted, counts as so many elements.
const BY_ROWS: u64 = 2;

impl Rules {
    /// The derived predicates: those that are no tables and not given.
    pub fn derived(&self) -> impl Iterator<Item = &Symbol> {
        self.arity.keys().filter(|p| !self.tables.contains_key(*p) && !self.given.contains(*p))
    }

    /// An error if the rules read relations that an earlier evaluation left on a device: only
    /// [`evaluate_from`] is given those.
    fn complete(&self) -> Res<()> {
        match self.given.first() {
            None => Ok(()),
            Some(p) => Err(format!("the rules read `{p}`, which another evaluation computed")),
        }
    }

    /// Whether the rules are what this module evaluates: known predicates with the right
    /// number of arguments, tables of constants, no rule for a table, and every variable
    /// of a head in its body.
    pub fn check(&self) -> Res<()> {
        for (p, types) in &self.types {
            if self.arity.get(p).is_some_and(|a| *a != types.len()) {
                return Err(format!("`{p}` has {} column types for {} columns", types.len(), self.arity[p]));
            }
        }
        for (p, rows) in &self.tables {
            let arity = *self.arity.get(p).ok_or(format!("the table `{p}` has no arity"))?;
            let constants = |row: &Vec<Term>| row.len() == arity && row.iter().all(Term::is_ground);
            let fit = match rows.as_rows() {
                Some(rows) => !in_parts(rows, |_, rows| rows.iter().all(constants)).contains(&false),
                None => rows.width(0) == arity && !rows.any_constant(|c| !c.is_ground()),
            };
            if !fit {
                return Err(format!("a row of `{p}` is not {arity} constants"));
            }
        }
        if let Some(p) =
            self.given.iter().find(|p| self.tables.contains_key(*p) || !self.arity.contains_key(*p))
        {
            return Err(format!("`{p}` is given, and is a table too or has no arity"));
        }
        for rule in &self.rules {
            if self.tables.contains_key(&rule.head.pred) {
                return Err(format!("a rule for the table `{}`", rule.head.pred));
            }
            if self.given.contains(&rule.head.pred) {
                return Err(format!("a rule for `{}`, which is given", rule.head.pred));
            }
            let mut bound = BTreeSet::new();
            if test_of(&rule.head.pred).is_some() {
                return Err(format!("a rule for the test `{}`", rule.head.pred));
            }
            if rule.head.negated {
                return Err(format!("the head of a rule of `{}` is negated", rule.head.pred));
            }
            for atom in rule.body.iter().chain([&rule.head]) {
                let head = std::ptr::eq(atom, &rule.head);
                if atom.aggregate.is_some() && (head || atom.negated) {
                    return Err(format!(
                        "an aggregate of a rule of `{}` is negated or the head",
                        rule.head.pred
                    ));
                }
                if computed_of(&atom.pred).is_some() {
                    if head || atom.negated || atom.args.len() != 3 {
                        return Err(format!(
                            "`{}` in a rule of `{}` is not a computation",
                            atom.pred, rule.head.pred
                        ));
                    }
                    for arg in &atom.args[..2] {
                        match arg {
                            Slot::Const(c) if !c.is_ground() => return Err(format!("`{c}` is no constant")),
                            Slot::Var(v) if !bound.contains(v) => {
                                return Err(format!(
                                    "`{}` in a rule of `{}` reads a variable that no atom before it binds",
                                    atom.pred, rule.head.pred
                                ));
                            }
                            _ => {}
                        }
                    }
                    match &atom.args[2] {
                        Slot::Var(v) => {
                            bound.insert(*v);
                        }
                        Slot::Const(c) if !c.is_ground() => return Err(format!("`{c}` is no constant")),
                        Slot::Const(_) => {}
                    }
                    continue;
                }
                if let Some(aggregate) = &atom.aggregate {
                    if aggregate.op > GREATEST {
                        return Err(format!("an aggregate of a rule of `{}` is not one", rule.head.pred));
                    }
                    let arity = *self.arity.get(&atom.pred).ok_or(format!("`{}` has no arity", atom.pred))?;
                    if atom.args.len() != arity {
                        return Err(format!(
                            "`{}` has {arity} arguments, not {}",
                            atom.pred,
                            atom.args.len()
                        ));
                    }
                    for arg in &atom.args {
                        match arg {
                            Slot::Const(c) if !c.is_ground() => return Err(format!("`{c}` is no constant")),
                            Slot::Var(v) if aggregate.tuple.contains(v) => {}
                            Slot::Var(v) if !bound.contains(v) => {
                                return Err(format!(
                                    "the group of an aggregate of a rule of `{}` has a variable that no atom before it binds",
                                    rule.head.pred
                                ));
                            }
                            _ => {}
                        }
                    }
                    // The tuple is bound in the atom only.
                    let elsewhere =
                        rule.body.iter().chain([&rule.head]).filter(|a| !std::ptr::eq(*a, atom)).any(|a| {
                            a.args
                                .iter()
                                .chain(a.aggregate.iter().map(|g| &g.result))
                                .any(|s| matches!(s, Slot::Var(v) if aggregate.tuple.contains(v)))
                        });
                    let in_atom = aggregate.tuple.iter().all(|v| atom.args.contains(&Slot::Var(*v)));
                    if elsewhere || !in_atom || bound.iter().any(|v| aggregate.tuple.contains(v)) {
                        return Err(format!(
                            "the tuple of an aggregate of a rule of `{}` is not bound in its atom only",
                            rule.head.pred
                        ));
                    }
                    match &aggregate.result {
                        Slot::Var(v) => {
                            bound.insert(*v);
                        }
                        Slot::Const(c) if !c.is_ground() => return Err(format!("`{c}` is no constant")),
                        Slot::Const(_) => {}
                    }
                    continue;
                }
                if atom.negated {
                    if test_of(&atom.pred).is_some() {
                        return Err(format!("the test `{}` is negated: write the inverse test", atom.pred));
                    }
                    let arity = *self.arity.get(&atom.pred).ok_or(format!("`{}` has no arity", atom.pred))?;
                    if atom.args.len() != arity {
                        return Err(format!(
                            "`{}` has {arity} arguments, not {}",
                            atom.pred,
                            atom.args.len()
                        ));
                    }
                    for arg in &atom.args {
                        match arg {
                            Slot::Const(c) if !c.is_ground() => return Err(format!("`{c}` is no constant")),
                            Slot::Var(v) if !bound.contains(v) => {
                                return Err(format!(
                                    "a negated atom of a rule of `{}` reads a variable that no atom before it binds",
                                    rule.head.pred
                                ));
                            }
                            _ => {}
                        }
                    }
                    continue;
                }
                if test_of(&atom.pred).is_some() {
                    if atom.args.len() != 2 {
                        return Err(format!("the test `{}` has two arguments", atom.pred));
                    }
                    for arg in &atom.args {
                        match arg {
                            Slot::Const(c) if !c.is_ground() => return Err(format!("`{c}` is no constant")),
                            Slot::Var(v) if !bound.contains(v) => {
                                return Err(format!(
                                    "a test of a rule of `{}` reads a variable that no atom before it binds",
                                    rule.head.pred
                                ));
                            }
                            _ => {}
                        }
                    }
                    continue;
                }
                let arity = *self.arity.get(&atom.pred).ok_or(format!("`{}` has no arity", atom.pred))?;
                if atom.args.len() != arity {
                    return Err(format!("`{}` has {arity} arguments, not {}", atom.pred, atom.args.len()));
                }
                for arg in &atom.args {
                    match arg {
                        Slot::Const(c) if !c.is_ground() => return Err(format!("`{c}` is no constant")),
                        Slot::Var(v) if std::ptr::eq(atom, &rule.head) && !bound.contains(v) => {
                            return Err(format!(
                                "a rule of `{}` has a head variable that its body does not bind",
                                rule.head.pred
                            ));
                        }
                        Slot::Var(v) => {
                            bound.insert(*v);
                        }
                        Slot::Const(_) => {}
                    }
                }
            }
        }
        Ok(())
    }
}

/// What a column holds on the device.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub(crate) enum Kind {
    /// The rank of the constant in the dictionary.
    Rank,
    /// The number itself, `n + 2³¹` (*typed columns*).
    Int,
}

/// The kinds of the columns of `p`, by its column types.
fn kinds(rules: &Rules, p: &Symbol) -> Vec<Kind> {
    match rules.types.get(p) {
        Some(types) => types.iter().map(|t| if *t == Ty::Int { Kind::Int } else { Kind::Rank }).collect(),
        None => vec![Kind::Rank; rules.arity.get(p).copied().unwrap_or(0)],
    }
}

/// Whether the constant can stand at the argument `j` of `p` on a device: a number may have no code.
pub(crate) fn has_code(rules: &Rules, p: &Symbol, j: usize, c: &Term) -> bool {
    kinds(rules, p).get(j) != Some(&Kind::Int) || matches!(int_code(c), Ok(Some(_)))
}

/// The offset of a number's code: `n + 2³¹` is at least zero for `n ≥ −2³¹`.
const INT_OFFSET: i64 = 1 << 31;

/// The code of a number in a column of type `int`, if it has one: the numbers from −2³¹
/// to 2³¹ − 2. `Err` for a constant that is no integer, which typing excludes.
fn int_code(c: &Term) -> Res<Option<u32>> {
    let Term::Int(n) = c else {
        return Err(format!("`{c}` stands in a column of type `int`"));
    };
    Ok(n.small().and_then(small_code))
}

/// The same for a number of 64 bits.
#[inline]
fn small_code(n: i64) -> Option<u32> {
    n.checked_add(INT_OFFSET).filter(|v| (0..i64::from(NONE)).contains(v)).map(|v| v as u32)
}

/// The number of a code in a column of type `int`.
fn int_of(code: u32) -> Term {
    Term::Int(Integer::from(i64::from(code) - INT_OFFSET))
}

/// Codes and constants of one evaluation, or of one store: the dictionary of the ranks, and
/// the numbers.
#[derive(Clone)]
pub(crate) struct Coding {
    pub(crate) dictionary: Arc<Dictionary>,
}

impl Coding {
    /// The code of `c` in a column of the kind, if it has one.
    pub(crate) fn code(&self, kind: Kind, c: &Term) -> Res<Option<u32>> {
        match kind {
            Kind::Rank => Ok(self.dictionary.code(c)),
            Kind::Int => int_code(c),
        }
    }

    /// Whether the codes of the other are the codes of this one.
    pub(crate) fn same_as(&self, other: &Coding) -> bool {
        Arc::ptr_eq(&self.dictionary, &other.dictionary)
    }

    /// The constant of a code in a column of the kind, if the code is one.
    pub(crate) fn read(&self, kind: Kind, code: u32) -> Option<Cow<'_, Term>> {
        match kind {
            Kind::Rank => self.dictionary.constant(code).map(Cow::Borrowed),
            Kind::Int if code != NONE => Some(Cow::Owned(int_of(code))),
            Kind::Int => None,
        }
    }
}

/// A relation as an evaluation leaves it on its device: distinct rows, ascending, as columns
/// of codes after a column of zeros (the layout of every table of this module), and what the
/// codes are codes of. A copy shares both.
pub struct Columns<B> {
    pub(crate) data: Arc<B>,
    pub(crate) rows: usize,
    pub(crate) kinds: Vec<Kind>,
    pub(crate) dictionary: Arc<Dictionary>,
}

impl<B> Clone for Columns<B> {
    fn clone(&self) -> Self {
        Columns {
            kinds: self.kinds.clone(),
            data: self.data.clone(),
            dictionary: self.dictionary.clone(),
            ..*self
        }
    }
}

impl<B> Columns<B> {
    /// The number of its rows.
    pub fn rows(&self) -> usize {
        self.rows
    }

    /// Its elements on the device, column by column, the zeros first.
    pub fn data(&self) -> &B {
        &self.data
    }

    /// The number of elements it has on the device.
    pub fn size(&self) -> usize {
        (1 + self.kinds.len()) * self.rows
    }

    /// The dictionary of its ranks. It has the constants that the relation was computed from,
    /// also those that are in none of its rows.
    pub fn dictionary(&self) -> &Arc<Dictionary> {
        &self.dictionary
    }

    fn ranked(&self) -> bool {
        self.kinds.contains(&Kind::Rank)
    }
}

type Relations = BTreeMap<Symbol, BTreeSet<Vec<Term>>>;

/// Every way to satisfy the atoms from `at` on, with the variables bound so far.
fn satisfy(
    body: &[Atom],
    at: usize,
    env: &mut Vec<Option<Term>>,
    relations: &Relations,
    found: &mut dyn FnMut(&[Option<Term>]),
) {
    let Some(atom) = body.get(at) else { return found(env) };
    // A variable bound to `c`, or checked against it; then the atoms after.
    let mut bind = |slot: &Slot, c: Term, env: &mut Vec<Option<Term>>| match slot {
        Slot::Const(d) => {
            if *d == c {
                satisfy(body, at + 1, env, relations, found);
            }
        }
        Slot::Var(v) => match env[*v].clone() {
            Some(bound) => {
                if bound == c {
                    satisfy(body, at + 1, env, relations, found);
                }
            }
            None => {
                env[*v] = Some(c);
                satisfy(body, at + 1, env, relations, found);
                env[*v] = None;
            }
        },
    };
    if computed_of(&atom.pred).is_some() {
        let value = |s: &Slot| match s {
            Slot::Const(c) => Some(c.clone()),
            Slot::Var(v) => env[*v].clone(),
        };
        let (Some(a), Some(b)) = (value(&atom.args[0]), value(&atom.args[1])) else { return };
        let builtin = streamlog_core::builtin(atom.pred.as_str()).expect("a built-in");
        // A division by zero has no completion (§1.8).
        for out in builtin.completions(&[a, b]).unwrap_or_default() {
            if let Some(c) = out.into_iter().next() {
                bind(&atom.args[2], c, env);
            }
        }
        return;
    }
    if let Some(aggregate) = &atom.aggregate {
        // The distinct tuples of the rows that fit the atom under the group (S-AGG).
        let mut tuples: BTreeSet<Vec<Term>> = BTreeSet::new();
        for row in relations.get(&atom.pred).into_iter().flatten() {
            let mut local = env.clone();
            let fits = atom.args.iter().zip(row).all(|(arg, value)| match arg {
                Slot::Const(c) => c == value,
                Slot::Var(v) => match &local[*v] {
                    Some(bound) => bound == value,
                    None => {
                        local[*v] = Some(value.clone());
                        true
                    }
                },
            });
            if fits {
                tuples.insert(
                    aggregate.tuple.iter().map(|v| local[*v].clone().expect("bound by the atom")).collect(),
                );
            }
        }
        let kind = match aggregate.op {
            COUNT => streamlog_core::AggKind::Count,
            SUM => streamlog_core::AggKind::Sum,
            LEAST => streamlog_core::AggKind::Min,
            _ => streamlog_core::AggKind::Max,
        };
        let tuples: Vec<Vec<Term>> = tuples.into_iter().collect();
        if let Ok(Some(value)) = kind.apply(None, &tuples) {
            bind(&aggregate.result, value, env);
        }
        return;
    }
    if atom.negated {
        let row: Option<Vec<Term>> = atom
            .args
            .iter()
            .map(|s| match s {
                Slot::Const(c) => Some(c.clone()),
                Slot::Var(v) => env[*v].clone(),
            })
            .collect();
        if row.is_some_and(|row| !relations.get(&atom.pred).is_some_and(|rows| rows.contains(&row))) {
            satisfy(body, at + 1, env, relations, found);
        }
        return;
    }
    if let Some(op) = test_of(&atom.pred) {
        let value = |s: &Slot| match s {
            Slot::Const(c) => Some(c.clone()),
            Slot::Var(v) => env[*v].clone(),
        };
        if let (Some(a), Some(b)) = (value(&atom.args[0]), value(&atom.args[1])) {
            if holds(op, canon_cmp(&a, &b)) {
                satisfy(body, at + 1, env, relations, found);
            }
        }
        return;
    }
    for row in relations.get(&atom.pred).into_iter().flatten() {
        let before = env.clone();
        let fits = atom.args.iter().zip(row).all(|(arg, value)| match arg {
            Slot::Const(c) => c == value,
            Slot::Var(v) => match &env[*v] {
                Some(bound) => bound == value,
                None => {
                    env[*v] = Some(value.clone());
                    true
                }
            },
        });
        if fits {
            satisfy(body, at + 1, env, relations, found);
        }
        *env = before;
    }
}

fn variables(rule: &Rule) -> usize {
    let all = rule
        .body
        .iter()
        .chain([&rule.head])
        .flat_map(|a| a.args.iter().chain(a.aggregate.iter().map(|g| &g.result)));
    all.filter_map(|s| if let Slot::Var(v) = s { Some(v + 1) } else { None }).max().unwrap_or(0)
}

fn ascending(rows: BTreeSet<Vec<Term>>) -> Vec<Vec<Term>> {
    let mut rows: Vec<Vec<Term>> = rows.into_iter().collect();
    rows.sort_by(|a, b| tuple_cmp(a, b));
    rows
}

/// The stratum of every derived predicate: the least numbers with `s(p) ≥ s(q)` where a
/// rule for `p` has an atom on `q`, and `s(p) > s(q)` where that atom is negated or under
/// an aggregate (§1.6).
/// Without negated atoms every stratum is 0. An error if there are none: a negated atom on
/// a predicate that depends on the rule's own.
pub fn strata(rules: &Rules) -> Res<BTreeMap<Symbol, usize>> {
    let mut strata: BTreeMap<Symbol, usize> = rules.derived().map(|p| (p.clone(), 0)).collect();
    let most = strata.len();
    loop {
        let mut changed = false;
        for rule in &rules.rules {
            for atom in &rule.body {
                let Some(&below) = strata.get(&atom.pred) else { continue };
                // A negated atom and an aggregate read their relation complete (§3.6).
                let need = below + usize::from(atom.negated || atom.aggregate.is_some());
                let head = strata
                    .get_mut(&rule.head.pred)
                    .ok_or(format!("`{}` is no derived predicate", rule.head.pred))?;
                if *head < need {
                    if need > most {
                        return Err(format!(
                            "`{}` depends on its own negation: the rules are not stratified",
                            rule.head.pred
                        ));
                    }
                    *head = need;
                    changed = true;
                }
            }
        }
        if !changed {
            return Ok(strata);
        }
    }
}

/// The definition: the strata one after the other, each by `T_p` iterated until nothing is
/// added, with the strata below complete (the perfect model of §3.6; without negated atoms
/// one stratum, the least model). The derived predicates with their rows, ascending in the
/// canonical order.
pub fn naive(rules: &Rules) -> Res<BTreeMap<Symbol, Vec<Vec<Term>>>> {
    rules.check()?;
    rules.complete()?;
    let strata = strata(rules)?;
    let mut relations: Relations =
        rules.tables.iter().map(|(p, rows)| (p.clone(), rows.to_rows().into_iter().collect())).collect();
    for p in rules.derived() {
        relations.insert(p.clone(), BTreeSet::new());
    }
    for stratum in 0..=strata.values().max().copied().unwrap_or(0) {
        naive_stratum(rules, &strata, stratum, &mut relations);
    }
    Ok(rules.derived().map(|p| (p.clone(), ascending(relations.remove(p).unwrap_or_default()))).collect())
}

/// `T_p` of the rules of one stratum, iterated until nothing is added.
fn naive_stratum(rules: &Rules, strata: &BTreeMap<Symbol, usize>, stratum: usize, relations: &mut Relations) {
    loop {
        let mut added: Vec<(Symbol, Vec<Term>)> = Vec::new();
        for rule in rules.rules.iter().filter(|r| strata.get(&r.head.pred) == Some(&stratum)) {
            let mut env = vec![None; variables(rule)];
            satisfy(&rule.body, 0, &mut env, relations, &mut |env| {
                let row: Vec<Term> = rule
                    .head
                    .args
                    .iter()
                    .map(|arg| match arg {
                        Slot::Const(c) => c.clone(),
                        Slot::Var(v) => env[*v].clone().expect("checked: the body binds it"),
                    })
                    .collect();
                if !relations[&rule.head.pred].contains(&row) {
                    added.push((rule.head.pred.clone(), row));
                }
            });
        }
        if added.is_empty() {
            return;
        }
        for (p, row) in added {
            relations.get_mut(&p).expect("a derived predicate").insert(row);
        }
    }
}

// -- on a device ------------------------------------------------------------------------

/// A table on the device: `cols` columns of `rows` elements, the first of them zeros.
struct Table<D: Device> {
    data: Arc<D::Buffer>,
    rows: usize,
    cols: usize,
    /// The rows are known to ascend lexicographically (some may be equal): then nobody sorts them. Every relation
    /// that is held does, and so do its first columns, and what is left of it when rows are taken out.
    ascending: bool,
}

impl<D: Device> Clone for Table<D> {
    fn clone(&self) -> Self {
        Table { data: self.data.clone(), ..*self }
    }
}

/// What an evaluation on a device gives.
#[derive(Clone, Debug, Default)]
pub struct Evaluation {
    /// The derived predicates with their rows, ascending in the canonical order; as the codes
    /// that the device gave, all of one dictionary.
    pub ext: Extensions,
    /// The tables of the rules, by the same codes.
    pub tables: Extensions,
    /// The rounds, summed over the components; the last round of each added nothing.
    pub rounds: usize,
    /// The head rows that the rules derived, before the ones already known were removed:
    /// the logical inferences of the evaluation.
    pub inferences: u64,
    /// What each component did, in the order they were evaluated (`streamlog plan`).
    pub components: Vec<ComponentReport>,
}

impl Evaluation {
    /// The rows of the derived predicates, as terms.
    pub fn rows(&self) -> BTreeMap<Symbol, Vec<Vec<Term>>> {
        self.ext.iter().map(|(p, t)| (p.clone(), t.rows())).collect()
    }
}

/// Two evaluations are equal if they computed the same relations in the same rounds with
/// the same inferences; the reports, which hold times, are not compared.
impl PartialEq for Evaluation {
    fn eq(&self, other: &Self) -> bool {
        (&self.ext, self.rounds, self.inferences) == (&other.ext, other.rounds, other.inferences)
    }
}

impl Eq for Evaluation {}

/// One round of the semi-naive iteration of a component.
#[derive(Clone, Debug, Default)]
pub struct RoundReport {
    /// The rows each predicate of the component gained in the round.
    pub added: Vec<(Symbol, usize)>,
    /// The head rows the rules derived in the round, new or not.
    pub inferences: u64,
    /// How long the round took, on the device and the host together.
    pub time: std::time::Duration,
}

/// A component of the derived predicates as it was evaluated: its predicates, the site it
/// ran on (an index into the sites, 0 on a single device), and its rounds, the last of
/// which added nothing.
#[derive(Clone, Debug, Default)]
pub struct ComponentReport {
    pub preds: Vec<Symbol>,
    pub site: usize,
    pub rounds: Vec<RoundReport>,
    /// Its moves between sites: after how many rounds, and to which one. `site` is where the
    /// last round was computed.
    pub moves: Vec<(usize, usize)>,
    /// The dense plan, if the component took it (A8).
    pub dense: Option<DenseReport>,
    /// Its evaluation value by value, if it was evaluated so. The time of all rounds after the first is
    /// that of the second then: a value goes through all of them before the next one begins.
    pub apart: Option<ApartReport>,
    /// Whether it was evaluated row by row from the second round on.
    pub by_rows: bool,
    /// Whether it was evaluated by indices from the second round on.
    pub by_index: bool,
}

/// The evaluation of a component for each value of the argument that its recursive rules keep, as it ran.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct ApartReport {
    /// The argument, 0 or 1.
    pub argument: usize,
    /// How many values of it have rows.
    pub values: usize,
    /// About how long that takes, in nanoseconds, by the rows and the inferences that there were: the same on every run.
    pub took: u64,
    /// The same for the whole recursion, by a sample, where [`Rules::weigh`] asks for it: from each constant that
    /// a step leads from. `u64::MAX` if it would have more rows than a table may have.
    pub whole: Option<u64>,
}

/// The plan that a component took instead of joins.
enum Took {
    Dense(DenseReport),
    Apart(ApartReport),
    Rows,
    Index,
}

/// The dense plan of a component as it ran (A8).
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct DenseReport {
    /// The size of the domain: the matrices are `n × n`.
    pub n: usize,
    /// The rounds that were joins, before it was taken.
    pub from: usize,
    /// The devices of its products: the component's own, or those of the [`Multipliers`] that
    /// computed some of them, separated by commas. Empty if all were computed on the host, as they
    /// are where the first matrix is small or has few bits.
    pub products: String,
}

/// An atom of a rule, ready for the device.
#[derive(Clone)]
struct Step {
    pred: Symbol,
    /// Per argument its condition: kind and value (a code, or the column it must equal).
    pattern: Vec<(u32, u32)>,
    /// The distinct variables, each with the column of its first occurrence.
    vars: Vec<(usize, usize)>,
    /// An anti-join: the rows so far whose values at `vars` are no row that fits.
    negated: bool,
    /// An aggregate over the rows that fit (`reduce`).
    aggregate: Option<AggStep>,
}

/// An aggregate of a rule, ready for the device.
#[derive(Clone)]
struct AggStep {
    op: u32,
    /// The variable or the code of the value.
    result: HeadSlot,
    /// The variables of the tuple, bound in the atom only.
    tuple: Vec<usize>,
    /// The atom has a constant that no row has: it fits no row.
    empty: bool,
}

/// A computation of a rule (`arith`), applied after the step `at`, the last atom before
/// it: the result of `op` on two operands goes to a new variable, or is compared with a
/// bound one or a code.
struct Compute {
    op: u32,
    left: Operand,
    right: Operand,
    out: HeadSlot,
    at: usize,
}

/// What a rule does to its rows after a step, in the order of the body.
enum Post {
    Test(Check),
    Compute(Compute),
}

impl Post {
    fn at(&self) -> usize {
        match self {
            Post::Test(c) => c.at,
            Post::Compute(c) => c.at,
        }
    }

    fn reads(&self, v: usize) -> bool {
        let operands = match self {
            Post::Test(c) => [&c.left, &c.right],
            Post::Compute(c) => [&c.left, &c.right],
        };
        let out = matches!(self, Post::Compute(Compute { out: HeadSlot::Var(w), .. }) if *w == v);
        out || operands.iter().any(|o| matches!(o, Operand::Var(w) if *w == v))
    }
}

#[derive(Clone)]
enum HeadSlot {
    Var(usize),
    Code(u32),
}

/// An operand of a test: a variable of the rule, or a code.
#[derive(Clone)]
enum Operand {
    Var(usize),
    Code(u32),
}

/// A test of a rule, applied after the step `at` (the last atom that binds a variable of
/// it).
#[derive(Clone)]
struct Check {
    op: u32,
    left: Operand,
    right: Operand,
    at: usize,
}

struct Compiled {
    head: Symbol,
    slots: Vec<HeadSlot>,
    steps: Vec<Step>,
    posts: Vec<Post>,
}

impl Compiled {
    /// The atoms on predicates of its component. A negated atom reads a component below, complete
    /// (`evaluate_spread_within` refuses one inside its own).
    fn inside(&self, preds: &[Symbol]) -> Vec<usize> {
        let reads = |s: &Step| !s.negated && s.aggregate.is_none() && preds.contains(&s.pred);
        (0..self.steps.len()).filter(|i| reads(&self.steps[*i])).collect()
    }
}

/// The most rows a table may have on the device during an evaluation. What bounds a table is
/// its elements, those of the column of zeros among them: a buffer, a grid and every offset in
/// the kernels are 32-bit numbers, and [`fits`] sees to it that rows times columns is one. So a
/// relation of two columns may have 1,431,655,764 rows, and where a device has no memory for
/// what a step makes of them, its allocation fails and says so.
pub const MAX_ROWS: usize = u32::MAX as usize - 1;

/// A question that a join with more than so many pairs asks.
type Asks<'d> = (usize, &'d dyn Fn() -> Res<bool>);

/// The steps of an evaluation. A relation may have many millions of rows, and a step makes
/// several buffers of its length; so a step takes its tables by value where the caller is done
/// with them, and gives each back as soon as it has read it.
struct Evaluator<'d, D: Device> {
    device: &'d D,
    limit: usize,
    inferences: u64,
    /// The pairs that a join may have. One with more is [`TOO_LARGE`]: there is a better way then.
    most: usize,
    /// A join with more pairs than this asks first whether the round derives most rows several times ([`derived_often`]), and is [`TOO_LARGE`] if it does. It
    /// asks once in a round.
    doubt: Cell<Option<Asks<'d>>>,
    /// For a sample: one of so many values only, of the variable of a rule's head that its atoms bind first.
    part: Option<u32>,
}

impl<'d, D: Device> Evaluator<'d, D> {
    fn new(device: &'d D, limit: usize) -> Evaluator<'d, D> {
        Evaluator { device, limit, inferences: 0, most: usize::MAX, doubt: Cell::new(None), part: None }
    }

    /// Whether a table of this size may be made on the device, while the step holds `beside`
    /// more elements for each of its rows.
    fn sized(&self, rows: usize, cols: usize, beside: usize) -> Res<()> {
        fits(rows, cols, self.limit)?;
        affordable(self.device, rows, cols, cols + beside)
    }

    /// No rows of a predicate with so many columns.
    fn empty(&self, arity: usize) -> Res<Table<D>> {
        Ok(self.table_that(true, self.device.upload(&[])?, 0, 1 + arity))
    }

    fn table(&self, data: D::Buffer, rows: usize, cols: usize) -> Table<D> {
        Table { data: Arc::new(data), rows, cols, ascending: rows <= 1 }
    }

    /// The same, whose rows ascend if `ascending` says so.
    fn table_that(&self, ascending: bool, data: D::Buffer, rows: usize, cols: usize) -> Table<D> {
        Table { ascending: ascending || rows <= 1, ..self.table(data, rows, cols) }
    }

    /// Whether the rows of the table ascend. In a build with debug assertions, as the tests are, one of
    /// no great length is looked at: an error if they do not, and were said to.
    fn trusted(&self, t: &Table<D>) -> Res<bool> {
        if !cfg!(debug_assertions) || !t.ascending || t.rows > 1 << 16 {
            return Ok(t.ascending);
        }
        let data = self.device.download(&t.data, t.rows * t.cols)?;
        let row = |i: usize| (0..t.cols).map(move |j| j * t.rows + i).map(|k| data[k]);
        if (1..t.rows).all(|i| row(i - 1).le(row(i))) {
            Ok(true)
        } else {
            Err("the rows of a table that is to ascend do not".into())
        }
    }

    /// The table with these of its columns, after the zeros. Its first columns, in their order,
    /// are the beginning of its buffer: they need no copy.
    fn columns(&self, t: &Table<D>, cols: &[usize]) -> Res<Table<D>> {
        if cols.len() < t.cols && cols.iter().copied().eq(1..1 + cols.len()) {
            return Ok(Table { cols: 1 + cols.len(), ..t.clone() });
        }
        let mut parts = vec![(&*t.data, 0, t.rows)];
        parts.extend(cols.iter().map(|j| (&*t.data, j * t.rows, t.rows)));
        Ok(self.table(self.device.assemble(&parts)?, t.rows, 1 + cols.len()))
    }

    /// The rows at the indices that are flagged.
    fn flagged(&self, t: &Table<D>, flags: &D::Buffer) -> Res<Table<D>> {
        let (positions, found) = self.device.scan(flags, t.rows)?;
        if found == t.rows {
            return Ok(t.clone());
        }
        self.sized(found, t.cols, 1)?;
        let index = self.device.compact(flags, &positions, t.rows, found)?;
        drop(positions);
        let data = self.device.gather(&t.data, t.rows, t.cols, &index, found)?;
        Ok(self.table_that(t.ascending, data, found, t.cols))
    }

    /// The first row of every run of equal rows of a table in lexicographic order: its distinct
    /// rows.
    fn distinct(&self, sorted: Table<D>) -> Res<Table<D>> {
        let first = self.device.unique(&sorted.data, sorted.rows, sorted.cols)?;
        self.flagged(&sorted, &first)
    }

    /// The rows of the relation that fit the atom, as columns of its distinct variables.
    fn select(&self, t: &Table<D>, step: &Step) -> Res<Table<D>> {
        let cols: Vec<usize> = step.vars.iter().map(|(_, col)| *col).collect();
        if t.rows == 0 || step.pattern.iter().all(|(kind, _)| *kind == ANY) {
            return self.columns(t, &cols);
        }
        // One request over all the rows of the table (see `device`, *Plans*).
        let (rows, pattern_at) = (t.rows as u32, 8u32);
        let projection_at = pattern_at + 3 * t.cols as u32;
        let mut plan = vec![1, 0, 0, rows, pattern_at, t.cols as u32, projection_at, cols.len() as u32];
        plan.extend([0, ANY, 0]);
        for (j, (kind, value)) in step.pattern.iter().enumerate() {
            let value = if *kind == SAME { value * rows } else { *value };
            plan.extend([(1 + j as u32) * rows, *kind, value]);
        }
        plan.extend(cols.iter().map(|j| *j as u32 * rows));
        let plan = self.device.upload(&plan)?;
        let flags = self.device.matches(&t.data, &plan, t.rows)?;
        let (positions, found) = self.device.scan(&flags, t.rows)?;
        let pairs = self.device.compact(&flags, &positions, t.rows, found)?;
        drop((flags, positions));
        let data = self.device.project(&t.data, &plan, &pairs, found, cols.len())?;
        // These are all columns but those that are the same in every row or repeat one before: the rows ascend by
        // them if they did.
        Ok(self.table_that(t.ascending, data, found, 1 + cols.len()))
    }

    /// The head rows of one evaluation of a rule: `sources` are the relations its atoms
    /// read. `None` if there are none.
    fn fire(&mut self, rule: &Compiled, sources: &[&Table<D>]) -> Res<Option<Table<D>>> {
        // The rows so far, and the variable of each column after the zeros.
        let mut acc: Option<(Table<D>, Vec<usize>)> = None;
        for (i, (step, source)) in rule.steps.iter().zip(sources).enumerate() {
            // What a later atom or the head still needs. A later aggregate whose result is
            // bound here compares its value with it (S-AGG unifies the destination), so its
            // result counts as a use: dropped, the variable would be bound anew.
            let needed = |v: usize| {
                rule.slots.iter().any(|s| matches!(s, HeadSlot::Var(h) if *h == v))
                    || rule.steps[i + 1..].iter().any(|s| {
                        s.vars.iter().any(|(w, _)| *w == v)
                            || matches!(&s.aggregate, Some(a) if matches!(a.result, HeadSlot::Var(r) if r == v))
                    })
                    || rule.posts.iter().any(|c| c.at() >= i && c.reads(v))
            };
            let selected = match &step.aggregate {
                Some(a) if a.empty => self.columns(&self.table(self.device.upload(&[])?, 0, 1), &[])?,
                _ => self.select(source, step)?,
            };
            if let Some(aggregate) = &step.aggregate {
                if !self.aggregated(&mut acc, (source, selected), step, aggregate, &needed)?
                    || !self.posted(rule, i, &mut acc)?
                {
                    return Ok(None);
                }
                continue;
            }
            if step.negated {
                if !self.without(&mut acc, selected, step)? || !self.posted(rule, i, &mut acc)? {
                    return Ok(None);
                }
                continue;
            }
            let vars: Vec<usize> = step.vars.iter().map(|(v, _)| *v).collect();
            acc = self.joined(acc.take(), selected, &vars, &needed)?;
            if !self.parted(rule, i, &mut acc)? || !self.posted(rule, i, &mut acc)? {
                return Ok(None);
            }
        }

        let head = match acc {
            // No atoms: the head is one row of constants.
            None => {
                let mut row = vec![0];
                for slot in &rule.slots {
                    match slot {
                        HeadSlot::Code(c) => row.push(*c),
                        HeadSlot::Var(_) => return Err("a head variable without a body".into()),
                    }
                }
                self.table(self.device.upload(&row)?, 1, row.len())
            }
            // The rows as they are, if the head has their variables from the first on.
            Some((rows, vars))
                if rule
                    .slots
                    .iter()
                    .enumerate()
                    .all(|(k, slot)| matches!(slot, HeadSlot::Var(v) if vars.get(k) == Some(v))) =>
            {
                Table { cols: 1 + rule.slots.len(), ..rows }
            }
            Some((rows, vars)) => {
                // A head may have more columns than the rows it is made from.
                self.sized(rows.rows, 1 + rule.slots.len(), 0)?;
                // A column of the rows for a variable, a new column for a constant.
                let constants: Vec<Option<D::Buffer>> = rule
                    .slots
                    .iter()
                    .map(|slot| match slot {
                        HeadSlot::Code(c) => self.device.upload(&vec![*c; rows.rows]).map(Some),
                        HeadSlot::Var(_) => Ok(None),
                    })
                    .collect::<Res<_>>()?;
                let mut parts = vec![(&*rows.data, 0, rows.rows)];
                for (slot, constant) in rule.slots.iter().zip(&constants) {
                    parts.push(match (slot, constant) {
                        (HeadSlot::Var(v), _) => {
                            let col =
                                1 + vars.iter().position(|w| w == v).ok_or("a head variable was dropped")?;
                            (&*rows.data, col * rows.rows, rows.rows)
                        }
                        (HeadSlot::Code(_), Some(buffer)) => (buffer, 0, rows.rows),
                        (HeadSlot::Code(_), None) => return Err("a constant column is missing".into()),
                    });
                }
                self.table(self.device.assemble(&parts)?, rows.rows, 1 + rule.slots.len())
            }
        };
        self.inferences += head.rows as u64;
        Ok(Some(head))
    }

    /// Keeps of the rows so far those for the sample, if this is to be one and step `i` is the first with a variable of the head; `false` if no row is left.
    fn parted(&self, rule: &Compiled, i: usize, acc: &mut Option<(Table<D>, Vec<usize>)>) -> Res<bool> {
        let Some((rows, vars)) = acc.as_mut() else { return Ok(false) };
        let Some(part) = self.part else { return Ok(true) };
        let of_head = |step: &Step| {
            rule.slots.iter().find_map(|slot| match slot {
                HeadSlot::Var(v) => step.vars.iter().any(|(w, _)| w == v).then_some(*v),
                HeadSlot::Code(_) => None,
            })
        };
        if let (None, Some(v)) = (rule.steps[..i].iter().find_map(of_head), of_head(&rule.steps[i])) {
            let (right, out) = (Operand::Code(ZERO + part), HeadSlot::Code(ZERO + part / 2));
            self.computed(rows, vars, &Compute { op: MOD, left: Operand::Var(v), right, out, at: i })?;
        }
        Ok(rows.rows > 0)
    }

    /// The rows so far joined with `right`, whose columns after the zeros are the variables
    /// `vars`, on the variables they share; only the columns of variables that are
    /// `needed` stay. Without rows so far, `right` itself. `None` if no row is left.
    fn joined(
        &self,
        acc: Option<(Table<D>, Vec<usize>)>,
        right: Table<D>,
        vars: &[usize],
        needed: &dyn Fn(usize) -> bool,
    ) -> Res<Option<(Table<D>, Vec<usize>)>> {
        if right.rows == 0 {
            return Ok(None);
        }
        let Some((left, left_vars)) = acc else {
            let keep: Vec<usize> = (0..vars.len()).filter(|k| needed(vars[*k])).collect();
            let kept = self.columns(&right, &keep.iter().map(|k| k + 1).collect::<Vec<_>>())?;
            return Ok(Some((kept, keep.iter().map(|k| vars[*k]).collect())));
        };
        let column = |of: &[usize], v: usize| 1 + of.iter().position(|w| *w == v).expect("a variable of it");
        let of = |t: &Table<D>, vars: &[usize], chosen: &[usize]| {
            self.columns(t, &chosen.iter().map(|v| column(vars, *v)).collect::<Vec<_>>())
        };
        // The key: the variables on both sides, as columns in the same order, that of the right side: its
        // first columns ascend if its rows do.
        let shared: Vec<usize> = vars.iter().copied().filter(|v| left_vars.contains(v)).collect();
        let pairs = {
            let (a, b) = (of(&left, &left_vars, &shared)?, of(&right, vars, &shared)?);
            let ascending = self.trusted(&b)?;
            let joined =
                |most| self.device.join_most((&a.data, a.rows), (&b.data, b.rows), a.cols, ascending, most);
            match self.doubt.get() {
                None => joined(self.most)?,
                Some((some, often)) => match joined(some.min(self.most))? {
                    None if some < self.most => {
                        self.doubt.set(None);
                        if often()? { None } else { joined(self.most)? }
                    }
                    pairs => pairs,
                },
            }
        };
        let (rows_left, rows_right, total) =
            pairs.ok_or_else(|| format!("a join of more than {} pairs is {TOO_LARGE}", self.most))?;
        if total == 0 {
            return Ok(None);
        }
        let keep_left: Vec<usize> = left_vars.iter().copied().filter(|v| needed(*v)).collect();
        let keep_right: Vec<usize> =
            vars.iter().copied().filter(|v| !left_vars.contains(v) && needed(*v)).collect();
        let cols = 1 + keep_left.len() + keep_right.len();
        // Two sides are put together from what was taken of each, in the place of the numbers.
        self.sized(total, cols, if keep_right.is_empty() { 0 } else { cols - 1 })?;
        // The rows of one side at the indices, with the columns that stay.
        let taken = |t: Table<D>, vars: &[usize], keep: &[usize], index: D::Buffer| -> Res<D::Buffer> {
            let from = of(&t, vars, keep)?;
            drop(t);
            self.device.gather(&from.data, from.rows, from.cols, &index, total)
        };
        let mut data = taken(left, &left_vars, &keep_left, rows_left)?;
        if !keep_right.is_empty() {
            let gathered = taken(right, vars, &keep_right, rows_right)?;
            data = self.device.assemble(&[
                (&data, 0, (1 + keep_left.len()) * total),
                (&gathered, total, keep_right.len() * total),
            ])?;
        }
        Ok(Some((self.table(data, total, cols), keep_left.into_iter().chain(keep_right).collect())))
    }

    /// An aggregate, with `selected` the rows of its relation `source` that fit its atom: the
    /// distinct (group, tuple) rows, reduced per group (`reduce`); for a count and a sum,
    /// the groups of the rows so far that no row has get 0 (`difference`); the value then
    /// joins the rows so far on the group, or is compared with the variable or the code of
    /// the result. `false` if no row is left.
    fn aggregated(
        &self,
        acc: &mut Option<(Table<D>, Vec<usize>)>,
        (source, selected): (&Table<D>, Table<D>),
        step: &Step,
        aggregate: &AggStep,
        needed: &dyn Fn(usize) -> bool,
    ) -> Res<bool> {
        let vars: Vec<usize> = step.vars.iter().map(|(v, _)| *v).collect();
        let group: Vec<usize> = vars.iter().copied().filter(|v| !aggregate.tuple.contains(v)).collect();
        let column = |of: &[usize], v: usize| 1 + of.iter().position(|w| *w == v).expect("a variable of it");
        let cols: Vec<usize> = group.iter().chain(&aggregate.tuple).map(|v| column(&vars, *v)).collect();
        let grouped = self.columns(&selected, &cols)?;
        drop(selected);
        // The whole relation, with its columns where they are, has each row once already. To look for others takes two numbers
        // for each row, almost as much memory as the relation itself.
        let whole = Arc::ptr_eq(&grouped.data, &source.data)
            && (grouped.rows, grouped.cols) == (source.rows, source.cols)
            && self.trusted(&grouped)?;
        let distinct = if whole { grouped } else { self.distinct(self.sorted(grouped)?)? };
        let keys = 1 + group.len();
        let (data, groups) =
            self.device.reduce(&distinct.data, distinct.rows, distinct.cols, keys, aggregate.op, keys)?;
        drop(distinct);
        self.sized(groups, keys + 1, 0)?;
        let mut reduced = self.table(data, groups, keys + 1);
        if aggregate.op == COUNT || aggregate.op == SUM {
            let wanted = match acc.as_ref() {
                Some((rows, of)) => {
                    self.columns(rows, &group.iter().map(|v| column(of, *v)).collect::<Vec<_>>())?
                }
                None => self.table(self.device.upload(&[0])?, 1, 1),
            };
            let wanted = self.distinct(self.sorted(wanted)?)?;
            let have = self.columns(&reduced, &(1..keys).collect::<Vec<_>>())?;
            let flags = self.device.difference(&wanted.data, wanted.rows, &have.data, have.rows, keys)?;
            let missing = self.flagged(&wanted, &flags)?;
            if missing.rows > 0 {
                let zeros = self.device.upload(&vec![ZERO; missing.rows])?;
                let padded = self.table(
                    self.device
                        .assemble(&[(&missing.data, 0, keys * missing.rows), (&zeros, 0, missing.rows)])?,
                    missing.rows,
                    keys + 1,
                );
                reduced = self.union(vec![reduced, padded], keys + 1)?;
            }
        }
        // The value as the result: a new variable, or compared with a bound one or a code.
        let compared = |other: [u32; 2]| -> Res<Table<D>> {
            let list = [EQ, COLUMN, keys as u32, other[0], other[1]];
            let flags = self.device.filter(&reduced.data, reduced.rows, reduced.cols, &list)?;
            let same = self.flagged(&reduced, &flags)?;
            self.columns(&same, &(1..keys).collect::<Vec<_>>())
        };
        let (right, right_vars) = match &aggregate.result {
            HeadSlot::Code(code) => (compared([CODE, *code])?, group.clone()),
            HeadSlot::Var(v) if group.contains(v) => {
                (compared([COLUMN, column(&group, *v) as u32])?, group.clone())
            }
            HeadSlot::Var(v) => (reduced, group.iter().copied().chain([*v]).collect()),
        };
        *acc = self.joined(acc.take(), right, &right_vars, needed)?;
        Ok(acc.is_some())
    }

    /// A computation on the rows so far (`arith`): a row that divides by zero has no
    /// result and goes; the result is a new column, or is compared with a bound variable or
    /// a code.
    fn computed(&self, rows: &mut Table<D>, vars: &mut Vec<usize>, c: &Compute) -> Res<()> {
        let at = |v: &usize| -> Res<u32> {
            vars.iter()
                .position(|w| w == v)
                .map(|p| 1 + p as u32)
                .ok_or("a variable of a computation was dropped".into())
        };
        let operand = |o: &Operand| -> Res<[u32; 2]> {
            Ok(match o {
                Operand::Var(v) => [COLUMN, at(v)?],
                Operand::Code(code) => [CODE, *code],
            })
        };
        let operands = [operand(&c.left)?, operand(&c.right)?].concat();
        self.sized(rows.rows, rows.cols + 1, 2)?;
        let (results, flags) = self.device.arith(&rows.data, rows.rows, rows.cols, c.op, &operands)?;
        let widened = self.table(
            self.device.assemble(&[(&rows.data, 0, rows.cols * rows.rows), (&results, 0, rows.rows)])?,
            rows.rows,
            rows.cols + 1,
        );
        let kept = self.flagged(&widened, &flags)?;
        match &c.out {
            HeadSlot::Var(v) if !vars.contains(v) => {
                *rows = kept;
                vars.push(*v);
            }
            out => {
                let other = match out {
                    HeadSlot::Var(v) => [COLUMN, at(v)?],
                    HeadSlot::Code(code) => [CODE, *code],
                };
                let list = [EQ, COLUMN, rows.cols as u32, other[0], other[1]];
                let flags = self.device.filter(&kept.data, kept.rows, kept.cols, &list)?;
                let same = self.flagged(&kept, &flags)?;
                *rows = self.columns(&same, &(1..rows.cols).collect::<Vec<_>>())?;
            }
        }
        Ok(())
    }

    /// A negated atom, with `selected` the rows of its relation that fit it: keeps the rows
    /// so far whose values at its variables are none of them; `false` if no row is left.
    /// Before every positive atom (no rows so far) the atom is ground: it holds if no row
    /// fits.
    fn without(
        &self,
        acc: &mut Option<(Table<D>, Vec<usize>)>,
        selected: Table<D>,
        step: &Step,
    ) -> Res<bool> {
        let Some((rows, vars)) = acc.as_mut() else { return Ok(selected.rows == 0) };
        if selected.rows == 0 {
            return Ok(true);
        }
        // Both sides as the atom's variables, in its order; the zeros make a ground atom a
        // key of one column, which every row has when the atom holds of nothing.
        let cols: Vec<usize> = step
            .vars
            .iter()
            .map(|(v, _)| {
                vars.iter()
                    .position(|w| w == v)
                    .map(|c| 1 + c)
                    .ok_or("a variable of a negated atom was dropped")
            })
            .collect::<Result<_, _>>()?;
        let key = self.columns(rows, &cols)?;
        let absent = self.distinct(self.sorted(selected)?)?;
        let flags = self.device.difference(&key.data, key.rows, &absent.data, absent.rows, key.cols)?;
        drop((key, absent));
        *rows = self.flagged(rows, &flags)?;
        Ok(rows.rows > 0)
    }

    /// Applies the tests and computations of the rule that are due after step `i` to the rows
    /// so far, in the order of the body; `false` if no row is left.
    fn posted(&self, rule: &Compiled, i: usize, acc: &mut Option<(Table<D>, Vec<usize>)>) -> Res<bool> {
        let Some((rows, vars)) = acc.as_mut() else { return Ok(true) };
        let mut list: Vec<u32> = Vec::new();
        for post in rule.posts.iter().filter(|p| p.at() == i) {
            match post {
                Post::Test(check) => {
                    list.push(check.op);
                    for operand in [&check.left, &check.right] {
                        match operand {
                            Operand::Var(v) => {
                                let col = vars
                                    .iter()
                                    .position(|w| w == v)
                                    .ok_or("a variable of a test was dropped")?;
                                list.extend([COLUMN, 1 + col as u32]);
                            }
                            Operand::Code(code) => list.extend([CODE, *code]),
                        }
                    }
                }
                Post::Compute(c) => {
                    // The tests before it first, on fewer rows.
                    if !list.is_empty() {
                        let flags = self.device.filter(&rows.data, rows.rows, rows.cols, &list)?;
                        *rows = self.flagged(rows, &flags)?;
                        list.clear();
                    }
                    self.computed(rows, vars, c)?;
                }
            }
        }
        if !list.is_empty() {
            let flags = self.device.filter(&rows.data, rows.rows, rows.cols, &list)?;
            *rows = self.flagged(rows, &flags)?;
        }
        Ok(rows.rows > 0)
    }

    /// The rows of several tables of the same columns, one table after the other.
    fn union(&self, mut tables: Vec<Table<D>>, cols: usize) -> Res<Table<D>> {
        if tables.len() == 1 {
            return Ok(tables.remove(0));
        }
        let rows = tables.iter().map(|t| t.rows).sum();
        self.sized(rows, cols, 0)?;
        let mut parts = Vec::with_capacity(cols * tables.len());
        for j in 0..cols {
            parts.extend(tables.iter().map(|t| (&*t.data, j * t.rows, t.rows)));
        }
        Ok(self.table(self.device.assemble(&parts)?, rows, cols))
    }

    /// The table by other codes: `codes[c]` instead of the rank `c`, in every column of ranks.
    /// The new codes ascend with the old ones, so the rows do still.
    fn translated(&self, t: &Table<D>, kinds: &[Kind], codes: &[u32]) -> Res<Table<D>> {
        if t.rows == 0 {
            return Ok(t.clone());
        }
        let codes_there = self.device.upload(codes)?;
        let mut columns: Vec<Option<D::Buffer>> = Vec::with_capacity(kinds.len());
        for (j, kind) in kinds.iter().enumerate() {
            columns.push(match kind {
                Kind::Int => None,
                Kind::Rank => {
                    let old = self.device.assemble(&[(&*t.data, (1 + j) * t.rows, t.rows)])?;
                    Some(self.device.gather(&codes_there, codes.len(), 1, &old, t.rows)?)
                }
            });
        }
        let mut parts = vec![(&*t.data, 0, t.rows)];
        for (j, column) in columns.iter().enumerate() {
            parts.push(match column {
                None => (&*t.data, (1 + j) * t.rows, t.rows),
                Some(new) => (new, 0, t.rows),
            });
        }
        Ok(self.table_that(t.ascending, self.device.assemble(&parts)?, t.rows, t.cols))
    }

    /// The rows in lexicographic order.
    fn sorted(&self, t: Table<D>) -> Res<Table<D>> {
        if self.trusted(&t)? {
            return Ok(t);
        }
        self.sized(t.rows, t.cols, 1)?;
        let order = self.device.sort(&t.data, t.rows, t.cols)?;
        let data = self.device.gather(&t.data, t.rows, t.cols, &order, t.rows)?;
        Ok(self.table_that(true, data, t.rows, t.cols))
    }

    /// The rows of two ascending tables of the same columns, ascending.
    fn merged(&self, a: &Table<D>, b: &Table<D>) -> Res<Table<D>> {
        if a.rows == 0 {
            return Ok(b.clone());
        }
        let rows = a.rows + b.rows;
        self.sized(rows, a.cols, 0)?;
        let data = self.device.merge(&a.data, a.rows, &b.data, b.rows, a.cols)?;
        Ok(self.table_that(true, data, rows, a.cols))
    }

    /// The distinct rows, ascending, that `held` does not have.
    fn fresh(&self, candidates: Table<D>, held: &Layers<D>) -> Res<Table<D>> {
        let sorted = self.sorted(candidates)?;
        let held: Vec<_> = held.tables.iter().map(|t| (&*t.data, t.rows)).collect();
        Ok(match self.device.fresh(&sorted.data, sorted.rows, sorted.cols, &held)? {
            None => sorted,
            Some((data, rows)) => self.table_that(true, data, rows, sorted.cols),
        })
    }

    /// Adds rows that `held` does not have, ascending.
    fn add(&self, held: &mut Layers<D>, new: &Table<D>) -> Res<()> {
        if new.rows == 0 {
            return Ok(());
        }
        // The rows of all tables must fit into one in the end.
        self.sized(held.rows() + new.rows, new.cols, 0)?;
        held.tables.retain(|t| t.rows > 0);
        held.tables.push(new.clone());
        self.join_up(held, if held.whole { usize::MAX } else { SHORTER })
    }

    /// All rows in one table, ascending.
    fn whole(&self, mut held: Layers<D>) -> Res<Table<D>> {
        self.join_up(&mut held, usize::MAX)?;
        Ok(held.tables.remove(0))
    }

    /// Merges the last tables until each is at least `shorter` times as long as the next one.
    fn join_up(&self, held: &mut Layers<D>, shorter: usize) -> Res<()> {
        while let [.., a, b] = held.tables.as_slice() {
            if a.rows / shorter >= b.rows {
                break;
            }
            let merged = self.merged(a, b)?;
            held.tables.truncate(held.tables.len() - 2);
            held.tables.push(merged);
        }
        Ok(())
    }
}

/// How many times as long as the next one a table of [`Layers`] is at least.
const SHORTER: usize = 8;

/// The rows of a predicate while its component is evaluated: one or more tables of the same columns,
/// each ascending, that share no row. Merging what a round adds into one table copies all that is
/// held, in every round. So the tables become shorter by [`SHORTER`] or more from one to the next, and
/// a new one is merged only with those that are not much longer: that copies each row a few
/// times, however many rounds there are.
struct Layers<D: Device> {
    tables: Vec<Table<D>>,
    /// The rules read all rows, so they are always one table.
    whole: bool,
}

/// All rows of the predicates of a component.
type AllRows<D> = BTreeMap<Symbol, Layers<D>>;

impl<D: Device> Layers<D> {
    fn rows(&self) -> usize {
        self.tables.iter().map(|t| t.rows).sum()
    }
}

fn compile(rules: &Rules, coding: &Coding) -> Res<Vec<Compiled>> {
    let mut out = Vec::new();
    'rules: for rule in &rules.rules {
        let mut steps: Vec<Step> = Vec::new();
        let mut posts = Vec::new();
        // The kind of each variable, from the columns it occurs in (typed columns).
        let mut kind_of: BTreeMap<usize, Kind> = BTreeMap::new();
        let mut take = |v: usize, kind: Kind| -> Res<()> {
            match kind_of.insert(v, kind) {
                Some(other) if other != kind => Err(format!(
                    "a variable of a rule of `{}` stands in a column of type `int` and in one of another type",
                    rule.head.pred
                )),
                _ => Ok(()),
            }
        };
        for atom in rule.body.iter().chain([&rule.head]).filter(|a| test_of(&a.pred).is_none()) {
            // The arguments of a computation are integers.
            let of =
                if computed_of(&atom.pred).is_some() { vec![Kind::Int; 3] } else { kinds(rules, &atom.pred) };
            for (arg, kind) in atom.args.iter().zip(&of) {
                if let Slot::Var(v) = arg {
                    take(*v, *kind)?;
                }
            }
            // A count and a sum are integers; the least and the greatest are of the kind of
            // the first component of the tuple, and a sum adds integers.
            if let Some(aggregate) = &atom.aggregate {
                let first = aggregate
                    .tuple
                    .first()
                    .and_then(|z| atom.args.iter().position(|a| *a == Slot::Var(*z)))
                    .map(|j| of[j]);
                let kind = match aggregate.op {
                    LEAST | GREATEST if first.is_none() => {
                        return Err(format!(
                            "a least or greatest of a rule of `{}` has no tuple",
                            rule.head.pred
                        ));
                    }
                    LEAST | GREATEST => first.unwrap_or(Kind::Rank),
                    SUM if first != Some(Kind::Int) => {
                        return Err(format!(
                            "a sum of a rule of `{}` adds values of no type `int`",
                            rule.head.pred
                        ));
                    }
                    _ => Kind::Int,
                };
                if let Slot::Var(v) = &aggregate.result {
                    take(*v, kind)?;
                }
            }
        }
        'atoms: for atom in &rule.body {
            if let Some(op) = computed_of(&atom.pred) {
                let operand = |s: &Slot| -> Res<Operand> {
                    Ok(match s {
                        Slot::Var(v) => Operand::Var(*v),
                        Slot::Const(c) => Operand::Code(coding.code(Kind::Int, c)?.ok_or_else(|| {
                            format!(
                                "a computation of a rule of `{}` has `{c}`, which has no code",
                                rule.head.pred
                            )
                        })?),
                    })
                };
                let (left, right) = (operand(&atom.args[0])?, operand(&atom.args[1])?);
                let out = match &atom.args[2] {
                    Slot::Var(v) => HeadSlot::Var(*v),
                    // The result may well be that number: then the device cannot tell, and the CPU has to.
                    Slot::Const(c) => HeadSlot::Code(coding.code(Kind::Int, c)?.ok_or_else(|| {
                        format!(
                            "a computation of a rule of `{}` is to give `{c}`, which has no code on the device",
                            rule.head.pred
                        )
                    })?),
                };
                let at = steps.len().checked_sub(1).ok_or("a computation before every atom")?;
                posts.push(Post::Compute(Compute { op, left, right, out, at }));
                continue;
            }
            if let Some(op) = test_of(&atom.pred) {
                let (left, right) = (&atom.args[0], &atom.args[1]);
                if let (Slot::Const(a), Slot::Const(b)) = (left, right) {
                    // A test of two constants holds or not, whatever the rows.
                    if holds(op, canon_cmp(a, b)) {
                        continue;
                    }
                    continue 'rules;
                }
                // The kind of the test: that of its variables, which typing makes one.
                let kind = match (left, right) {
                    (Slot::Var(v), Slot::Var(w)) if kind_of.get(v) != kind_of.get(w) => {
                        return Err(format!(
                            "a test of a rule of `{}` compares a number with a value of another type",
                            rule.head.pred
                        ));
                    }
                    (Slot::Var(v), _) | (_, Slot::Var(v)) => kind_of.get(v).copied().unwrap_or(Kind::Rank),
                    _ => unreachable!("two constants are decided above"),
                };
                let operand = |s: &Slot| -> Res<Option<Operand>> {
                    Ok(match s {
                        Slot::Var(v) => Some(Operand::Var(*v)),
                        Slot::Const(c) => coding.code(kind, c)?.map(Operand::Code),
                    })
                };
                let (left, right) = match (operand(left)?, operand(right)?) {
                    (Some(l), Some(r)) => (l, r),
                    _ if kind == Kind::Int => {
                        // A number outside the codes, against numbers inside them: the
                        // test is decided by which side of them it lies on.
                        let (c, flipped) = match (left, right) {
                            (_, Slot::Const(c)) => (c, false),
                            (Slot::Const(c), _) => (c, true),
                            _ => unreachable!("only a constant has no code"),
                        };
                        let above = matches!(c, Term::Int(n) if !n.is_negative());
                        // The variable's side against the constant's.
                        let order = if above != flipped {
                            std::cmp::Ordering::Less
                        } else {
                            std::cmp::Ordering::Greater
                        };
                        if holds(op, order) {
                            continue;
                        }
                        continue 'rules;
                    }
                    _ => return Err(format!("a constant of a test of `{}` has no code", rule.head.pred)),
                };
                // `check` saw to it that an atom before the test binds its variables.
                let at = steps.len().checked_sub(1).ok_or("a test before every atom")?;
                posts.push(Post::Test(Check { op, left, right, at }));
                continue;
            }
            let mut vars: Vec<(usize, usize)> = Vec::new();
            let mut pattern = Vec::new();
            let mut empty = false;
            for (j, (arg, kind)) in atom.args.iter().zip(kinds(rules, &atom.pred)).enumerate() {
                pattern.push(match arg {
                    Slot::Const(c) => match coding.code(kind, c)? {
                        Some(code) => (CONST, code),
                        // A constant that no table and no rule has, or a number outside the
                        // codes, which no row has: a negated atom with it holds of every
                        // row, an aggregate ranges over no row, and a positive one makes
                        // the rule derive nothing.
                        None if atom.negated => continue 'atoms,
                        None if atom.aggregate.is_some() => {
                            empty = true;
                            (CONST, 0)
                        }
                        None => continue 'rules,
                    },
                    Slot::Var(v) => match vars.iter().find(|(w, _)| w == v) {
                        Some((_, first)) => (SAME, *first as u32),
                        None => {
                            vars.push((*v, 1 + j));
                            (ANY, 0)
                        }
                    },
                });
            }
            let aggregate = match &atom.aggregate {
                None => None,
                Some(a) => {
                    let first =
                        a.tuple.first().and_then(|z| atom.args.iter().position(|s| *s == Slot::Var(*z)));
                    let kind = match a.op {
                        LEAST | GREATEST => first.map_or(Kind::Rank, |j| kinds(rules, &atom.pred)[j]),
                        _ => Kind::Int,
                    };
                    let result = match &a.result {
                        Slot::Var(v) => HeadSlot::Var(*v),
                        Slot::Const(c) => match coding.code(kind, c)? {
                            Some(code) => HeadSlot::Code(code),
                            // A sum may well be that number: then the device cannot tell, and the CPU has to.
                            None if a.op == SUM => {
                                return Err(format!(
                                    "a sum of a rule of `{}` is to be `{c}`, which has no code on the device",
                                    rule.head.pred
                                ));
                            }
                            // A value no row and no count has: the rule derives nothing.
                            None => continue 'rules,
                        },
                    };
                    Some(AggStep { op: a.op, result, tuple: a.tuple.clone(), empty })
                }
            };
            steps.push(Step { pred: atom.pred.clone(), pattern, vars, negated: atom.negated, aggregate });
        }
        let mut slots = Vec::with_capacity(rule.head.args.len());
        for (arg, kind) in rule.head.args.iter().zip(kinds(rules, &rule.head.pred)) {
            slots.push(match arg {
                Slot::Var(v) => HeadSlot::Var(*v),
                Slot::Const(c) => match coding.code(kind, c)? {
                    Some(code) => HeadSlot::Code(code),
                    None => {
                        return Err(format!(
                            "the head of a rule of `{}` has `{c}`, which has no code on the device",
                            rule.head.pred
                        ));
                    }
                },
            });
        }
        out.push(Compiled { head: rule.head.pred.clone(), slots, steps, posts });
    }
    Ok(out)
}

/// `ext(p)` of the derived predicates, computed on the device.
pub fn evaluate<D: Device>(device: &D, rules: &Rules) -> Res<Evaluation> {
    evaluate_within(device, rules, MAX_ROWS)
}

/// As [`evaluate`], with a limit on the rows of a table on the device; an evaluation that
/// would exceed it is an error.
pub fn evaluate_within<D: Device>(device: &D, rules: &Rules, limit: usize) -> Res<Evaluation> {
    evaluate_spread_within(&[Site::on(device)], rules, limit)
}

/// `ext(p)` of the derived predicates, the components spread over several devices (the
/// composite device `xpu`): of the components that can run at the same time, each begins on
/// the site where the rows it reads would be worked through first, by the paces of the sites
/// ([`Site::pace`]), counting the components already placed there. After each round it stays
/// or goes on at another site, by the rows of the rounds so far ([`Journey`]). A component
/// reads the tables it needs on its own site; a relation computed on another site is
/// downloaded and uploaded there. Every site must be a conforming device: the result is then
/// the same as on any one of them, rounds and inferences included.
pub fn evaluate_spread(sites: &[Site<'_>], rules: &Rules) -> Res<Evaluation> {
    evaluate_spread_within(sites, rules, MAX_ROWS)
}

/// As [`evaluate_spread`], with a limit on the rows of a table on a device.
pub fn evaluate_spread_within(sites: &[Site<'_>], rules: &Rules, limit: usize) -> Res<Evaluation> {
    evaluate_placed(sites, Multipliers::default(), rules, limit)
}

/// Where the products of the dense plan (A8) are computed: by one of a list of devices that takes
/// products of the size ([`Multiplier::takes`]), or by the component's own device if none does or the list
/// is empty. Every one of them must be exact, as every device must.
#[derive(Clone, Copy, Default)]
pub struct Multipliers<'a> {
    pub list: &'a [&'a dyn Multiplier],
    /// What products took on each of the list: every product goes to the one expected to be the
    /// fastest. Without it, each goes to the first of the list that takes it.
    pub trials: Option<&'a Trials>,
}

impl Multipliers<'_> {
    /// The product of `a`, which has `ones` bits, and `b`, and which of the list computed it, if one did.
    fn product(
        &self,
        a: &Bits,
        ones: usize,
        b: &Bits,
        own: &dyn Multiplier,
    ) -> Res<(Vec<u32>, Option<usize>)> {
        let n = a.n;
        // Four classes for each doubling of `n`.
        let class = ((n.max(1) as f64).log2() * 4.0) as u32;
        let offer = |m: &&dyn Multiplier| Offer { work: m.work(n, ones), opening: m.opening() };
        let chosen = match self.trials {
            None => self.list.iter().position(|m| m.takes(n)),
            Some(trials) => {
                let offers: Vec<Offer> = self.list.iter().map(offer).collect();
                trials.choose(class, &offers, |i| self.list[i].takes(n))
            }
        };
        let on = chosen.map_or(own, |i| self.list[i]);
        let started = std::time::Instant::now();
        let c = on.product(&a.data, &b.data, n)?;
        if let (Some(trials), Some(i)) = (self.trials, chosen) {
            let seconds = started.elapsed().as_secs_f64();
            trials.took(class, self.list.len(), i, self.list[i].work(n, ones), seconds);
        }
        if c.len() == a.data.len() {
            Ok((c, chosen))
        } else {
            Err(format!("product: {} gave {} elements, not {}", on.name(), c.len(), a.data.len()))
        }
    }
}

/// As [`evaluate_spread_within`], the products of the dense plan (A8) computed where `dense` says.
pub fn evaluate_placed(
    sites: &[Site<'_>],
    dense: Multipliers<'_>,
    rules: &Rules,
    limit: usize,
) -> Res<Evaluation> {
    /// Tells the devices of the products that the evaluation is done, whether it gave a result or an error.
    struct Done<'a>(Multipliers<'a>);
    impl Drop for Done<'_> {
        fn drop(&mut self) {
            self.0.list.iter().for_each(|m| m.rest());
        }
    }
    if sites.is_empty() {
        return Err("there is no device to evaluate on".into());
    }
    let _done = Done(dense);
    rules.check()?;
    rules.complete()?;
    let (coding, codes) = numbered(rules, &[])?;
    let mut tables = code_tables(rules, codes, limit)?;
    let wanted = |p: &Symbol| {
        !rules.tables.contains_key(p) && rules.wanted.as_ref().is_none_or(|wanted| wanted.contains(p))
    };
    // Where each derived predicate that is wanted was computed.
    let mut owner: BTreeMap<Symbol, usize> = BTreeMap::new();
    let mut done = |p: &Symbol, site: usize| {
        if wanted(p) {
            owner.insert(p.clone(), site);
        }
        Ok(())
    };
    let on = Setting { sites, dense, limit };
    let coded = |p: &Symbol, table: &Coded| -> Res<Tuples> {
        let (stride, coding) = (table.rows, coding.clone());
        let table = table.data.clone();
        Tuples::of_codes(Codes { table, stride, from: 0, rows: stride, kinds: kinds(rules, p), coding })
            .map_err(|wrong| match wrong {
                Wrong::NoCode(_) => format!("the device returned a number that is no code in `{p}`"),
                Wrong::Order => format!("the device returned the rows of `{p}` out of order"),
            })
    };
    let given: Extensions =
        tables.iter().map(|(p, table)| Ok((p.clone(), coded(p, table)?))).collect::<Res<_>>()?;
    let mut evaluation = run(&on, rules, &coding, &mut tables, &wanted, &mut done)?;
    evaluation.tables = given;
    for (p, site) in owner {
        let table = match tables.remove(&p) {
            Some(table) => table,
            None => Arc::new(sites[site].0.take(&p)?),
        };
        sites.iter().for_each(|site| site.0.release(&p));
        let tuples = coded(&p, &table)?;
        evaluation.ext.insert(p, tuples);
    }
    Ok(evaluation)
}

/// As [`evaluate`], from where earlier evaluations on this device left off: `given` has the
/// relations that they left there, those of [`Rules::given`] at least. The relations `asked`,
/// tables or derived, stay on the device: `keep` gets each of them as soon as it is complete.
/// Nothing is decoded: [`Evaluation::ext`] is empty.
///
/// The dictionary that `keep` gets with a relation has the constants of what this relation was
/// computed from, and no others: those of a set that only another relation of these rules reads
/// are not in it, so whoever keeps the relation does not keep them.
pub fn evaluate_from<D: Device>(
    device: &D,
    rules: &Rules,
    given: &BTreeMap<Symbol, Columns<D::Buffer>>,
    asked: &BTreeSet<Symbol>,
    keep: &mut dyn FnMut(&Symbol, Columns<D::Buffer>),
) -> Res<Evaluation> {
    rules.check()?;
    let mut read: Vec<(&Symbol, &Columns<D::Buffer>)> = Vec::new();
    for p in &rules.given {
        let columns = given.get(p).ok_or(format!("`{p}` is on no device"))?;
        if columns.kinds != kinds(rules, p) {
            return Err(format!("the columns of `{p}` are of other types than its signature says"));
        }
        read.push((p, columns));
    }
    let known: Vec<Arc<Dictionary>> =
        read.iter().filter(|(_, c)| c.ranked()).map(|(_, c)| c.dictionary.clone()).collect();
    let (coding, codes) = numbered(rules, &known)?;
    let mut tables = code_tables(rules, codes, MAX_ROWS)?;
    let run_on = Evaluator::new(device, MAX_ROWS);

    // What is given, by the codes of this evaluation.
    let held = Held { device, tables: Mutex::new(BTreeMap::new()) };
    let mut codes_of: BTreeMap<&Symbol, Vec<u32>> = BTreeMap::new();
    for (p, columns) in read {
        let cols = 1 + columns.kinds.len();
        let mut table = Table { data: columns.data.clone(), rows: columns.rows, cols, ascending: true };
        if columns.ranked() {
            let codes = columns.dictionary.codes_in(&coding.dictionary)?;
            if !Arc::ptr_eq(&columns.dictionary, &coding.dictionary) {
                table = run_on.translated(&table, &columns.kinds, &codes)?;
            }
            codes_of.insert(p, codes);
        }
        held.tables().insert(p.clone(), Lies::Device(table));
    }

    // The dictionary of each relation asked for, and the codes by it, if they are others.
    let mut own: BTreeMap<&Symbol, (Arc<Dictionary>, Option<Vec<u32>>)> = BTreeMap::new();
    let mut rules_of: BTreeMap<&Symbol, Vec<&Rule>> = BTreeMap::new();
    for rule in &rules.rules {
        rules_of.entry(&rule.head.pred).or_default().push(rule);
    }
    for p in asked {
        let ranked = kinds(rules, p).contains(&Kind::Rank);
        own.insert(
            p,
            if ranked {
                own_constants(p, rules, &rules_of, &coding, &tables, &codes_of)
            } else {
                (Arc::default(), None)
            },
        );
    }
    let mut give = |p: &Symbol| -> Res<()> {
        let Some((dictionary, codes)) = own.get(p) else { return Ok(()) };
        let table = held.on_device(p)?.ok_or(format!("`{p}` is not on the device"))?;
        let kinds = kinds(rules, p);
        let table = match codes {
            Some(codes) => run_on.translated(&table, &kinds, codes)?,
            None => table,
        };
        // Nobody may read it for a long time: that it was computed is seen to here.
        device.finished(&table.data)?;
        keep(p, Columns { data: table.data, rows: table.rows, kinds, dictionary: dictionary.clone() });
        Ok(())
    };
    for p in asked {
        if let Some(table) = tables.get(p) {
            held.upload(p, table)?;
            give(p)?;
        }
    }
    let sites = [Site(Box::new(&held), Arc::new(Pace::of_speed(1.0)))];
    let on = Setting { sites: &sites, dense: Multipliers::default(), limit: MAX_ROWS };
    run(&on, rules, &coding, &mut tables, &|_| false, &mut |p, _| give(p))
}

/// The codes of an evaluation: a dictionary with every constant of the tables and of the rules,
/// and the codes of the tables' cells by it, for each table its columns of ranks one after the
/// other. (In a column of type `int` stands the number itself, which needs no dictionary.)
fn numbered(rules: &Rules, known: &[Arc<Dictionary>]) -> Res<(Coding, Vec<u32>)> {
    /// A column of ranks: that of some rows, or one with a list of its constants.
    enum Ranked<'a> {
        OfRows(&'a [Vec<Term>], usize),
        Listed(Cow<'a, Column>),
    }
    let mut ranked = Vec::new();
    for (p, rows) in &rules.tables {
        for j in kinds(rules, p).iter().enumerate().filter(|(_, kind)| **kind == Kind::Rank).map(|(j, _)| j) {
            ranked.extend(match (rows.as_rows(), rows.as_columns()) {
                (Some(rows), _) => Some(Ranked::OfRows(rows, j)),
                (_, Some(columns)) => Some(Ranked::Listed(match &columns[j] {
                    listed @ Column::Coded { .. } => Cow::Borrowed(listed),
                    numbers => Cow::Owned(numbers.clone().coded()),
                })),
                (None, None) => None,
            });
        }
    }
    let written: Vec<&Term> = rules.rules.iter().flat_map(rule_constants).collect();
    let cells = ranked.iter().map(|column| match column {
        Ranked::OfRows(rows, j) => Cells::Column(rows, *j),
        Ranked::Listed(column) => Cells::Terms(column.constants()),
    });
    let cells: Vec<Cells> = cells.chain([Cells::Refs(&written)]).collect();
    let (dictionary, places) = Dictionary::joined(known, &cells)?;
    // What is in a list was numbered once, and every cell that has it gets this number.
    let len = |column: &Ranked| match column {
        Ranked::OfRows(rows, _) => rows.len(),
        Ranked::Listed(column) => column.len(),
    };
    let mut codes = Vec::with_capacity(ranked.iter().map(len).sum());
    let mut places = places.as_slice();
    for (column, cells) in ranked.iter().zip(&cells) {
        let (here, others) = places.split_at(cells.len());
        match column {
            Ranked::Listed(column) => {
                if let Column::Coded { codes: own, .. } = &**column {
                    let at = codes.len();
                    codes.resize(at + own.len(), 0);
                    fill_parts(&mut codes[at..], |start, out| {
                        out.iter_mut()
                            .zip(&own[start..])
                            .for_each(|(code, place)| *code = here[*place as usize]);
                    });
                }
            }
            Ranked::OfRows(..) => codes.extend_from_slice(here),
        }
        places = others;
    }
    Ok((Coding { dictionary }, codes))
}

/// The constants that a rule is written with.
fn rule_constants(rule: &Rule) -> impl Iterator<Item = &Term> {
    let slots = rule
        .body
        .iter()
        .chain([&rule.head])
        .flat_map(|atom| atom.args.iter().chain(atom.aggregate.iter().map(|g| &g.result)));
    slots.filter_map(|s| match s {
        Slot::Const(c) => Some(c),
        Slot::Var(_) => None,
    })
}

/// The tables, coded on the host once: distinct rows, the zeros first. A site uploads the ones
/// its components read. `codes` are those of the columns of ranks ([`numbered`]).
fn code_tables(rules: &Rules, codes: Vec<u32>, limit: usize) -> Res<BTreeMap<Symbol, Arc<Coded>>> {
    let mut host: BTreeMap<Symbol, Arc<Coded>> = BTreeMap::new();
    let mut codes = codes.as_slice();
    for (p, rows) in &rules.tables {
        let n = rows.len();
        let kinds = kinds(rules, p);
        let cols = 1 + kinds.len();
        let mut data = vec![0; cols * n];
        // The first row with a number that has no code, and its column there.
        let mut wrong: Option<(usize, usize)> = None;
        for (j, kind) in kinds.iter().enumerate() {
            let column = &mut data[(1 + j) * n..(2 + j) * n];
            match kind {
                Kind::Rank => {
                    let (here, others) = codes.split_at(n);
                    column.copy_from_slice(here);
                    codes = others;
                }
                Kind::Int => {
                    let numbers = match rows.as_columns() {
                        Some(columns) => {
                            if let Column::Ints(numbers) = &columns[j] {
                                Some(numbers)
                            } else {
                                None
                            }
                        }
                        None => None,
                    };
                    let code_of = |i: usize| match numbers {
                        Some(numbers) => small_code(numbers[i]),
                        None => int_code(&rows.cell(i, j)).ok().flatten(),
                    };
                    let first = fill_parts(column, |start, out| {
                        let mut wrong =
                            out.iter_mut().enumerate().map(|(i, code)| match code_of(start + i) {
                                Some(c) => {
                                    *code = c;
                                    false
                                }
                                None => true,
                            });
                        wrong.position(|wrong| wrong).map(|i| (start + i, j))
                    });
                    wrong = first.into_iter().flatten().chain(wrong).min();
                }
            }
        }
        if let Some((i, j)) = wrong {
            let c = &*rows.cell(i, j);
            int_code(c)?;
            return Err(format!(
                "`{p}` has the number {c}, outside the 32 bits of a column of type `int` on the device"
            ));
        }
        let table = distinct_rows(Coded { data: Arc::new(data), rows: n, cols });
        fits(table.rows, cols, limit)?;
        host.insert(p.clone(), Arc::new(table));
    }
    Ok(host)
}

/// The table with each of its rows once, ascending. The tables of a program are so already;
/// others are sorted here.
fn distinct_rows(table: Coded) -> Coded {
    let row = |i: usize| table.data.chunks_exact(table.rows).map(move |column| column[i]);
    let ascending = in_parts(&table.data[..table.rows], |start, part| {
        (start.max(1)..start + part.len()).all(|i| row(i - 1).lt(row(i)))
    });
    if !ascending.contains(&false) {
        return table;
    }
    let mut order: Vec<usize> = (0..table.rows).collect();
    order.sort_unstable_by(|i, j| row(*i).cmp(row(*j)));
    order.dedup_by(|i, j| row(*i).eq(row(*j)));
    let columns = table.data.chunks_exact(table.rows);
    let data = columns.flat_map(|column| order.iter().map(|i| column[*i])).collect();
    Coded { data: Arc::new(data), rows: order.len(), cols: table.cols }
}

/// The constants that `p` is computed from, of the dictionary of the evaluation: those of the
/// tables, the rules and the given relations that `p` reads, directly or not. If they are not
/// all of them, a dictionary of their own, and the code each has there by the code it has here.
fn own_constants(
    p: &Symbol,
    rules: &Rules,
    rules_of: &BTreeMap<&Symbol, Vec<&Rule>>,
    coding: &Coding,
    tables: &BTreeMap<Symbol, Arc<Coded>>,
    given: &BTreeMap<&Symbol, Vec<u32>>,
) -> (Arc<Dictionary>, Option<Vec<u32>>) {
    let mut there = vec![false; coding.dictionary.len()];
    let mut seen: BTreeSet<&Symbol> = BTreeSet::new();
    let mut todo = vec![p];
    // Without ranks there is nothing to look for.
    while let Some(q) = if there.is_empty() { None } else { todo.pop() } {
        if !seen.insert(q) {
            continue;
        }
        if let Some(codes) = given.get(q) {
            codes.iter().for_each(|c| there[*c as usize] = true);
        }
        if let Some(t) = tables.get(q) {
            for (j, _) in kinds(rules, q).iter().enumerate().filter(|(_, kind)| **kind == Kind::Rank) {
                t.data[(1 + j) * t.rows..(2 + j) * t.rows].iter().for_each(|c| there[*c as usize] = true);
            }
        }
        for rule in rules_of.get(q).into_iter().flatten() {
            let codes = rule_constants(rule).filter_map(|c| coding.dictionary.code(c));
            codes.for_each(|c| there[c as usize] = true);
            todo.extend(rule.body.iter().map(|atom| &atom.pred));
        }
    }
    if there.iter().all(|t| *t) {
        return (coding.dictionary.clone(), None);
    }
    let (dictionary, codes) = coding.dictionary.only(&there);
    (Arc::new(dictionary), Some(codes))
}

/// Where rules are evaluated: the sites; the devices of the products of the dense plan
/// ([`evaluate_placed`]); and the most rows a table may have.
struct Setting<'a> {
    sites: &'a [Site<'a>],
    dense: Multipliers<'a>,
    limit: usize,
}

/// Evaluates the components of the derived predicates. The tables are on the host, as `host`, to
/// which what goes from one site to another is added; what is given is on the one site already. `done` is told of every predicate that is complete,
/// and on which site. A relation that no component still reads is given back, unless it
/// `stays`.
fn run(
    on: &Setting<'_>,
    rules: &Rules,
    coding: &Coding,
    host: &mut BTreeMap<Symbol, Arc<Coded>>,
    stays: &dyn Fn(&Symbol) -> bool,
    done: &mut dyn FnMut(&Symbol, usize) -> Res<()>,
) -> Res<Evaluation> {
    let &Setting { sites, dense, limit } = on;
    let mut evaluation = Evaluation::default();
    let compiled = compile(rules, coding)?;
    let derived: Vec<Symbol> = rules.derived().cloned().collect();
    let reads = compiled.iter().flat_map(|rule| rule.steps.iter().map(|step| (&rule.head, &step.pred)));
    let components = components(&derived, reads);
    // The rules of each component, and the relations outside it that they read, found once:
    // a long chain of predicates has as many components, and looking through every rule
    // for each of them took time in the square of its length.
    let mut of: BTreeMap<&Symbol, usize> = BTreeMap::new();
    for (c, component) in components.iter().enumerate() {
        of.extend(component.preds.iter().map(|p| (p, c)));
    }
    // A negated atom reads a component below its rule's, which is then complete.
    for rule in &compiled {
        for step in rule.steps.iter().filter(|s| s.negated || s.aggregate.is_some()) {
            if of.get(&step.pred).is_some_and(|c| of.get(&rule.head) == Some(c)) {
                return Err(format!(
                    "a rule of `{}` negates or aggregates `{}` of its own component: the rules are not stratified",
                    rule.head, step.pred
                ));
            }
        }
    }
    let mut own: Vec<Vec<&Compiled>> = vec![Vec::new(); components.len()];
    for rule in &compiled {
        if let Some(c) = of.get(&rule.head) {
            own[*c].push(rule);
        }
    }
    let reads: Vec<BTreeSet<&Symbol>> = own
        .iter()
        .enumerate()
        .map(|(c, rules)| {
            rules
                .iter()
                .flat_map(|rule| rule.steps.iter().map(|step| &step.pred))
                .filter(|p| of.get(p) != Some(&c))
                .collect()
        })
        .collect();
    // How many components have still to read each relation.
    let mut readers: BTreeMap<&Symbol, usize> = BTreeMap::new();
    for p in reads.iter().flatten() {
        *readers.entry(p).or_insert(0) += 1;
    }
    // The site that computed each derived predicate, and the rows of every relation that is
    // complete.
    let mut owner: BTreeMap<Symbol, usize> = BTreeMap::new();
    let mut rows_of: BTreeMap<&Symbol, usize> =
        rules.tables.keys().filter_map(|p| Some((p, host.get(p)?.rows))).collect();

    // Every component whose dependencies are complete, all at the same time; then the ones
    // that this completes, and so on.
    let mut waiting: Vec<usize> = components.iter().map(|c| c.after.len()).collect();
    let mut dependents: Vec<Vec<usize>> = vec![Vec::new(); components.len()];
    for (c, component) in components.iter().enumerate() {
        for d in &component.after {
            dependents[*d].push(c);
        }
    }
    let mut ready: Vec<usize> = (0..components.len()).filter(|c| waiting[*c] == 0).collect();
    while !ready.is_empty() {
        // Where each component begins, by the rows it reads, and on that site the tables it
        // reads.
        let mut ahead = vec![0.0; sites.len()];
        let begin: Vec<Begin> = ready
            .iter()
            .map(|c| {
                let rows = |p: &Symbol| rows_of.get(p).copied().unwrap_or(0);
                let elements = |p: &Symbol| rows(p) * (1 + rules.arity[p]);
                let work = Work::rows(reads[*c].iter().map(|p| rows(p)).sum::<usize>().max(1));
                let site = soonest(sites.iter().zip(&ahead).map(|(site, ahead)| {
                    let missing = reads[*c].iter().filter(|p| !site.0.holds(p)).map(|p| elements(p)).sum();
                    site.1.finish(work, *ahead) + site.1.carries(missing)
                }));
                ahead[site] += sites[site].1.alone(work);
                Begin { site, rows: work.rows, read: reads[*c].iter().map(|p| elements(p)).sum() }
            })
            .collect();
        for (c, Begin { site: s, .. }) in ready.iter().zip(&begin) {
            for &p in &reads[*c] {
                if let Some(o) = owner.get(p) {
                    if s != o && !host.contains_key(p) {
                        host.insert(p.clone(), Arc::new(sites[*o].0.download(p)?));
                    }
                }
                if let Some(table) = host.get(p) {
                    if !sites[*s].0.holds(p) {
                        sites[*s].0.upload(p, table)?;
                    }
                }
            }
        }
        let results = concurrently(ready.len(), |k| {
            let c = ready[k];
            let job =
                Job { limit, rules, own: &own[c], reads: &reads[c], preds: &components[c].preds, dense };
            travel(sites, &begin[k], &job, host, &owner)
        });
        // The first failure, in the order of the components: the same whatever the threads.
        let mut next = Vec::new();
        for (c, result) in ready.iter().zip(results) {
            let (site, moves, (r, i, report, took)) = result?;
            let (by_rows, by_index) = (matches!(took, Some(Took::Rows)), matches!(took, Some(Took::Index)));
            let (dense, apart) = match took {
                Some(Took::Dense(report)) => (Some(report), None),
                Some(Took::Apart(report)) => (None, Some(report)),
                Some(Took::Rows | Took::Index) | None => (None, None),
            };
            for p in &components[*c].preds {
                owner.insert(p.clone(), site);
                let added = report.iter().flat_map(|r| &r.added).filter(|(q, _)| q == p);
                rows_of.insert(p, added.map(|(_, rows)| rows).sum());
                done(p, site)?;
            }
            evaluation.rounds += r;
            evaluation.inferences += i;
            evaluation.components.push(ComponentReport {
                preds: components[*c].preds.clone(),
                site,
                rounds: report,
                moves,
                dense,
                apart,
                by_rows,
                by_index,
            });
            for d in &dependents[*c] {
                waiting[*d] -= 1;
                if waiting[*d] == 0 {
                    next.push(*d);
                }
            }
            // What this component was the last to read, and what nobody reads.
            let mut last: Vec<&Symbol> =
                components[*c].preds.iter().filter(|p| !readers.contains_key(p)).collect();
            for p in &reads[*c] {
                let left = readers.get_mut(p).expect("every relation read has its readers");
                *left -= 1;
                if *left == 0 {
                    last.push(p);
                }
            }
            for p in last.into_iter().filter(|p| !stays(p)) {
                host.remove(p);
                sites.iter().for_each(|site| site.0.release(p));
            }
        }
        next.sort_unstable();
        ready = next;
    }
    Ok(evaluation)
}

/// Whether a table of `rows` rows and `cols` columns, the zeros among them, may be put on a
/// device: its elements are numbered with 32 bits, and 2³² − 1 is no index (`NONE`).
fn fits(rows: usize, cols: usize, limit: usize) -> Res<()> {
    if rows > limit || rows.saturating_mul(cols) as u64 >= u64::from(u32::MAX) {
        return Err(format!("a table of {rows} rows and {cols} columns is {TOO_LARGE}"));
    }
    Ok(())
}

/// A table on the host, laid out as on a device: column by column, the zeros first.
struct Coded {
    data: Arc<Vec<u32>>,
    rows: usize,
    cols: usize,
}

/// A device that components are evaluated on, with the tables it holds. The type of the
/// device is hidden, so that one evaluation can use devices of several types.
trait Place: Sync {
    fn holds(&self, p: &Symbol) -> bool;
    fn upload(&self, p: &Symbol, table: &Coded) -> Res<()>;
    fn download(&self, p: &Symbol) -> Res<Coded>;
    /// The relation, which is then held here no more.
    fn take(&self, p: &Symbol) -> Res<Coded>;
    /// Gives the relation back, if it is held here.
    fn release(&self, p: &Symbol);
    /// Evaluates a component on the tables held here, from its beginning or from where it was
    /// left `between` two rounds, and keeps its relations here if it is finished here.
    fn component(&self, job: &Job<'_>, between: Option<Between>, stays: Stays<'_>) -> Res<Ended<Ran>>;
}

/// A component to evaluate: its rules, the relations outside it that they read, and its
/// predicates.
struct Job<'a> {
    limit: usize,
    rules: &'a Rules,
    own: &'a [&'a Compiled],
    reads: &'a BTreeSet<&'a Symbol>,
    preds: &'a [Symbol],
    dense: Multipliers<'a>,
}

/// Asked after each round that added rows, with the rows its rules derived and the elements
/// that the component now holds: whether the next round is computed on the same device.
type Stays<'a> = &'a mut dyn FnMut(usize, usize) -> bool;

/// The moves of a component: after how many rounds, and to which site.
type Moves = Vec<(usize, usize)>;

/// The rounds and the inferences of a component, what each round did, and its dense plan.
type Ran = (usize, u64, Vec<RoundReport>, Option<Took>);

/// How an evaluation of a component on one device ended: with its result, or between two
/// rounds, to go on elsewhere.
enum Ended<T> {
    Whole(T),
    Between(Between),
}

/// A component between two rounds, on the host.
struct Between {
    /// Each predicate with its rows and those that the last round added.
    relations: Vec<(Symbol, Coded, Coded)>,
    rounds: usize,
    inferences: u64,
    report: Vec<RoundReport>,
    /// What the dense plan would start with, unless the component never takes it.
    ahead: Option<Ahead>,
}

/// Where a component begins, and the rows and the elements of the relations it reads.
struct Begin {
    site: usize,
    rows: usize,
    read: usize,
}

/// Evaluates a component on one site after the other, as its [`Journey`] leads: the site where
/// it was finished, its moves, and what it did. The relations it reads come from the host, or
/// from the site that computed them.
fn travel(
    sites: &[Site<'_>],
    begin: &Begin,
    job: &Job<'_>,
    host: &BTreeMap<Symbol, Arc<Coded>>,
    owner: &BTreeMap<Symbol, usize>,
) -> Res<(usize, Moves, Ran)> {
    let mut journey = Journey::new(sites.iter().map(|s| &*s.1).collect(), begin.site, begin.rows);
    let mut between: Option<Between> = None;
    let mut moves = Moves::new();
    loop {
        let at = journey.at();
        let place = &sites[at].0;
        for &p in job.reads.iter().filter(|p| !place.holds(p)) {
            match (host.get(p), owner.get(p)) {
                (Some(table), _) => place.upload(p, table)?,
                (None, Some(o)) => place.upload(p, &sites[*o].0.download(p)?)?,
                // Neither a table nor computed: the component reports it.
                (None, None) => {}
            }
        }
        // What it reads has to be on the other site too.
        let mut stays = |rows, held| journey.next(rows, held + begin.read) == at;
        match place.component(job, between.take(), &mut stays)? {
            Ended::Whole(ran) => return Ok((at, moves, ran)),
            Ended::Between(left) => {
                moves.push((left.rounds, journey.at()));
                between = Some(left);
            }
        }
    }
}

/// A device for [`evaluate_spread`], with the tables that are put on it, and its pace.
pub struct Site<'d>(Box<dyn Place + 'd>, Arc<Pace>);

impl<'d> Site<'d> {
    /// The device, of speed 1.
    pub fn on<D: Device>(device: &'d D) -> Site<'d> {
        Site(Box::new(Held { device, tables: Mutex::new(BTreeMap::new()) }), Arc::new(Pace::of_speed(1.0)))
    }

    /// The same site, whose rounds take what `pace` says.
    pub fn pace(self, pace: Arc<Pace>) -> Site<'d> {
        Site(self.0, pace)
    }

    /// The same site, doing `speed` units of work in the time a site of speed 1 does one.
    /// A speed that is not a positive number counts as the smallest positive one.
    pub fn speed(self, speed: f64) -> Site<'d> {
        self.pace(Arc::new(Pace::of_speed(speed)))
    }
}

struct Held<'d, D: Device> {
    device: &'d D,
    tables: Mutex<BTreeMap<Symbol, Lies<D>>>,
}

/// Where a relation of a site lies. The dense plan ends on the host, and what nobody reads on the
/// device is not brought there.
enum Lies<D: Device> {
    Device(Table<D>),
    Host(Coded),
}

impl<D: Device> Held<'_, D> {
    fn tables(&self) -> std::sync::MutexGuard<'_, BTreeMap<Symbol, Lies<D>>> {
        self.tables.lock().unwrap_or_else(std::sync::PoisonError::into_inner)
    }

    /// The relation on the device, if this site has it.
    fn on_device(&self, p: &Symbol) -> Res<Option<Table<D>>> {
        let mut tables = self.tables();
        let Coded { data, rows, cols } = match tables.get(p) {
            None => return Ok(None),
            Some(Lies::Device(table)) => return Ok(Some(table.clone())),
            Some(Lies::Host(_)) => match tables.remove(p) {
                Some(Lies::Host(coded)) => coded,
                _ => unreachable!("it was there"),
            },
        };
        let data = match Arc::try_unwrap(data) {
            Ok(data) => self.device.upload_vec(data)?,
            Err(shared) => self.device.upload(&shared)?,
        };
        let table = Table { data: Arc::new(data), rows, cols, ascending: true };
        tables.insert(p.clone(), Lies::Device(table.clone()));
        Ok(Some(table))
    }
}

/// The end of an evaluation, whether it gave a result or an error: the tables are dropped
/// first, so that a device which keeps their memory gives it back too.
impl<D: Device> Drop for Held<'_, D> {
    fn drop(&mut self) {
        self.tables().clear();
        self.device.rest();
    }
}

/// The tables of a site that whoever evaluates reads and writes too ([`evaluate_from`]).
impl<P: Place> Place for &P {
    fn holds(&self, p: &Symbol) -> bool {
        (**self).holds(p)
    }

    fn upload(&self, p: &Symbol, table: &Coded) -> Res<()> {
        (**self).upload(p, table)
    }

    fn download(&self, p: &Symbol) -> Res<Coded> {
        (**self).download(p)
    }

    fn take(&self, p: &Symbol) -> Res<Coded> {
        (**self).take(p)
    }

    fn release(&self, p: &Symbol) {
        (**self).release(p)
    }

    fn component(&self, job: &Job<'_>, between: Option<Between>, stays: Stays<'_>) -> Res<Ended<Ran>> {
        (**self).component(job, between, stays)
    }
}

impl<D: Device> Place for Held<'_, D> {
    fn holds(&self, p: &Symbol) -> bool {
        self.tables().contains_key(p)
    }

    fn upload(&self, p: &Symbol, table: &Coded) -> Res<()> {
        let data = Arc::new(self.device.upload(&table.data)?);
        let table = Table { data, rows: table.rows, cols: table.cols, ascending: true };
        self.tables().insert(p.clone(), Lies::Device(table));
        Ok(())
    }

    fn download(&self, p: &Symbol) -> Res<Coded> {
        let t = match self.tables().get(p) {
            None => return Err(format!("`{p}` is not on the device")),
            Some(Lies::Host(Coded { data, rows, cols })) => {
                return Ok(Coded { data: data.clone(), rows: *rows, cols: *cols });
            }
            Some(Lies::Device(table)) => table.clone(),
        };
        let data = self.device.download(&t.data, t.rows * t.cols)?;
        Ok(Coded { data: Arc::new(data), rows: t.rows, cols: t.cols })
    }

    fn take(&self, p: &Symbol) -> Res<Coded> {
        let Table { data, rows, cols, .. } = match self.tables().remove(p) {
            None => return Err(format!("`{p}` is not on the device")),
            Some(Lies::Host(coded)) => return Ok(coded),
            Some(Lies::Device(table)) => table,
        };
        let data = match Arc::try_unwrap(data) {
            Ok(buffer) => self.device.download_vec(buffer, rows * cols)?,
            Err(shared) => self.device.download(&shared, rows * cols)?,
        };
        Ok(Coded { data: Arc::new(data), rows, cols })
    }

    fn release(&self, p: &Symbol) {
        self.tables().remove(p);
    }

    fn component(&self, job: &Job<'_>, between: Option<Between>, stays: Stays<'_>) -> Res<Ended<Ran>> {
        // The relations it reads are complete, and the lock is not held while it runs. Only
        // those are taken: all the tables held here would make a chain quadratic.
        let mut known: BTreeMap<Symbol, Table<D>> = BTreeMap::new();
        for &p in job.reads {
            known.extend(self.on_device(p)?.map(|table| (p.clone(), table)));
        }
        Ok(match component(self.device, job, &known, between, stays)? {
            Ended::Whole((relations, rounds, inferences, report, dense)) => {
                self.tables().extend(relations);
                Ended::Whole((rounds, inferences, report, dense))
            }
            Ended::Between(left) => Ended::Between(left),
        })
    }
}

/// A strongly connected component of the derived predicates: its predicates, and the
/// components (earlier in the list) that its rules read.
pub(crate) struct Component {
    pub preds: Vec<Symbol>,
    pub after: Vec<usize>,
}

/// The components of the dependency graph, each after every component it depends on
/// (Tarjan's algorithm, which completes a component only after those it reaches; written
/// without recursion, so a long chain of predicates cannot exhaust the stack). `reads` has the head of
/// each rule with every predicate of its body.
pub(crate) fn components<'a>(
    derived: &[Symbol],
    reads: impl Iterator<Item = (&'a Symbol, &'a Symbol)>,
) -> Vec<Component> {
    let index: BTreeMap<&Symbol, usize> = derived.iter().enumerate().map(|(i, p)| (p, i)).collect();
    let mut edges: Vec<BTreeSet<usize>> = vec![BTreeSet::new(); derived.len()];
    for (head, read) in reads {
        if let (Some(h), Some(r)) = (index.get(head), index.get(read)) {
            edges[*h].insert(*r);
        }
    }
    let next: Vec<Vec<usize>> = edges.into_iter().map(|e| e.into_iter().collect()).collect();

    let n = derived.len();
    const NONE: usize = usize::MAX;
    let (mut order, mut low, mut of) = (vec![NONE; n], vec![0; n], vec![NONE; n]);
    let (mut on_stack, mut stack, mut found) = (vec![false; n], Vec::new(), Vec::<Vec<usize>>::new());
    let mut counter = 0;
    for root in 0..n {
        if order[root] != NONE {
            continue;
        }
        // The calls in progress: a vertex and how many of its successors it has visited.
        let mut calls = vec![(root, 0)];
        order[root] = counter;
        low[root] = counter;
        counter += 1;
        stack.push(root);
        on_stack[root] = true;
        while let Some(&(v, visited)) = calls.last() {
            if let Some(&w) = next[v].get(visited) {
                calls.last_mut().expect("a call").1 += 1;
                if order[w] == NONE {
                    order[w] = counter;
                    low[w] = counter;
                    counter += 1;
                    stack.push(w);
                    on_stack[w] = true;
                    calls.push((w, 0));
                } else if on_stack[w] {
                    low[v] = low[v].min(order[w]);
                }
                continue;
            }
            calls.pop();
            if let Some(&(u, _)) = calls.last() {
                low[u] = low[u].min(low[v]);
            }
            if low[v] == order[v] {
                let mut members = Vec::new();
                loop {
                    let w = stack.pop().expect("a vertex of the component");
                    on_stack[w] = false;
                    of[w] = found.len();
                    members.push(w);
                    if w == v {
                        break;
                    }
                }
                members.sort_unstable();
                found.push(members);
            }
        }
    }
    found
        .iter()
        .enumerate()
        .map(|(c, members)| {
            let after: BTreeSet<usize> =
                members.iter().flat_map(|v| next[*v].iter().map(|w| of[*w])).filter(|d| *d != c).collect();
            Component {
                preds: members.iter().map(|v| derived[*v].clone()).collect(),
                after: after.into_iter().collect(),
            }
        })
        .collect()
}

/// What evaluating a component gives: the relations of its predicates (ascending and
/// distinct), its rounds, its inferences, what each round did, and the plan it took if that was not the joins.
type Evaluated<D> = (Vec<(Symbol, Lies<D>)>, usize, u64, Vec<RoundReport>, Option<Took>);

/// What a round of joins reads: the relations of the components below, complete, and all rows of its own; whether it is the `first`; and whether the
/// round may begin `again` in another way, which reads what the last one added too.
struct Given<'a, D: Device> {
    known: &'a BTreeMap<Symbol, Table<D>>,
    full: &'a AllRows<D>,
    first: bool,
    again: bool,
    /// Whether another way than joins may be the better one.
    doubt: Option<Doubt<'a>>,
}

/// When a round of joins is given up for a better way: if one join has so many `pairs`, and a sample says that the round derives its new rows [`OFTEN`]. That it was
/// `taken` is told.
#[derive(Clone, Copy)]
struct Doubt<'a> {
    pairs: usize,
    taken: &'a Cell<bool>,
}

/// How many pairs have to lead to a new row for that, on average. (Measured on a Threadripper and on an RTX 4090 over some thirty recursions: in most that gain by it more than
/// 7 do in the round that is asked about, in those that gain the least 1.5 to 1.8.)
const OFTEN: f64 = 1.5;

/// What a round of joins adds to each predicate of the component, and nothing is changed but the inferences. It reads what the last round added,
/// `delta`, and gives that back early, unless it may be needed again.
fn round_of_joins<D: Device>(
    run: &mut Evaluator<'_, D>,
    job: &Job<'_>,
    given: Given<'_, D>,
    delta: &mut BTreeMap<Symbol, Table<D>>,
) -> Res<BTreeMap<Symbol, Table<D>>> {
    let Job { rules, preds, .. } = *job;
    let Given { full, again, doubt, .. } = given;
    let mut heads = match doubt {
        None => heads_of(run, job, &given, delta)?,
        Some(doubt) => {
            let often = || derived_often(run, job, &given, doubt, delta);
            let asks = Cell::new(Some((doubt.pairs, &often as &dyn Fn() -> Res<bool>)));
            let mut asking = Evaluator { doubt: asks, inferences: 0, ..*run };
            let heads = heads_of(&mut asking, job, &given, delta)?;
            let inferences = asking.inferences;
            run.inferences += inferences;
            heads
        }
    };
    // The rules have read what the last round added.
    if !again {
        delta.clear();
    }

    // What is new, against the relations as the round found them.
    let mut next: BTreeMap<Symbol, Table<D>> = BTreeMap::new();
    for p in preds {
        let cols = 1 + rules.arity[p];
        let new = match heads.remove(p) {
            None => run.empty(rules.arity[p])?,
            Some(tables) => run.fresh(run.union(tables, cols)?, &full[p])?,
        };
        next.insert(p.clone(), new);
    }
    Ok(next)
}

/// The head rows of a round of joins, per predicate, as often as they are derived.
fn heads_of<'a, D: Device>(
    run: &mut Evaluator<'_, D>,
    job: &Job<'a>,
    Given { known, full, first, .. }: &Given<'_, D>,
    delta: &BTreeMap<Symbol, Table<D>>,
) -> Res<BTreeMap<&'a Symbol, Vec<Table<D>>>> {
    let Job { own, preds, .. } = *job;
    let mut heads: BTreeMap<&Symbol, Vec<Table<D>>> = BTreeMap::new();
    for &rule in own {
        let inside = rule.inside(preds);
        // In the first round a rule is evaluated once; the relations of the component
        // are empty then. Later, once for each atom on a predicate of the component,
        // which reads the delta; atoms on other predicates read complete relations.
        let variants: Vec<Option<usize>> =
            if *first { vec![None] } else { inside.iter().map(|i| Some(*i)).collect() };
        for restricted in variants {
            let mut sources: Vec<&Table<D>> = Vec::with_capacity(rule.steps.len());
            for (i, step) in rule.steps.iter().enumerate() {
                // In the first round the one table that there is, an empty one.
                let all = || full.get(&step.pred).map(|held| &held.tables[0]);
                let source = if restricted == Some(i) { delta.get(&step.pred) } else { all() };
                sources.push(
                    source
                        .or_else(|| known.get(&step.pred))
                        .ok_or(format!("`{}` was read before it was computed", step.pred))?,
                );
            }
            // An empty relation of a positive atom makes the rule derive nothing; one of a
            // negated atom removes nothing.
            if rule
                .steps
                .iter()
                .zip(&sources)
                .any(|(s, t)| !s.negated && s.aggregate.is_none() && t.rows == 0)
            {
                continue;
            }
            if let Some(rows) = run.fire(rule, &sources)? {
                heads.entry(&rule.head).or_default().push(rows);
            }
        }
    }
    Ok(heads)
}

/// Of how many values a sample takes one: the first of these numbers by which the pairs that called for it are no more than [`SAMPLED`].
const PARTS: [u32; 5] = [7, 31, 127, 509, 2_039];
const SAMPLED: usize = 1 << 14;

/// Whether a round of joins derives rows that often, counting those that are there already: a guess from the rows with some values, scattered over all, in one place of
/// the head. All ways to these rows count, as the same round tells which for them alone goes through the rules.
fn derived_often<D: Device>(
    run: &Evaluator<'_, D>,
    job: &Job<'_>,
    given: &Given<'_, D>,
    doubt: Doubt<'_>,
    delta: &BTreeMap<Symbol, Table<D>>,
) -> Res<bool> {
    doubt.taken.set(true);
    let enough = |part: &u32| doubt.pairs / *part as usize <= SAMPLED;
    let part = Some(PARTS.into_iter().find(enough).unwrap_or(PARTS[PARTS.len() - 1]));
    let mut some = Evaluator { inferences: 0, doubt: Cell::new(None), part, ..*run };
    let heads = match heads_of(&mut some, job, given, delta) {
        // Few values have most of the rows, or the atoms before the first one with a variable of the head have too many: it remains unknown.
        Err(why) if why.contains(TOO_LARGE) => return Ok(false),
        heads => heads?,
    };
    let mut new = 0;
    for (p, tables) in heads {
        new += some.fresh(some.union(tables, 1 + job.rules.arity[p])?, &given.full[p])?.rows;
    }
    Ok(some.inferences as f64 > OFTEN * new as f64)
}

/// A first round has at least so many pairs before anybody asks whether there is a better way than joins.
const FIRST_PAIRS: usize = if cfg!(small_pieces) { 64 } else { 1 << 20 };

/// What came of a first round that had two ways: what it adds to each predicate, or the whole component if none of its rules is recursive.
enum Begun<D: Device> {
    Joined(BTreeMap<Symbol, Table<D>>),
    Whole(Evaluated<D>),
}

/// The first round by joins, or by indices if the joins would have many pairs, and a sample derives most rows several times; or if there is no memory for the joins.
fn first_round<D: Device>(
    run: &mut Evaluator<'_, D>,
    job: &Job<'_>,
    known: &BTreeMap<Symbol, Table<D>>,
    (full, delta): (&AllRows<D>, &mut BTreeMap<Symbol, Table<D>>),
    looked: &Looked,
    report: &mut Vec<RoundReport>,
) -> Res<Begun<D>> {
    let Job { rules, own, preds, .. } = *job;
    let forced = rules.dense == Dense::Lookups;
    let joins = |run: &mut Evaluator<'_, D>, most: usize, delta: &mut BTreeMap<Symbol, Table<D>>| {
        run.most = most;
        round_of_joins(run, job, Given { known, full, first: true, again: true, doubt: None }, delta)
    };
    let read: usize = looked.passing.iter().map(|p| known[p].rows).sum();
    let mut next = match forced {
        true => Err(TOO_LARGE.into()),
        false => joins(run, (8 * read).max(FIRST_PAIRS), delta),
    };
    for doubtful in [!forced, false] {
        if !matches!(&next, Err(why) if why.contains(TOO_LARGE)) {
            break;
        }
        run.inferences = 0;
        if let Some(ended) = by_index(run, preds, looked, known, (full, delta), (forced, doubtful), report)? {
            if own.iter().all(|rule| rule.inside(preds).is_empty()) {
                return Ok(Begun::Whole(ended));
            }
            let (relations, _, inferences, ..) = ended;
            run.inferences = inferences;
            let there = relations.into_iter().map(|(p, lies)| {
                let Lies::Host(table) = lies else { unreachable!("it was made on the host") };
                Ok((p, run.table_that(true, run.device.upload(&table.data)?, table.rows, table.cols)))
            });
            return Ok(Begun::Joined(there.collect::<Res<_>>()?));
        }
        if doubtful || forced {
            next = joins(run, usize::MAX, delta);
        }
    }
    next.map(Begun::Joined)
}

/// The least fixpoint of the rules for the predicates `preds`, one component, semi-naive.
/// `known` has the tables and the relations of every component it depends on, complete. It
/// goes on from `between`, if that is given, until it is finished or not to stay here.
fn component<D: Device>(
    device: &D,
    job: &Job<'_>,
    known: &BTreeMap<Symbol, Table<D>>,
    between: Option<Between>,
    stays: Stays<'_>,
) -> Res<Ended<Evaluated<D>>> {
    let Job { limit, rules, own, preds, dense: placed, .. } = *job;
    // The relation of the component, and its rules, if they may become products.
    let mut form = match preds {
        [p] if rules.dense != Dense::Never => recursion(rules, own, p).map(|form| (p, form)),
        _ => None,
    };
    // Its rules as chains, unless they keep an argument: then it falls apart into the values of that.
    let mut chains = match rules.dense {
        Dense::Chains => chained(rules, own, preds),
        Dense::Auto if form.as_ref().is_none_or(|(_, form)| form.keeps().is_none()) => {
            chained(rules, own, preds)
        }
        _ => None,
    };
    let mut looked = match rules.dense {
        Dense::Lookups => looked_up(rules, own, preds),
        Dense::Auto if form.is_none() && chains.is_none() => looked_up(rules, own, preds),
        _ => None,
    };
    let mut first = match rules.dense {
        Dense::Auto | Dense::Lookups if between.is_none() => looked_up_first(rules, own, preds),
        _ => None,
    };
    let mut ahead: Option<Ahead> = None;
    let mut run = Evaluator::new(device, limit);
    // Beside the delta of one such atom, a rule reads all rows of the others.
    let read_whole: BTreeSet<&Symbol> = own
        .iter()
        .map(|rule| (rule, rule.inside(preds)))
        .filter(|(_, atoms)| atoms.len() > 1)
        .flat_map(|(rule, atoms)| atoms.into_iter().map(|i| &rule.steps[i].pred))
        .collect();
    let mut full: BTreeMap<Symbol, Layers<D>> = BTreeMap::new();
    let mut delta: BTreeMap<Symbol, Table<D>> = BTreeMap::new();
    for p in preds {
        full.insert(
            p.clone(),
            Layers { tables: vec![run.empty(rules.arity[p])?], whole: read_whole.contains(p) },
        );
        delta.insert(p.clone(), run.empty(rules.arity[p])?);
    }

    let mut rounds = 0;
    let mut report = Vec::new();
    if let Some(left) = between {
        let here =
            |t: Coded| -> Res<Table<D>> { Ok(run.table_that(true, device.upload(&t.data)?, t.rows, t.cols)) };
        for (p, rows, added) in left.relations {
            full.get_mut(&p).expect("its relation").tables = vec![here(rows)?];
            delta.insert(p, here(added)?);
        }
        (rounds, report, run.inferences) = (left.rounds, left.report, left.inferences);
        ahead = left.ahead;
    }
    if rounds > 0 && ahead.is_none() {
        form = None;
    }
    let read =
        chains.as_ref().map(|chains| chains.read(known)).or(looked.as_ref().map(|looked| looked.read(known)));
    let mut lost = Lost::against(read.unwrap_or(0));
    for round in report.iter().skip(1) {
        lost.round(round.time, round.added.iter().map(|(_, rows)| rows).sum());
    }
    let held_by = |full: &AllRows<D>| -> usize { full.values().map(Layers::rows).sum() };
    // How many rows were held when a sample was taken last.
    let mut asked = 0;
    loop {
        let started = std::time::Instant::now();
        let inferences_before = run.inferences;
        let begun = match first.take() {
            Some(looked) => {
                match first_round(&mut run, job, known, (&full, &mut delta), &looked, &mut report)? {
                    Begun::Joined(next) => Some(next),
                    Begun::Whole(ended) => return Ok(Ended::Whole(ended)),
                }
            }
            None => None,
        };
        // Beside another way a round of joins may have so many pairs only, and that one is too large for them is no error.
        let beside = (chains.is_some() || looked.is_some()) && rounds > 0;
        let held = held_by(&full);
        run.most = if beside { lost.most(held) } else { usize::MAX };
        // With fewer pairs it can pay already, if most of them find what is there. A sample tells, which is not taken in every round again.
        let taken = Cell::new(false);
        let doubt =
            (beside && held >= 4 * asked).then(|| Doubt { pairs: lost.doubtful(held), taken: &taken });
        let given = Given { known, full: &full, first: rounds == 0, again: beside, doubt };
        let next = begun.map_or_else(|| round_of_joins(&mut run, job, given, &mut delta), Ok);
        if taken.get() {
            asked = held;
        }
        let next = match next {
            Err(why) if beside && why.contains(TOO_LARGE) => {
                run.inferences = inferences_before;
                None
            }
            next => Some(next?),
        };
        let refused = next.is_none();
        if let Some(next) = next {
            rounds += 1;
            let added: usize = next.values().map(|new| new.rows).sum();
            report.push(RoundReport {
                added: preds.iter().map(|p| (p.clone(), next[p].rows)).collect(),
                inferences: run.inferences - inferences_before,
                time: started.elapsed(),
            });
            if added == 0 && !(rounds == 1 && rules.dense == Dense::Always && form.is_some()) {
                break;
            }
            for (p, new) in &next {
                run.add(full.get_mut(p).expect("its relation"), new)?;
            }
            delta = next;
            if let (1, Some((p, form))) = (rounds, &form) {
                ahead = Ahead::of(&run, rules.dense, form, known, &full[*p].tables[0])?;
                if let (Some(ahead), Some(argument)) = (&ahead, form.keeps()) {
                    let first = columns(device, &full[*p].tables[0])?;
                    let values = Values::of(form, argument, ahead, &first);
                    let apart = match rules.dense {
                        Dense::Apart => true,
                        Dense::Auto => values.pay(),
                        _ => false,
                    };
                    if apart {
                        let constants = &ahead.domain.constants;
                        let ended =
                            value_by_value(&run, p, &values, rules.weigh, constants, report, started)?;
                        return Ok(Ended::Whole(ended));
                    }
                }
            }
            // Adding the new rows to the relation is work of the round.
            report.last_mut().expect("this round").time = started.elapsed();
            if let Some((p, recursion)) = &form {
                let (first, held, added) = (report[0].added[0].1, full[*p].rows(), delta[*p].rows);
                if let Some(ahead) =
                    ahead.take_if(|ahead| ahead.pays(rules.dense, &recursion.shapes, first, held, added))
                {
                    let full = run.whole(full.remove(*p).expect("its relation"))?;
                    let delta = delta.remove(*p).expect("its relation");
                    let from = Joined { full, delta, rounds, inferences: run.inferences, report };
                    let forced = rules.dense == Dense::Always;
                    return Ok(Ended::Whole(dense(&run, p, recursion, ahead, from, forced, placed)?));
                }
                if ahead.is_none() {
                    form = None;
                }
            }
            if rounds > 1 {
                lost.round(started.elapsed(), added);
            }
        }
        let forced = rules.dense == Dense::Chains;
        if let Some(chains) = chains.take_if(|_| forced || refused || lost.enough(held_by(&full))) {
            for rows in full.values_mut() {
                run.join_up(rows, usize::MAX)?;
            }
            // Whether a round is large enough for the matrices, if it may become products and there is memory for them.
            let heavy = |inferences: u64| match (&ahead, &form) {
                (Some(ahead), Some((_, form))) => {
                    inferences > ahead.elements() as u64 / BY_ROWS && ahead.fits(&form.shapes)
                }
                _ => false,
            };
            match row_by_row(
                &run,
                preds,
                &chains,
                known,
                (&mut full, &mut delta),
                (forced, &heavy),
                &mut report,
            )? {
                None => {}
                Some(ByRows::Whole(ended)) => return Ok(Ended::Whole(ended)),
                Some(ByRows::Left { full, delta, inferences }) => {
                    let here = |t: Vec<u32>| -> Res<Table<D>> {
                        Ok(run.table_that(true, device.upload(&t)?, t.len() / 3, 3))
                    };
                    let (full, delta, rounds) = (here(full)?, here(delta)?, report.len());
                    let from = Joined { full, delta, rounds, inferences, report };
                    let (Some((p, form)), Some(ahead)) = (form.take(), ahead.take()) else {
                        unreachable!("only a component that may become products is left")
                    };
                    return Ok(Ended::Whole(dense(&run, p, &form, ahead, from, false, placed)?));
                }
            }
        }
        let forced = rules.dense == Dense::Lookups;
        if let Some(looked) = looked.take_if(|_| forced || refused || lost.enough(held_by(&full))) {
            for rows in full.values_mut() {
                run.join_up(rows, usize::MAX)?;
            }
            if let Some(ended) =
                by_index(&run, preds, &looked, known, (&full, &delta), (forced, false), &mut report)?
            {
                return Ok(Ended::Whole(ended));
            }
        }
        if refused {
            // With few constants the joins have to do it, whatever it takes.
            continue;
        }
        let tables = full.values().flat_map(|held| &held.tables);
        let held = tables.chain(delta.values()).map(|t| t.rows * t.cols).sum();
        if !stays((run.inferences - inferences_before) as usize, held) {
            let fetched = |t: &Table<D>| -> Res<Coded> {
                Ok(Coded {
                    data: Arc::new(device.download(&t.data, t.rows * t.cols)?),
                    rows: t.rows,
                    cols: t.cols,
                })
            };
            let relations = full
                .into_iter()
                .map(|(p, held)| {
                    let added = fetched(&delta[&p])?;
                    Ok((p, fetched(&run.whole(held)?)?, added))
                })
                .collect::<Res<_>>()?;
            return Ok(Ended::Between(Between {
                relations,
                rounds,
                inferences: run.inferences,
                report,
                ahead,
            }));
        }
    }
    let whole = |(p, held)| Ok((p, Lies::Device(run.whole(held)?)));
    let relations = full.into_iter().map(whole).collect::<Res<_>>()?;
    Ok(Ended::Whole((relations, rounds, run.inferences, report, None)))
}

/// A recursive rule of a dense component, by the product it adds each round. A number is a place in
/// the list of the relations multiplied.
#[derive(Clone, Copy, PartialEq, Eq)]
enum Shape {
    /// `p(x, z) :- p(x, y), e(y, z)`: `P · E`.
    Right(usize),
    /// `p(x, z) :- e(x, y), p(y, z)`: `E · P`.
    Left(usize),
    /// `p(x, z) :- e(x, u), p(u, v), f(v, z)`: `E · P · F`.
    Both(usize, usize),
    /// `p(x, z) :- p(x, y), p(y, z)`: `P · P`.
    Square,
}

/// A relation of pairs that the dense plan multiplies.
enum Pairs {
    /// All rows of a binary relation.
    All(Symbol),
    /// Two of the columns of an atom, by a rule that has this atom alone and the tests on its
    /// variables. A pair is there as often as the atom has rows for it: so often the joins meet it.
    Of(Compiled),
}

impl Pairs {
    /// The relation that they are of.
    fn pred(&self) -> &Symbol {
        match self {
            Pairs::All(e) => e,
            Pairs::Of(rule) => &rule.head,
        }
    }

    /// The pairs, ascending, as a table. `None` if there is no memory for them.
    fn read<D: Device>(
        &self,
        on: &Evaluator<'_, D>,
        known: &BTreeMap<Symbol, Table<D>>,
    ) -> Res<Option<Vec<u32>>> {
        let read = |e: &Symbol| known.get(e).ok_or(format!("`{e}` was read before it was computed"));
        Ok(Some(match self {
            Pairs::All(e) => columns(on.device, read(e)?)?,
            Pairs::Of(rule) => {
                // Its pairs, and their order, are what the joins do not need: without memory
                // for them the component stays with the joins.
                if on.sized(read(&rule.head)?.rows, 3, 4).is_err() {
                    return Ok(None);
                }
                // Its rows are no inferences.
                let mut aside = Evaluator::new(on.device, on.limit);
                match aside.fire(rule, &[read(&rule.head)?])? {
                    Some(found) => columns(on.device, &aside.sorted(found)?)?,
                    None => Vec::new(),
                }
            }
        }))
    }
}

/// The recursive rules of a component of binary predicates, as chains of pairs.
struct Chained {
    rules: Vec<Chain>,
    pairs: Vec<Pairs>,
}

impl Chained {
    /// How many rows the relations have that the rules read, those of the component aside.
    fn read<D: Device>(&self, known: &BTreeMap<Symbol, Table<D>>) -> usize {
        let read: BTreeSet<&Symbol> = self.pairs.iter().map(Pairs::pred).collect();
        read.iter().filter_map(|p| known.get(*p)).map(|t| t.rows).sum()
    }
}

/// What it takes to number a row and to put it into lists, in nanoseconds: some 50 on an Apple M3 Ultra and on an AMD Threadripper, as long as one thread did most of it. All
/// threads do since, and take less; but a new row of a small recursion over a large table takes more afterwards, and the rule below was weighed with this number.
const LISTED: f64 = 50.0;

/// What the joins of a recursion have lost against going by lists ([`crate::chains`], [`crate::lookups`]).
///
/// To go over to the lists has a price: every row that the rules read and every one that is held so far is put into them. From then on a round takes
/// about as much for each new row, and next to nothing for what it finds again and for what it does not look at. A round of joins takes what it takes:
/// inference by inference, and often a look at all that the rules read. The joins are left as soon as they have lost half of the price, or an eighth of it in one
/// round, since where one round loses much the next ones mostly do. So a recursion that finds few rows twice ends with joins, above all on a graphics
/// card, and so does a small one over a large table. (On the rounds of fifteen programs, on two processors and two graphics cards, this took 1.3 times as long
/// on average as the best of eight such rules did for each, and joins to the end 2.3 to 3.6 times.)
struct Lost {
    /// The rows that the rules read, those of the component aside.
    read: usize,
    /// In nanoseconds: in all rounds, and in the last one.
    all: f64,
    last: f64,
}

impl Lost {
    fn against(read: usize) -> Lost {
        Lost { read, all: 0.0, last: 0.0 }
    }

    /// A round of joins, the first one aside, took so long and added so many rows.
    fn round(&mut self, time: std::time::Duration, added: usize) {
        self.last = time.as_nanos() as f64 - LISTED * added as f64;
        self.all = (self.all + self.last).max(0.0);
    }

    /// Whether to go over, with so many rows held.
    fn enough(&self, held: usize) -> bool {
        (2.0 * self.all).max(8.0 * self.last) >= LISTED * (self.read + held) as f64
    }

    /// The most pairs that a join may have: with more it takes longer than to go over at once, and far more memory.
    fn most(&self, held: usize) -> usize {
        (8 * (self.read + held)).max(1 << 16)
    }

    /// The pairs from which on a join is worth a sample: half as many as rows are read or held, and not a few.
    fn doubtful(&self, held: usize) -> usize {
        ((self.read + held) / 2).max(DOUBTFUL).min(self.most(held))
    }
}

/// With fewer pairs a round of joins is over before a sample has told anything.
const DOUBTFUL: usize = if cfg!(small_pieces) { 16 } else { 1 << 17 };

/// The recursive rules of the component of these predicates, if all of them are chains: the atoms lead from the first variable of the head to the
/// second, each to the next by one variable that stands in no other atom; so an atom on the component has two distinct variables. One of another
/// component may have constants, more columns and tests on its own variables. All columns are of one kind.
fn chained(rules: &Rules, own: &[&Compiled], preds: &[Symbol]) -> Option<Chained> {
    let kind = kinds(rules, &preds[0]).first().copied()?;
    if preds.iter().any(|p| kinds(rules, p) != [kind; 2]) {
        return None;
    }
    let mut pairs = Vec::new();
    let recursive = own.iter().filter(|rule| rule.steps.iter().any(|s| preds.contains(&s.pred)));
    let rules = recursive.map(|rule| chain(rule, preds, rules, &mut pairs)).collect::<Option<Vec<_>>>()?;
    (!rules.is_empty()).then_some(Chained { rules, pairs })
}

fn chain(rule: &Compiled, preds: &[Symbol], rules: &Rules, pairs: &mut Vec<Pairs>) -> Option<Chain> {
    let head = preds.iter().position(|p| *p == rule.head)?;
    let (x, z) = match rule.slots.as_slice() {
        [HeadSlot::Var(x), HeadSlot::Var(z)] if x != z => (*x, *z),
        _ => return None,
    };
    if rule.steps.iter().any(|s| s.negated || s.aggregate.is_some()) {
        return None;
    }
    let is_own = |s: &Step| preds.contains(&s.pred);
    let has = |s: &Step, v: usize| s.vars.iter().any(|(w, _)| *w == v);
    // Each test goes with an atom of another component that has all its variables, or asks that the ends differ.
    let mut differ = false;
    let mut tests: Vec<Vec<Post>> = rule.steps.iter().map(|_| Vec::new()).collect();
    for post in &rule.posts {
        let Post::Test(test) = post else { return None };
        if let Check { op: NE, left: Operand::Var(a), right: Operand::Var(b), .. } = test {
            if (*a, *b) == (x, z) || (*a, *b) == (z, x) {
                differ = true;
                continue;
            }
        }
        let within = |s: &Step| {
            [&test.left, &test.right].iter().all(|o| match o {
                Operand::Code(_) => true,
                Operand::Var(v) => has(s, *v),
            })
        };
        let at = rule.steps.iter().position(|s| !is_own(s) && within(s))?;
        tests[at].push(Post::Test(Check { at: 0, ..test.clone() }));
    }
    // From one end to the other.
    let mut left: Vec<usize> = (0..rule.steps.len()).collect();
    let mut links = Vec::with_capacity(left.len());
    let mut at = x;
    while !left.is_empty() {
        let mut here = left.iter().copied().filter(|i| has(&rule.steps[*i], at));
        let (Some(i), None) = (here.next(), here.next()) else { return None };
        left.retain(|other| *other != i);
        let atom = &rule.steps[i];
        // What it has in common with the atoms that are left, or at last the other end. An end that stands in a second atom gives two ways to
        // go on somewhere, or none.
        let mut ahead = atom.vars.iter().map(|(v, _)| *v).filter(|v| {
            *v != at && if left.is_empty() { *v == z } else { left.iter().any(|j| has(&rule.steps[*j], *v)) }
        });
        let (Some(to), None) = (ahead.next(), ahead.next()) else { return None };
        let column = |v: usize| atom.vars.iter().find(|(w, _)| *w == v).map(|(_, c)| *c);
        let back = column(at)? > column(to)?;
        links.push(match preds.iter().position(|p| *p == atom.pred) {
            Some(pred) => Link::Own { pred, back },
            None => {
                let ends = if back { (to, at) } else { (at, to) };
                let of_atom = std::mem::take(&mut tests[i]);
                Link::Fixed { relation: side(atom, ends, of_atom, &preds[head], rules, pairs)?, back }
            }
        });
        at = to;
    }
    Some(Chain { head, links, differ })
}

/// The component of these predicates between two rounds, with all rows and those of the last round, row by row ([`crate::chains`]), on the host. Its rows, its
/// rounds and its inferences are those of the joins. `None` if it has too few constants for that, unless it is `forced`, or if there is no memory for
/// what is read. It is left before a round whose inferences are `heavy`. The rows on the device are gone, unless it is `None`.
fn row_by_row<D: Device>(
    on: &Evaluator<'_, D>,
    preds: &[Symbol],
    form: &Chained,
    known: &BTreeMap<Symbol, Table<D>>,
    (held, last): (&mut AllRows<D>, &mut BTreeMap<Symbol, Table<D>>),
    (forced, heavy): (bool, &dyn Fn(u64) -> bool),
    report: &mut Vec<RoundReport>,
) -> Res<Option<ByRows<D>>> {
    let mut started = std::time::Instant::now();
    let read = |table: &Table<D>| columns(on.device, table);
    let all = preds.iter().map(|p| read(&held[p].tables[0])).collect::<Res<Vec<Vec<u32>>>>()?;
    let new = preds.iter().map(|p| read(&last[p])).collect::<Res<Vec<Vec<u32>>>>()?;
    let mut others = Vec::with_capacity(form.pairs.len());
    for pairs in &form.pairs {
        let Some(table) = pairs.read(on, known)? else { return Ok(None) };
        others.push(table);
    }
    let tables = all.iter().chain(&others).map(|t| both(t));
    let domain = Domain::of(tables.flat_map(|(first, second)| [first, second]));
    let n = domain.constants.len();
    if !forced && n < DENSE_LEAST {
        return Ok(None);
    }
    // From here on the host has the component, and the joins do not come back: their rows go, and the memory that the device
    // keeps for further rounds.
    held.clear();
    last.clear();
    on.device.rest();
    let list = |table: &Vec<u32>| List::of_parts(n, domain.parts(both(table)));
    let every: Vec<List> = all.iter().map(list).collect();
    // After the first round the new rows are all that there are.
    let some = new.iter().zip(&all).map(|(new, all)| (new.len() < all.len()).then(|| list(new)));
    let some: Vec<Option<List>> = some.collect();
    let last: Vec<&List> = some.iter().zip(&every).map(|(some, all)| some.as_ref().unwrap_or(all)).collect();
    let fixed = others.iter().map(|table| Fixed::of(list(table))).collect();
    drop((all, new, others));
    let mut component = Chains::new(n, &form.rules, fixed, &every, &last);
    drop((every, some));
    let room = on.device.room().map_or(usize::MAX, |bytes| bytes / (5 * size_of::<u32>()));
    let most = on.limit.min(NONE as usize / 3).min(room);
    let mut inferences = on.inferences;
    let ended = component.run(most, heavy, &mut |round| {
        inferences += round.inferences;
        report.push(RoundReport {
            added: preds.iter().cloned().zip(round.added).collect(),
            inferences: round.inferences,
            time: std::mem::replace(&mut started, std::time::Instant::now()).elapsed(),
        });
    });
    let too_large = |()| format!("a table of more than {most} rows and 3 columns is {TOO_LARGE}");
    if ended.map_err(too_large)? {
        let (delta, full) =
            (component.added_tables(&domain.constants).pop(), component.tables(&domain.constants).pop());
        let (delta, full) = (delta.unwrap_or_default(), full.unwrap_or_default());
        return Ok(Some(ByRows::Left { full, delta, inferences }));
    }
    let tables = component.tables(&domain.constants).into_iter().zip(preds);
    let relations = tables
        .map(|(data, p)| {
            let rows = data.len() / 3;
            (p.clone(), Lies::Host(Coded { data: Arc::new(data), rows, cols: 3 }))
        })
        .collect();
    let took = Some(Took::Rows);
    Ok(Some(ByRows::Whole((relations, report.len(), inferences, std::mem::take(report), took))))
}

/// A computation of a rule for [`crate::lookups`]: an atom of a relation that has a row for all that the operands can be, with the result. The variables among
/// the operands are its first columns, the result is the last one.
#[derive(Clone)]
struct Function {
    op: u32,
    operands: [Operand; 2],
    /// The rule and its atom.
    at: (usize, usize),
}

/// How many rows the relation of a [`Function`] may have.
const COMBINED: usize = 1 << 20;

/// The recursive rules of a component for [`crate::lookups`], with the codes of their constants, and the other predicates that they read.
struct Looked {
    rules: Vec<lookups::Rule>,
    others: Vec<Symbol>,
    /// Their computations, in the order of the bodies. Their relations stand behind those of the other predicates.
    functions: Vec<Function>,
    /// For a first round: the relations whose rows take the part of new ones, as predicates behind those of the component.
    passing: Vec<Symbol>,
}

impl Looked {
    /// How many rows the relations have that the rules read, those of the component aside.
    fn read<D: Device>(&self, known: &BTreeMap<Symbol, Table<D>>) -> usize {
        self.others.iter().filter_map(|p| known.get(p)).map(|t| t.rows).sum()
    }

    /// The rows of the computations, for the relations that the others have: columns of codes, one after the other, behind one that says nothing. `None` if one of
    /// them has too many, or a result that is no code: only the joins know whether a rule comes to it.
    fn computed(&self, preds: usize, others: &[(Vec<u32>, usize)]) -> Option<Vec<(Vec<u32>, usize)>> {
        let mut found: Vec<(Vec<u32>, usize)> = Vec::new();
        for function in &self.functions {
            let rule = &self.rules[function.at.0];
            // What a variable can be: the values of a column where it stands, of the atom with the fewest rows, or the results that it is.
            let values = |v: usize| -> Option<Vec<u32>> {
                let columns = rule.atoms[..function.at.1].iter().filter(|atom| !atom.negated);
                let columns = columns.filter_map(|atom| {
                    let j = atom.args.iter().position(|arg| *arg == lookups::Arg::Var(v))?;
                    let e = match atom.of {
                        lookups::Of::Fixed(e) => e,
                        // The one that the rule begins with, behind the predicates of the component.
                        lookups::Of::Own(p) => {
                            let first = self.passing.get(p.checked_sub(preds)?)?;
                            self.others.iter().position(|other| other == first)?
                        }
                    };
                    let (data, rows) = others.get(e).or_else(|| found.get(e - others.len()))?;
                    Some(&data[(1 + j) * rows..(2 + j) * rows])
                });
                let column = columns.min_by_key(|column| column.len())?;
                Some(Domain::of([column].into_iter()).constants)
            };
            let each = |operand: &Operand| match operand {
                Operand::Var(v) => values(*v),
                Operand::Code(code) => Some(vec![*code]),
            };
            let [left, right] = &function.operands;
            let same = matches!((left, right), (Operand::Var(v), Operand::Var(w)) if v == w);
            let (a, b) = (each(left)?, if same { vec![0] } else { each(right)? });
            if a.len().saturating_mul(b.len()) > COMBINED {
                return None;
            }
            let mut columns: [Vec<u32>; 3] = Default::default();
            for (x, y) in a.iter().flat_map(|x| b.iter().map(move |y| (*x, if same { *x } else { *y }))) {
                let number = |code: u32| i64::from(code) - i64::from(ZERO);
                if let Some(result) = crate::device::arith_of(function.op, number(x), number(y)).ok()? {
                    [x, y, result]
                        .into_iter()
                        .zip(&mut columns)
                        .for_each(|(value, column)| column.push(value));
                }
            }
            let rows = columns[2].len();
            let [x, y, result] = columns;
            let mut data = vec![0; rows];
            if matches!(left, Operand::Var(_)) {
                data.extend(x);
            }
            if matches!(right, Operand::Var(_)) && !same {
                data.extend(y);
            }
            data.extend(result);
            found.push((data, rows));
        }
        Some(found)
    }
}

/// The recursive rules of the component of these predicates, if indices can evaluate them: all relations have one to four columns, and nothing is
/// aggregated or computed (the language has no computations in a recursion).
fn looked_up(rules: &Rules, own: &[&Compiled], preds: &[Symbol]) -> Option<Looked> {
    let recursive = |rule: &Compiled| !rule.inside(preds).is_empty();
    converted(rules, own.iter().copied().filter(|rule| recursive(rule)), preds)
        .filter(|looked| looked.functions.is_empty())
}

/// The rules that are not recursive, if indices can evaluate all of them, and one may derive rows several times. One atom of each takes the part of the new
/// rows: that with the most variables which the head has before its last column, so that rows with the same beginning are derived one after the other.
fn looked_up_first(rules: &Rules, own: &[&Compiled], preds: &[Symbol]) -> Option<Looked> {
    let first = |rule: &Compiled| rule.inside(preds).is_empty();
    let mut looked = converted(rules, own.iter().copied().filter(|rule| first(rule)), preds)?;
    // Computations are atoms that no rule begins with.
    let read = |of: lookups::Of| matches!(of, lookups::Of::Fixed(e) if e < looked.others.len());
    let positive = |atom: &lookups::Atom| !atom.negated && read(atom.of);
    let atoms = |rule: &lookups::Rule| rule.atoms.iter().filter(|atom| positive(atom)).count();
    if looked.rules.iter().all(|rule| atoms(rule) < 2) {
        return None;
    }
    let count = looked.others.len();
    for rule in &mut looked.rules {
        let begins = &rule.slots[..rule.slots.len() - 1];
        let shared = |atom: &lookups::Atom| begins.iter().filter(|slot| atom.args.contains(slot)).count();
        let read = |of: lookups::Of| matches!(of, lookups::Of::Fixed(e) if e < count);
        let positive = rule.atoms.iter().enumerate().filter(|(_, atom)| !atom.negated && read(atom.of));
        let (at, _) = positive.max_by_key(|(i, atom)| (shared(atom), std::cmp::Reverse(*i)))?;
        let lookups::Of::Fixed(e) = rule.atoms[at].of else { return None };
        rule.atoms[at].of = lookups::Of::Own(preds.len() + looked.passing.len());
        looked.passing.push(looked.others[e].clone());
    }
    Some(looked)
}

/// Rules of a component for [`crate::lookups`], if all of them have a form that this can evaluate.
fn converted<'r>(
    rules: &Rules,
    some: impl Iterator<Item = &'r Compiled>,
    preds: &[Symbol],
) -> Option<Looked> {
    let narrow = |p: &Symbol| (1..=lookups::COLUMNS).contains(&rules.arity.get(p).copied().unwrap_or(0));
    let mut others: Vec<Symbol> = Vec::new();
    let mut functions: Vec<Function> = Vec::new();
    let of = |(k, rule): (usize, &Compiled)| -> Option<lookups::Rule> {
        let atoms = rule.steps.iter().map(|step| {
            if step.aggregate.is_some() || !narrow(&step.pred) {
                return None;
            }
            let of = preds.iter().position(|p| *p == step.pred).map(lookups::Of::Own).unwrap_or_else(|| {
                let at = others.iter().position(|p| *p == step.pred).unwrap_or(others.len());
                if at == others.len() {
                    others.push(step.pred.clone());
                }
                lookups::Of::Fixed(at)
            });
            let variable = |column: usize| step.vars.iter().find(|(_, c)| *c == column).map(|(v, _)| *v);
            let args = step.pattern.iter().enumerate().map(|(j, (kind, value))| match *kind {
                CONST => Some(lookups::Arg::Is(*value)),
                SAME => variable(*value as usize).map(lookups::Arg::Var),
                _ => variable(1 + j).map(lookups::Arg::Var),
            });
            Some(lookups::Atom { of, args: args.collect::<Option<_>>()?, negated: step.negated })
        });
        let mut atoms = atoms.collect::<Option<Vec<_>>>()?;
        let slot = |slot: &HeadSlot| match slot {
            HeadSlot::Var(v) => lookups::Arg::Var(*v),
            HeadSlot::Code(code) => lookups::Arg::Is(*code),
        };
        for post in &rule.posts {
            let Post::Compute(c) = post else { continue };
            let mut args: Vec<lookups::Arg> = Vec::new();
            for operand in [&c.left, &c.right] {
                if let Operand::Var(v) = operand {
                    if !args.contains(&lookups::Arg::Var(*v)) {
                        args.push(lookups::Arg::Var(*v));
                    }
                }
            }
            args.push(slot(&c.out));
            functions.push(Function {
                op: c.op,
                operands: [c.left.clone(), c.right.clone()],
                at: (k, atoms.len()),
            });
            // Its relation gets its number when all the others have one.
            atoms.push(lookups::Atom { of: lookups::Of::Fixed(usize::MAX), args, negated: false });
        }
        let side = |operand: &Operand| match operand {
            Operand::Var(v) => lookups::Side::Var(*v),
            Operand::Code(code) => lookups::Side::Code(*code),
        };
        let tests = rule.posts.iter().filter_map(|post| match post {
            Post::Test(test) => {
                Some(lookups::Test { op: test.op, left: side(&test.left), right: side(&test.right) })
            }
            Post::Compute(_) => None,
        });
        Some(lookups::Rule {
            head: preds.iter().position(|p| *p == rule.head)?,
            slots: rule.slots.iter().map(slot).collect(),
            tests: tests.collect(),
            atoms,
        })
    };
    let mut rules: Vec<lookups::Rule> = some.enumerate().map(of).collect::<Option<_>>()?;
    for (k, Function { at: (rule, atom), .. }) in functions.iter().enumerate() {
        rules[*rule].atoms[*atom].of = lookups::Of::Fixed(others.len() + k);
    }
    let looked = Looked { rules, others, functions, passing: Vec::new() };
    (!looked.rules.is_empty() && preds.iter().all(narrow)).then_some(looked)
}

/// The component of these predicates between two rounds, with all rows and those of the last round, by indices ([`crate::lookups`]), on the host. Its rows, its rounds
/// and its inferences are those of the joins. `None` if it has too few constants for that, unless it is `forced`.
fn by_index<D: Device>(
    on: &Evaluator<'_, D>,
    preds: &[Symbol],
    looked: &Looked,
    known: &BTreeMap<Symbol, Table<D>>,
    (all, new): (&AllRows<D>, &BTreeMap<Symbol, Table<D>>),
    (forced, doubtful): (bool, bool),
    report: &mut Vec<RoundReport>,
) -> Res<Option<Evaluated<D>>> {
    let started = std::time::Instant::now();
    let read = |table: &Table<D>| Ok((columns(on.device, table)?, table.rows));
    let own = preds.iter().map(|p| read(&all[p].tables[0])).collect::<Res<Vec<_>>>()?;
    let last = preds.iter().map(|p| read(&new[p])).collect::<Res<Vec<_>>>()?;
    let others = looked
        .others
        .iter()
        .map(|p| read(known.get(p).ok_or(format!("`{p}` was read before it was computed"))?));
    let mut others = others.collect::<Res<Vec<_>>>()?;
    let Some(computed) = looked.computed(preds.len(), &others) else { return Ok(None) };
    others.extend(computed);
    let mut rules = looked.rules.clone();
    let args = |rule: &mut lookups::Rule, f: &mut dyn FnMut(&mut u32)| {
        let args = rule.atoms.iter_mut().flat_map(|atom| &mut atom.args).chain(&mut rule.slots);
        args.for_each(|arg| {
            if let lookups::Arg::Is(constant) = arg {
                f(constant)
            }
        });
    };
    let mut constants = Vec::new();
    rules.iter_mut().for_each(|rule| args(rule, &mut |constant| constants.push(*constant)));
    // Their columns, without the zeros before them.
    let values = own.iter().chain(&others).map(|(data, rows)| &data[*rows..]);
    let domain = Domain::of(values.chain([&constants[..]]));
    let n = domain.constants.len();
    if !forced && n < DENSE_LEAST {
        return Ok(None);
    }
    // What the device keeps for further joins is not needed while the host has the component.
    on.device.rest();
    rules.iter_mut().for_each(|rule| args(rule, &mut |constant| *constant = domain.place(*constant) as u32));
    let rows = |(data, count): (Vec<u32>, usize), columns: usize| {
        let mut rows = vec![0; columns * count];
        fill_parts_of(&mut rows, columns, |i, row| {
            row.iter_mut().enumerate().for_each(|(j, x)| *x = domain.place(data[(1 + j) * count + i]) as u32);
        });
        lookups::Rows { columns, data: rows }
    };
    let arity = |p: &Symbol| all.get(p).map_or_else(|| known[p].cols, |own| own.tables[0].cols) - 1;
    let of_own = |tables: Vec<(Vec<u32>, usize)>| -> Vec<lookups::Rows> {
        tables.into_iter().zip(preds).map(|(data, p)| rows(data, arity(p))).collect()
    };
    let (mut own, mut last) = (of_own(own), of_own(last));
    let widths = looked.others.iter().map(arity);
    let computed = looked.functions.iter().map(|f| looked.rules[f.at.0].atoms[f.at.1].args.len());
    let others: Vec<lookups::Rows> =
        others.into_iter().zip(widths.chain(computed)).map(|(data, columns)| rows(data, columns)).collect();
    // What takes the part of new rows is one of the others.
    for p in &looked.passing {
        let rows = &others[looked.others.iter().position(|e| e == p).expect("one of them")];
        own.push(lookups::Rows { data: Vec::new(), ..*rows });
        last.push(rows.clone());
    }
    let columns: Vec<usize> = own.iter().map(|rows| 1 + rows.columns).collect();
    let (constants, passing) = (domain.constants, looked.passing.len());
    let given = lookups::Given { constants, rules, fixed: others, all: own, new: last, passing, doubtful };
    let (mut started, mut inferences) = (started, on.inferences);
    let tables = lookups::evaluate(given, on.limit, &|| on.device.room(), &mut |round| {
        inferences += round.inferences;
        report.push(RoundReport {
            added: preds.iter().cloned().zip(round.added).collect(),
            inferences: round.inferences,
            time: std::mem::replace(&mut started, std::time::Instant::now()).elapsed(),
        });
    });
    let tables = tables.map_err(|most| format!("a table of more than {most} rows is {TOO_LARGE}"))?;
    let Some(tables) = tables else { return Ok(None) };
    let relations = tables.into_iter().zip(preds).zip(columns).map(|((data, p), cols)| {
        let rows = data.len() / cols;
        (p.clone(), Lies::Host(Coded { data: Arc::new(data), rows, cols }))
    });
    let relations = relations.collect();
    Ok(Some((relations, report.len(), inferences, std::mem::take(report), Some(Took::Index))))
}

/// Fills rows of so many columns, each by its number.
fn fill_parts_of(data: &mut [u32], columns: usize, f: impl Fn(usize, &mut [u32]) + Sync) {
    let size = (data.len() / columns).div_ceil(parts_for(data.len())).max(1);
    streamlog_core::threads::at_once(data.chunks_mut(size * columns).enumerate(), |(k, part)| {
        part.chunks_mut(columns).enumerate().for_each(|(i, row)| f(k * size + i, row));
    });
}

/// What came of a component that was evaluated row by row.
enum ByRows<D: Device> {
    Whole(Evaluated<D>),
    /// The only predicate between two rounds: its rows, and those that the last round added. The next rounds are for the matrices.
    Left {
        full: Vec<u32>,
        delta: Vec<u32>,
        inferences: u64,
    },
}

/// The recursive rules of a component of one binary predicate, as products.
struct Recursion {
    /// Those rules first whose head's constants are to differ.
    shapes: Vec<Shape>,
    /// How many these are: the diagonal of their products is left out.
    apart: usize,
    pairs: Vec<Pairs>,
}

impl Recursion {
    /// The argument of `p` that every recursive rule keeps, 0 or 1.
    fn keeps(&self) -> Option<usize> {
        if self.shapes.iter().all(|s| matches!(s, Shape::Right(_))) {
            return Some(0);
        }
        self.shapes.iter().all(|s| matches!(s, Shape::Left(_))).then_some(1)
    }
}

/// The product that a compiled rule of `p` that reads `p` adds, if the dense plan takes it: `p` with two
/// distinct variables, and either `p` once more or an atom of a relation of another component on one
/// side or on each, which may have constants, more columns and tests on its own variables. Each has one
/// variable in common with `p`, and the head's first and second come from the ends of the chain. And
/// whether the rule asks that these two differ.
fn shape(rule: &Compiled, p: &Symbol, rules: &Rules, pairs: &mut Vec<Pairs>) -> Option<(Shape, bool)> {
    let plain = |s: &Step| s.pattern == [(ANY, 0), (ANY, 0)] && s.vars.len() == 2;
    let ends = |s: &Step| (s.vars[0].0, s.vars[1].0);
    let (x, z) = match rule.slots.as_slice() {
        [HeadSlot::Var(x), HeadSlot::Var(z)] if x != z => (*x, *z),
        _ => return None,
    };
    if rule.steps.iter().any(|s| s.negated || s.aggregate.is_some()) {
        return None;
    }
    let (own, others): (Vec<&Step>, Vec<&Step>) = rule.steps.iter().partition(|s| s.pred == *p);
    if !own.iter().all(|s| plain(s)) {
        return None;
    }
    let differ = |post: &&Post| match post {
        Post::Test(Check { op: NE, left: Operand::Var(a), right: Operand::Var(b), .. }) => {
            (*a, *b) == (x, z) || (*a, *b) == (z, x)
        }
        _ => false,
    };
    let (ends_differ, posts): (Vec<&Post>, Vec<&Post>) = rule.posts.iter().partition(differ);
    let apart = !ends_differ.is_empty();
    if let ([l, r], []) = (own.as_slice(), others.as_slice()) {
        let chain = |l: &Step, r: &Step| ends(l).0 == x && ends(r).1 == z && ends(l).1 == ends(r).0;
        // `x` and `z` differ, so the variable between them is a third one.
        return (posts.is_empty() && (chain(l, r) || chain(r, l))).then_some((Shape::Square, apart));
    }
    let [own] = own.as_slice() else { return None };
    let (u, v) = ends(own);
    let has = |s: &Step, v: usize| s.vars.iter().any(|(w, _)| *w == v);
    // Each test goes with the atom that has all its variables.
    let mut tests: Vec<Vec<Post>> = others.iter().map(|_| Vec::new()).collect();
    for post in posts {
        let Post::Test(test) = post else { return None };
        let within = |s: &Step| {
            [&test.left, &test.right]
                .iter()
                .all(|o| matches!(o, Operand::Code(_)) || { matches!(o, Operand::Var(v) if has(s, *v)) })
        };
        let at = others.iter().position(|s| within(s))?;
        tests[at].push(Post::Test(Check { at: 0, ..test.clone() }));
    }
    let mut sides = others.iter().copied().zip(tests);
    let shape = match (u == x, v == z, sides.next(), sides.next(), sides.next()) {
        (true, false, Some((f, tests)), None, None) if !has(f, x) => {
            Some(Shape::Right(side(f, (v, z), tests, p, rules, pairs)?))
        }
        (false, true, Some((e, tests)), None, None) if !has(e, z) => {
            Some(Shape::Left(side(e, (x, u), tests, p, rules, pairs)?))
        }
        (false, false, Some(a), Some(b), None) => {
            let ((e, of_e), (f, of_f)) = if has(a.0, x) { (a, b) } else { (b, a) };
            // They have nothing in common, so neither has the other's end.
            if e.vars.iter().any(|(w, _)| has(f, *w)) {
                return None;
            }
            let e = side(e, (x, u), of_e, p, rules, pairs)?;
            Some(Shape::Both(e, side(f, (v, z), of_f, p, rules, pairs)?))
        }
        _ => None,
    };
    Some((shape?, apart))
}

/// The number of the pairs that an atom beside `p` gives for its variables `first` and `second`,
/// with the tests `posts`, in the list of what is multiplied, where it is entered if it is new. `None`
/// if it does not have both, or not of the kind of the columns of `p`.
fn side(
    atom: &Step,
    (first, second): (usize, usize),
    posts: Vec<Post>,
    p: &Symbol,
    rules: &Rules,
    pairs: &mut Vec<Pairs>,
) -> Option<usize> {
    // Column 0 is that of the zeros.
    let column = |v: usize| atom.vars.iter().find(|(w, _)| *w == v).map(|(_, c)| *c);
    let (i, j) = (column(first)?, column(second)?);
    let of = kinds(rules, &atom.pred);
    if kinds(rules, p) != [of[i - 1], of[j - 1]] {
        return None;
    }
    let new = if atom.pattern == [(ANY, 0), (ANY, 0)] && (i, j) == (1, 2) && posts.is_empty() {
        let known = pairs.iter().position(|q| matches!(q, Pairs::All(e) if *e == atom.pred));
        if known.is_some() {
            return known;
        }
        Pairs::All(atom.pred.clone())
    } else {
        Pairs::Of(Compiled {
            head: atom.pred.clone(),
            slots: vec![HeadSlot::Var(first), HeadSlot::Var(second)],
            steps: vec![atom.clone()],
            posts,
        })
    };
    pairs.push(new);
    Some(pairs.len() - 1)
}

/// The recursive rules of the component of `p` alone, if the dense plan takes them all.
fn recursion(rules: &Rules, own: &[&Compiled], p: &Symbol) -> Option<Recursion> {
    // Both columns of one kind: the rows and the columns of the matrices are one domain of
    // codes, ranks or numbers. Either kind's codes ascend in the canonical order (a number's
    // code is the number offset by 2³¹), so the bits of a row-major matrix, read in order,
    // are the pairs in that order.
    if rules.arity.get(p) != Some(&2) || kinds(rules, p).windows(2).any(|k| k[0] != k[1]) {
        return None;
    }
    let mut pairs = Vec::new();
    let recursive = own.iter().filter(|rule| rule.steps.iter().any(|s| &s.pred == p));
    let mut shapes: Vec<(Shape, bool)> =
        recursive.map(|rule| shape(rule, p, rules, &mut pairs)).collect::<Option<_>>()?;
    shapes.sort_by_key(|(_, apart)| !apart);
    let apart = shapes.iter().filter(|(_, apart)| *apart).count();
    let shapes: Vec<Shape> = shapes.into_iter().map(|(shape, _)| shape).collect();
    if shapes.is_empty() { None } else { Some(Recursion { shapes, apart, pairs }) }
}

/// A table of pairs from the device, its column of zeros first.
fn columns<D: Device>(device: &D, t: &Table<D>) -> Res<Vec<u32>> {
    device.download(&t.data, t.rows * t.cols)
}

/// The two columns of such a table.
fn both(table: &[u32]) -> (&[u32], &[u32]) {
    let rows = table.len() / 3;
    (&table[rows..2 * rows], &table[2 * rows..])
}

/// How many values an ascending column has, counted by leaps and no further than one more than `most`.
fn distinct(column: &[u32], most: usize) -> usize {
    let (mut rest, mut count) = (column, 0);
    while let Some(value) = rest.first().filter(|_| count <= most) {
        let mut leap = 1;
        while rest.get(leap).is_some_and(|next| next == value) {
            leap *= 2;
        }
        let end = rest.len().min(leap);
        rest = &rest[leap / 2 + rest[leap / 2..end].partition_point(|next| next == value)..];
        count += 1;
    }
    count
}

/// What the dense plan of a component starts with, as soon as its first round is done.
struct Ahead {
    /// The constants of the first rows and of the relations multiplied, in the order of their
    /// codes, which is the canonical order; a round adds none.
    domain: Domain,
    /// The rows of [`Recursion::pairs`], ascending, a pair as often as the joins meet it.
    others: Vec<Vec<u32>>,
}

impl Ahead {
    /// `rows` are those of the first round. `None` if the component has too few or too many constants
    /// for `plan`. Too many are mostly seen in the first columns, before all is read.
    fn of<D: Device>(
        on: &Evaluator<'_, D>,
        plan: Dense,
        form: &Recursion,
        known: &BTreeMap<Symbol, Table<D>>,
        rows: &Table<D>,
    ) -> Res<Option<Ahead>> {
        let constants = match plan {
            Dense::Always => 0..=DENSE_MAX,
            Dense::Auto if form.keeps().is_some() => DENSE_LEAST..=usize::MAX,
            Dense::Auto | Dense::Joined => DENSE_LEAST..=DENSE_MOST,
            Dense::Apart if form.keeps().is_some() => 0..=usize::MAX,
            Dense::Never | Dense::Apart | Dense::Chains | Dense::Lookups => return Ok(None),
        };
        let few = |table: &[u32]| {
            let most = *constants.end();
            most == usize::MAX || distinct(both(table).0, most) <= most
        };
        let rows = columns(on.device, rows)?;
        if !few(&rows) {
            return Ok(None);
        }
        let mut others = Vec::with_capacity(form.pairs.len());
        for pairs in &form.pairs {
            let Some(table) = pairs.read(on, known)? else { return Ok(None) };
            if !few(&table) {
                return Ok(None);
            }
            others.push(table);
        }
        let domain = {
            let tables = std::iter::once(&rows).chain(&others).map(|t| both(t));
            Domain::of(tables.flat_map(|(first, second)| [first, second]))
        };
        Ok(constants.contains(&domain.constants.len()).then_some(Ahead { domain, others }))
    }

    /// The words of a matrix of its constants.
    fn elements(&self) -> usize {
        let n = self.domain.constants.len();
        n * n.div_ceil(32)
    }

    /// Whether the matrices take less than half of the memory left.
    fn fits(&self, shapes: &[Shape]) -> bool {
        // Three matrices for the pairs and one of a relation; for two products in a row what lies between them.
        let two = shapes.iter().any(|s| matches!(s, Shape::Both(..)));
        let bytes = if two { 8 } else { 4 } * size_of::<u32>() * self.elements();
        streamlog_memory::room().is_none_or(|room| bytes < room / 2)
    }

    /// Whether the next rounds are to be products. `first` are the rows of the first round, `held`
    /// all rows of `p`, and `added` those of the last round.
    fn pays(&self, plan: Dense, shapes: &[Shape], first: usize, held: usize, added: usize) -> bool {
        let (n, elements) = (self.domain.constants.len(), self.elements());
        let rows = |e: &usize| self.others[*e].len() / 3;
        match plan {
            Dense::Always => true,
            Dense::Never | Dense::Apart | Dense::Chains | Dense::Lookups => false,
            Dense::Auto | Dense::Joined => {
                let multiplied = shapes.iter().map(|s| match s {
                    Shape::Right(e) | Shape::Left(e) => rows(e),
                    Shape::Both(e, f) => rows(e) + rows(f),
                    Shape::Square => first,
                });
                // What the joins of the next round derive, if the rows are spread evenly.
                let derived = shapes.iter().map(|s| match s {
                    Shape::Right(e) | Shape::Left(e) => added as f64 * rows(e) as f64,
                    Shape::Both(e, f) => added as f64 * rows(e) as f64 * rows(f) as f64 / n.max(1) as f64,
                    Shape::Square => 2.0 * added as f64 * held as f64,
                });
                let round = HELD * held as f64 + DERIVED * derived.sum::<f64>() / n.max(1) as f64;
                (round >= elements as f64 || multiplied.sum::<usize>() >= elements) && self.fits(shapes)
            }
        }
    }
}

/// A relation that the dense plan multiplies.
struct Factor {
    /// How many pairs it has.
    ones: usize,
    /// How often the joins meet a pair of each row and of each column.
    rows: Vec<u64>,
    columns: Vec<u64>,
    /// Its bits, if they are fewer than the elements of its matrix.
    list: Option<List>,
    /// The list with rows and columns exchanged, if it stands behind `p` in a rule with a relation on
    /// either side.
    turned: Option<List>,
    /// Its matrix, if it has no list or stands second in a product.
    matrix: Option<Sum>,
}

/// The pairs of two columns, ascending, each once.
fn once<'t>((first, second): (&'t [u32], &'t [u32])) -> (Cow<'t, [u32]>, Cow<'t, [u32]>) {
    let again = |i: usize| first[i] == first[i - 1] && second[i] == second[i - 1];
    if !(1..first.len()).any(again) {
        return (first.into(), second.into());
    }
    let kept = || (0..first.len()).filter(|i| *i == 0 || !again(*i));
    (kept().map(|i| first[i]).collect(), kept().map(|i| second[i]).collect())
}

/// The inferences of the join that the product `a · b` replaces: the pairs `(i, k)` of `a`
/// times the pairs `(k, j)` of `b`, summed over `k`; from the columns of `a` and the rows of `b`.
fn joined_rows(columns: &[u64], rows: &[u64]) -> u64 {
    columns.iter().zip(rows).map(|(c, r)| c * r).sum()
}

/// A component of one binary relation between two rounds of joins.
struct Joined<D: Device> {
    full: Table<D>,
    delta: Table<D>,
    rounds: usize,
    inferences: u64,
    report: Vec<RoundReport>,
}

/// The dense plan of the component of `p` (A8), from where the joins have left it: each round the
/// products of the recursive rules, the new pairs those not known (on the host), until a round
/// adds none. It is the semi-naive iteration of `component`, with its rounds and its inferences.
///
/// A product goes to the devices ([`Multipliers`]) or is computed here: where the first matrix has
/// fewer bits than elements, and where it is small. (`Dense::Always` is for tests of the devices,
/// which get every product then.)
///
/// If `p` stands first in every recursive rule, `P · E`, all matrices are kept with rows and
/// columns exchanged: `Eᵀ · Pᵀ` has the relation first that stays the same and that often has
/// few bits.
fn dense<D: Device>(
    on: &Evaluator<'_, D>,
    p: &Symbol,
    Recursion { shapes, apart, .. }: &Recursion,
    Ahead { domain, others }: Ahead,
    from: Joined<D>,
    forced: bool,
    placed: Multipliers<'_>,
) -> Res<Evaluated<D>> {
    /// So many elements are gone through sooner than a device is asked.
    const SMALL: usize = 1 << 20;
    /// To set a bit of a row takes as long as so many elements.
    const BIT: usize = 2;
    /// A round with the matrices exchanged and exchanged back goes through them so many times.
    const PASSES: usize = 8;
    let mut started = std::time::Instant::now();
    let Evaluator { device, limit, .. } = *on;
    let Joined { full, delta, mut rounds, mut inferences, mut report } = from;
    let n = domain.constants.len();
    let exchanged = shapes.iter().all(|s| matches!(s, Shape::Right(_)));
    // The matrix of pairs that ascend.
    let matrix = |pairs: (&[u32], &[u32])| {
        let m = Bits::of_relation(&domain, pairs);
        if exchanged { m.transposed() } else { m }
    };

    let (mut held, mut added) = (full.rows, delta.rows);
    let mut known = Sum::of(matrix(both(&columns(device, &full)?)));
    let mut new = if added == held {
        Sum { bits: Bits { data: known.bits.data.clone(), ..known.bits }, counts: known.counts.clone() }
    } else {
        Sum::of(matrix(both(&columns(device, &delta)?)))
    };
    drop((full, delta));
    let elements = known.bits.data.len();
    // The matrix that the next round is written to.
    let mut next = Sum::empty(n);
    let loops: Vec<Loops> = shapes[..*apart]
        .iter()
        .map(|s| {
            let pairs = |e: &usize| domain.pairs(both(&others[*e]));
            let turned = |e: &usize| pairs(e).map(|(i, j)| (j, i));
            match s {
                // The pair of `p` that comes back to where that of the relation begins.
                Shape::Right(e) if exchanged => Loops::Closed(pairs(e).collect()),
                Shape::Right(e) | Shape::Left(e) => Loops::Closed(turned(e).collect()),
                Shape::Both(e, f) => Loops::Between(List::of(n, pairs(e)), List::of(n, turned(f))),
                Shape::Square => Loops::Reversed,
            }
        })
        .collect();
    let mut factors = Vec::with_capacity(others.len());
    for (e, table) in others.into_iter().enumerate() {
        let places =
            |(first, second)| domain.pairs(if exchanged { (second, first) } else { (first, second) });
        let (mut rows, mut columns) = (vec![0; n], vec![0; n]);
        places(both(&table)).for_each(|(i, j)| (rows[i], columns[j]) = (rows[i] + 1, columns[j] + 1));
        let (first, second) = once(both(&table));
        let ones = first.len();
        let list = (!forced && ones < elements).then(|| List::of(n, places((&first, &second))));
        let behind = |s: &Shape| matches!(s, Shape::Right(f) | Shape::Both(_, f) if *f == e);
        let stands_second = !exchanged && shapes.iter().any(behind);
        let last = shapes.iter().any(|s| matches!(s, Shape::Both(_, f) if *f == e));
        let turned =
            (last && list.is_some()).then(|| List::of(n, places((&first, &second)).map(|(i, j)| (j, i))));
        let matrix = (stands_second || list.is_none()).then(|| Sum::of(matrix((&first, &second))));
        factors.push(Factor { ones, rows, columns, list, turned, matrix });
    }
    // The rules for a round row by row, if every relation has few pairs.
    let list = |e: &usize| factors[*e].list.as_ref();
    let rules: Vec<Adding<'_>> = shapes
        .iter()
        .map(|s| {
            Some(match s {
                Shape::Right(e) if !exchanged => {
                    Adding { adds: Adds::Through(list(e)?), left: None, right: Some(&factors[*e].rows) }
                }
                Shape::Right(e) | Shape::Left(e) => {
                    Adding { adds: Adds::Rows(list(e)?), left: Some(&factors[*e].columns), right: None }
                }
                Shape::Both(e, f) => Adding {
                    adds: Adds::RowsThrough(list(e)?, list(f)?),
                    left: Some(&factors[*e].columns),
                    right: Some(&factors[*f].rows),
                },
                Shape::Square => return None,
            })
        })
        .collect::<Option<_>>()
        .unwrap_or_default();

    // The bits of the columns, where a rule asks for them.
    let by_columns = shapes.iter().any(|s| match s {
        Shape::Square => true,
        Shape::Right(_) => !exchanged,
        Shape::Left(_) | Shape::Both(..) => false,
    });
    let columns_of = |m: &Sum, ones| if by_columns { m.columns(ones) } else { Vec::new() };
    let mut known_columns = columns_of(&known, held);
    let mut new_columns = if added == held { known_columns.clone() } else { columns_of(&new, added) };

    // The first of two products in a row.
    let mut middle = Sum::empty(if shapes.iter().any(|s| matches!(s, Shape::Both(..))) { n } else { 0 });

    // The rows that the joins of the next round find, if the last round has counted them.
    let mut expected: Option<u64> = None;
    let loops_end = loops.len();
    let before = rounds;
    let own = Products(device);
    // Which devices computed products.
    let mut used: BTreeSet<Option<usize>> = BTreeSet::new();
    while added > 0 {
        // The elements that a round row by row goes through, unless it has a first product with about as
        // many bits as elements: these are more than the rows of the exchanged matrix.
        let row_by_row = rules.iter().try_fold(0usize, |sum, rule| {
            let met = |left: &[u64]| -> usize {
                left.iter().zip(&new.counts).map(|(l, c)| *l as usize * *c as usize).sum()
            };
            let rows = |left: &[u64]| -> usize {
                let joined = left.iter().zip(&new.counts).filter(|(_, c)| **c > 0);
                joined.map(|(l, _)| *l as usize).sum::<usize>() * known.bits.w
            };
            let bits = |list: &List| list.len().div_ceil(n.max(1)) * BIT;
            Some(match (rule.adds, rule.left) {
                (Adds::Through(f), _) => sum + added * bits(f),
                (Adds::RowsThrough(_, f), Some(left)) => {
                    let first = met(left).min(n * n) * bits(f);
                    if first > PASSES * elements {
                        return None;
                    }
                    sum + rows(left) + first
                }
                (_, left) => sum + rows(left.unwrap_or_default()),
            })
        });
        if let (Some(work), false) = (row_by_row, rules.is_empty()) {
            let met = |rule: &Adding<'_>| {
                let ones = vec![1; n];
                new.joined(rule.left.unwrap_or(&ones), rule.right.unwrap_or(&ones))
            };
            let mut joined = expected.take().unwrap_or_else(|| rules.iter().map(met).sum());
            joined -= loops.iter().map(|loops| loops.count(&new, &known)).sum::<u64>();
            expected = Some(next.round(&mut known, &new, &rules, loops_end, work));
            std::mem::swap(&mut new, &mut next);
            added = new.counts.iter().sum::<u64>() as usize;
            held += added;
            known.counts.iter_mut().zip(&new.counts).for_each(|(x, y)| *x += y);
            inferences += joined;
            rounds += 1;
            report.push(RoundReport {
                added: vec![(p.clone(), added)],
                inferences: joined,
                time: started.elapsed(),
            });
            started = std::time::Instant::now();
            fits(held, 3, limit)?;
            affordable(device, held, 3, 2 * 3)?;
            continue;
        }
        expected = None;
        if by_columns && !rules.is_empty() {
            new_columns = columns_of(&new, added);
        }
        next.clear();
        let mut joined = 0;
        // Adds the product of a matrix of this round, of `ones` bits, and another. `work`: how many
        // rows of the second one it joins.
        let mut multiply = |next: &mut Sum, a: &Sum, ones: usize, work: usize, b: &Sum| -> Res<()> {
            if !forced && (ones < elements || work * a.bits.w <= SMALL) {
                next.add_product(|i| a.places(i), work, b);
                return Ok(());
            }
            let (c, on) = placed.product(&a.bits, ones, &b.bits, &own)?;
            used.insert(on);
            next.add(&c);
            Ok(())
        };
        // The bits of the first matrix that have a row of the second to join.
        let joining = |columns: &[u64], b: &Sum| -> usize {
            columns.iter().zip(&b.counts).filter(|(_, r)| **r > 0).map(|(c, _)| *c as usize).sum()
        };
        for (k, s) in shapes.iter().enumerate() {
            match s {
                Shape::Right(e) if !exchanged => {
                    joined += joined_rows(&new_columns, &factors[*e].rows);
                    let e = factors[*e].matrix.as_ref().expect("it stands second");
                    multiply(&mut next, &new, added, joining(&new_columns, e), e)?;
                }
                Shape::Right(e) | Shape::Left(e) => {
                    let Factor { ones, columns, list, matrix, .. } = &factors[*e];
                    joined += joined_rows(columns, &new.counts);
                    let work = joining(columns, &new);
                    match (list, matrix) {
                        (Some(list), _) => next.add_product(|i| list.row(i), work, &new),
                        (None, Some(e)) => multiply(&mut next, e, *ones, work, &new)?,
                        (None, None) => unreachable!("a relation has a list or a matrix"),
                    }
                }
                Shape::Both(e, f) => {
                    let (e, f) = (&factors[*e], &factors[*f]);
                    joined += new.joined(&e.columns, &f.rows);
                    middle.clear();
                    let work = joining(&e.columns, &new);
                    match (&e.list, &e.matrix) {
                        (Some(list), _) => middle.add_product(|i| list.row(i), work, &new),
                        (None, Some(m)) => multiply(&mut middle, m, e.ones, work, &new)?,
                        (None, None) => unreachable!("a relation has a list or a matrix"),
                    }
                    let ones = middle.count();
                    match (&f.list, &f.turned) {
                        (Some(list), _) if ones < elements => next.add_listed(&middle, ones, list),
                        // Then it is less to add up whole rows of the exchanged matrices.
                        (_, Some(turned)) => {
                            let across = middle.bits.transposed();
                            let across = Sum { counts: vec![1; n], bits: across };
                            let mut sum = Sum::empty(n);
                            sum.add_product(|j| turned.row(j), f.ones, &across);
                            next.add_transposed(&sum.bits);
                        }
                        _ => {
                            let f = f.matrix.as_ref().expect("it stands second");
                            multiply(&mut next, &middle, ones, ones, f)?;
                        }
                    }
                }
                Shape::Square => {
                    joined += joined_rows(&new_columns, &known.counts);
                    joined += joined_rows(&known_columns, &new.counts);
                    multiply(&mut next, &new, added, joining(&new_columns, &known), &known)?;
                    multiply(&mut next, &known, held, joining(&known_columns, &new), &new)?;
                }
            }
            if let Some(loops) = loops.get(k) {
                joined -= loops.count(&new, &known);
                if k + 1 == loops_end {
                    next.clear_diagonal();
                }
            }
        }
        std::mem::swap(&mut new, &mut next);
        new.settle(&mut known.bits);
        added = new.counts.iter().sum::<u64>() as usize;
        held += added;
        if rules.is_empty() {
            new_columns = columns_of(&new, added);
        }
        known.counts.iter_mut().zip(&new.counts).for_each(|(x, y)| *x += y);
        known_columns.iter_mut().zip(&new_columns).for_each(|(x, y)| *x += y);
        inferences += joined;
        rounds += 1;
        report.push(RoundReport {
            added: vec![(p.clone(), added)],
            inferences: joined,
            time: started.elapsed(),
        });
        started = std::time::Instant::now();
        fits(held, 3, limit)?;
        affordable(device, held, 3, 2 * 3)?;
    }

    // The rows, ascending: codes in the order of the bits. They are written where they stay:
    // a list of the pairs would be larger than the table.
    drop(rules);
    drop((new, next, middle, factors));
    if exchanged {
        known = Sum::of(known.bits.transposed());
    }
    let mut data = vec![0u32; 3 * held];
    let (first, second) = data[held..].split_at_mut(held);
    known.bits.pairs(&domain.constants, &known.counts, first, second);
    drop(known);
    let table = Lies::Host(Coded { data: Arc::new(data), rows: held, cols: 3 });
    let name = |on: &Option<usize>| on.map_or(own.name(), |i| placed.list[i].name());
    let products = used.iter().map(name).collect::<Vec<_>>().join(", ");
    Ok((
        vec![(p.clone(), table)],
        rounds,
        inferences,
        report,
        Some(Took::Dense(DenseReport { n, from: before, products })),
    ))
}

/// A component whose recursive rules all keep an argument, after its first round, by the values of this
/// argument.
struct Values {
    /// 0 or 1.
    argument: usize,
    /// The rows of the first round.
    first: List,
    steps: Steps,
}

impl Values {
    fn of(form: &Recursion, argument: usize, Ahead { domain, others }: &Ahead, first: &[u32]) -> Values {
        let n = domain.constants.len();
        let turned = |(x, z): (usize, usize)| if argument == 0 { (x, z) } else { (z, x) };
        // Those first whose head's constants are to differ. A relation may stand in several rules.
        let steps = |shapes: &[Shape]| {
            let of = |s: &Shape| match s {
                Shape::Right(e) | Shape::Left(e) => domain.pairs(both(&others[*e])).map(turned),
                Shape::Both(..) | Shape::Square => unreachable!("it keeps no argument"),
            };
            List::of(n, shapes.iter().flat_map(of))
        };
        let (differing, all) = form.shapes.split_at(form.apart);
        let steps = Steps { all: steps(all), differing: steps(differing) };
        Values { argument, first: List::of(n, domain.pairs(both(first)).map(turned)), steps }
    }

    /// Whether they are gone through one after the other rather than all at once by joins, and later by
    /// products of matrices. The joins sort what they derive, which always takes longer. A matrix goes
    /// from word to word, whatever is in it: that takes less time if the relation ends up with many of all
    /// pairs, and the sooner the fewer threads there are, since the matrices wait for the memory, and the
    /// values for the threads; and more time, the more rounds there are. A sample of the values tells how many
    /// rows, inferences and rounds there will be, unless there are so few values that the most they can take
    /// is less than the matrices do.
    fn pay(&self) -> bool {
        let of = self.choice(&self.first);
        let n = of.n;
        // Four matrices, as in `Ahead::pays`: without memory for them the joins would go on.
        let bytes = 4 * size_of::<u32>() * n * n.div_ceil(32);
        if n > DENSE_MOST || streamlog_memory::room().is_some_and(|room| bytes >= room / 2) {
            return true;
        }
        // A value has a row with each constant at most, and goes on from each once.
        let most = Takes { rows: n as f64, derived: of.pairs as f64, ..Takes::default() };
        of.value_by_value(most) || of.value_by_value(sampled(n, &self.first, &self.steps, SAMPLE))
    }

    /// What the choice looks at, for a recursion that begins with the rows of `first`.
    fn choice(&self, first: &List) -> Choice {
        Choice {
            n: first.rows(),
            argument: self.argument,
            pairs: self.steps.all.len() + self.steps.differing.len(),
            values: values_with_rows(first),
            threads: streamlog_memory::processors(),
        }
    }

    /// About how long the recursion takes that begins with every step, in nanoseconds: the whole one, of which this
    /// may have some values only. `u64::MAX` if it has more than `most` rows.
    fn whole(&self, most: usize) -> u64 {
        let Steps { all, differing } = &self.steps;
        let first = if all.len() > 0 { all } else { differing };
        let of = self.choice(first);
        let takes = sampled(of.n, first, &self.steps, SAMPLE);
        if of.values as f64 * takes.rows > most as f64 {
            return u64::MAX;
        }
        let matrices = if of.n > DENSE_MOST { f64::INFINITY } else { of.by_matrices(takes) };
        of.by_values(takes).min(matrices) as u64
    }
}

/// So many values are looked at to tell what all of them take.
const SAMPLE: usize = 64;

/// What the choice between the values of an argument and matrices looks at, besides what a value takes.
struct Choice {
    /// The constants.
    n: usize,
    /// The argument that is kept, 0 or 1.
    argument: usize,
    /// The pairs of the relations that are multiplied.
    pairs: usize,
    /// The values that have rows.
    values: usize,
    threads: usize,
}

impl Choice {
    /// Whether the threads go through the values sooner than through the matrices, if a value takes so much. In
    /// nanoseconds, from runs on an M4 Max with 16 threads and a Threadripper with 128 (2026-12-25), and of chains,
    /// grids and random graphs on the M4 Max (2026-12-27).
    fn value_by_value(&self, takes: Takes) -> bool {
        self.by_values(takes) <= self.by_matrices(takes)
    }

    /// What a thread takes for a row, and for a head row derived; what a row takes to be put where it stays, for all
    /// threads together, by the argument that is kept; and what it takes to set a thread to work.
    fn by_values(&self, takes: Takes) -> f64 {
        const ROW: f64 = 9.0;
        const DERIVED: f64 = 2.5;
        const PLACED: [f64; 2] = [0.15, 0.4];
        const START: f64 = 1e4;
        let at_work = self.threads.min(self.values).max(1) as f64;
        let found = (ROW * takes.rows + DERIVED * takes.derived) / at_work;
        self.values as f64 * (found + PLACED[self.argument] * takes.rows) + START * at_work
    }

    /// What the matrices take for a pair of constants, whatever is in them; what a round takes for a constant; and for
    /// a word that it adds up: a row of them for each pair of the relations that meets a row with something new. As
    /// many threads share a round as `matrix` gives it.
    fn by_matrices(&self, takes: Takes) -> f64 {
        const PAIR: f64 = 0.13;
        const ROUND: f64 = 10.0;
        const WORD: f64 = 0.15;
        let n = self.n as f64;
        let words = (self.pairs * self.n.div_ceil(32)) as f64 * takes.rounds;
        let in_a_round = words / takes.deepest.max(1.0);
        let threads = parts_for(in_a_round as usize / ELEMENTS).min(self.threads) as f64;
        PAIR * n * n + ROUND * n * takes.deepest + WORD * words / threads
    }
}

/// The component of `p` after its first round, for each value of the argument that its recursive rules
/// keep ([`crate::apart`]), on the host. Its rows, its rounds and its inferences are those of the joins.
fn value_by_value<D: Device>(
    on: &Evaluator<'_, D>,
    p: &Symbol,
    values: &Values,
    weigh: bool,
    constants: &[u32],
    mut report: Vec<RoundReport>,
    started: std::time::Instant,
) -> Res<Evaluated<D>> {
    let Values { argument, first, steps } = values;
    let (n, argument, of) = (constants.len(), *argument, values.choice(first));

    // The table of the rows, and what the threads have found of it.
    let room = on.device.room().map_or(usize::MAX, |bytes| bytes / (5 * size_of::<u32>()));
    let most = on.limit.min(NONE as usize / 3).min(room);
    let found = for_each_value(n, first, steps, most)
        .map_err(|()| format!("a table of more than {most} rows and 3 columns is {TOO_LARGE}"))?;
    let rows = found.rows();
    let mean = |sum: f64| sum / of.values.max(1) as f64;
    let derived = found.derived.iter().sum::<u64>() as f64;
    let took = of.by_values(Takes { rows: mean(rows as f64), derived: mean(derived), ..Takes::default() });
    let took = ApartReport {
        argument,
        values: found.values(),
        took: took as u64,
        whole: weigh.then(|| values.whole(most)),
    };
    let mut inferences = on.inferences;
    // A round derives from what the one before added; the last one adds nothing.
    for (round, derived) in found.derived.iter().enumerate() {
        inferences += derived;
        report.push(RoundReport {
            added: vec![(p.clone(), found.added.get(round + 1).copied().unwrap_or(0))],
            inferences: *derived,
            time: std::time::Duration::ZERO,
        });
    }
    let mut data = vec![0u32; 3 * rows];
    let (left, right) = data[rows..].split_at_mut(rows);
    if argument == 0 {
        found.write(constants, left, right);
    } else {
        found.write_exchanged(constants, left, right);
    }
    // The first round has its own time.
    let own = report[0].time;
    if let Some(second) = report.get_mut(1) {
        second.time = started.elapsed().saturating_sub(own);
    }
    let table = Lies::Host(Coded { data: Arc::new(data), rows, cols: 3 });
    let rounds = report.len();
    Ok((vec![(p.clone(), table)], rounds, inferences, report, Some(Took::Apart(took))))
}

/// `f(0)`, …, `f(n - 1)` in this order, computed at the same time on up to as many threads
/// as the machine has; one of them is the calling thread. A panic is passed on.
fn concurrently<R: Send>(n: usize, f: impl Fn(usize) -> R + Sync) -> Vec<R> {
    if n <= 1 {
        return (0..n).map(f).collect();
    }
    let threads = streamlog_memory::processors().min(n);
    let taken = AtomicUsize::new(0);
    let work = || {
        let mut mine = Vec::new();
        loop {
            let k = taken.fetch_add(1, Ordering::Relaxed);
            if k >= n {
                return mine;
            }
            mine.push((k, f(k)));
        }
    };
    let mut all: Vec<(usize, R)> = std::thread::scope(|s| {
        let helpers: Vec<_> = (1..threads).map(|_| s.spawn(work)).collect();
        let mut all = work();
        for helper in helpers {
            all.extend(helper.join().unwrap_or_else(|panic| std::panic::resume_unwind(panic)));
        }
        all
    });
    all.sort_unstable_by_key(|(k, _)| *k);
    all.into_iter().map(|(_, r)| r).collect()
}

#[cfg(test)]
mod tests {
    use super::*;
    use streamlog_core::Number;

    #[test]
    fn the_joins_are_left_when_they_have_lost_a_good_part_of_what_the_lists_cost() {
        let mut lost = Lost::against(1000);
        let nanoseconds = std::time::Duration::from_nanos;
        let of = |lost: &Lost| (lost.all, lost.last);
        // Rows that come once cost no more by joins: nothing is lost, and nothing is won for later.
        lost.round(nanoseconds(5_000), 200);
        assert_eq!((of(&lost), lost.enough(0)), ((0.0, -5_000.0), false));
        // An eighth of the price in one round.
        lost.round(nanoseconds(15_000), 100);
        assert_eq!((of(&lost), lost.enough(600), lost.enough(601)), ((10_000.0, 10_000.0), true, false));
        // Half of it in all.
        (0..6).for_each(|_| lost.round(nanoseconds(5_000), 0));
        assert_eq!((of(&lost), lost.enough(600), lost.enough(601)), ((40_000.0, 5_000.0), true, false));
        lost.round(nanoseconds(5_000), 200);
        assert_eq!((of(&lost), lost.enough(400), lost.enough(401)), ((35_000.0, -5_000.0), true, false));
        assert_eq!((lost.most(0), lost.most(9_000)), (1 << 16, 80_000));
    }

    #[test]
    fn a_pair_that_comes_several_times_is_kept_once() {
        let (first, second) = ([1, 1, 1, 1, 2, 2, 3], [4, 5, 5, 5, 5, 5, 5]);
        let (a, b) = once((&first, &second));
        assert_eq!((&*a, &*b), (&[1, 1, 2, 3][..], &[4, 5, 5, 5][..]));
        // Nothing is copied if each comes once.
        let (a, b) = once((&first[3..5], &second[3..5]));
        assert!(matches!((&a, &b), (Cow::Borrowed(_), Cow::Borrowed(_))));
        assert_eq!(once((&[], &[])).0.len(), 0);
    }

    /// What was the faster way for closures of public graphs and of others, on two machines with 16 and with 128 threads
    /// (2026-12-25), and on the first of them (2026-12-27): constants, arcs, values with rows, and what one of
    /// these takes on average: rows, head rows, rounds, and the most rounds.
    #[test]
    fn the_faster_plan_is_chosen_as_measured() {
        let faster = |[n, pairs, values]: [usize; 3], argument, takes: [f64; 4], threads| {
            let [rows, derived, rounds, deepest] = takes;
            let of = Choice { n, argument, pairs, values, threads };
            of.value_by_value(Takes { rows, derived, rounds, deepest })
        };
        let gnutella =
            |threads| faster([62_586, 147_892, 62_586], 0, [14_127.0, 33_393.0, 12.0, 31.0], threads);
        assert_eq!((gnutella(16), gnutella(128)), (false, true));
        let fe_body = |argument, threads| {
            faster([44_775, 163_734, 44_714], argument, [3_428.0, 12_065.0, 67.0, 189.0], threads)
        };
        assert_eq!((fe_body(0, 16), fe_body(0, 128)), (true, true));
        assert!(fe_body(1, 16) && fe_body(1, 128));
        // With 16 threads they are about equal.
        assert!(faster([16_386, 49_152, 16_385], 0, [4_719.0, 13_992.0, 92.8, 189.0], 128), "fe_sphere");
        let ca_hepth = |threads| faster([9_877, 51_971, 9_877], 0, [7_424.0, 42_655.0, 11.2, 19.0], threads);
        assert_eq!((ca_hepth(16), ca_hepth(128)), (false, false));
        for threads in [16, 128] {
            for argument in [0, 1] {
                let faster = |sizes, takes| faster(sizes, argument, takes, threads);
                assert!(faster([5_000, 5_000, 3_168], [25.3, 23.9, 6.6, 39.0]), "an arc for each");
                assert!(faster([20_000, 20_000, 12_654], [102.1, 102.8, 11.4, 101.0]), "an arc for each");
                assert!(!faster([35_000, 700_000, 35_000], [35_000.0, 700_000.0, 4.0, 5.0]), "all pairs");
                // Many rounds, each with little.
                assert!(faster([5_000, 4_999, 4_999], [2_510.5, 2_509.5, 2_510.5, 4_999.0]), "a chain");
                assert!(faster([5_000, 5_000, 5_000], [5_000.0, 5_000.0, 5_000.0, 5_000.0]), "a ring");
                assert!(faster([5_041, 9_940, 5_040], [1_403.1, 2_733.3, 70.9, 141.0]), "a grid");
                // One value, or a few, that most of the others are reached from.
                assert!(faster([5_000, 9_999, 1], [3_745.6, 7_506.9, 18.7, 29.0]), "one value");
                assert!(faster([5_000, 9_999, 10], [3_745.6, 7_506.9, 18.7, 29.0]), "ten values");
            }
        }
        // Two arcs for each: a value has most of the others.
        assert!(!faster([5_000, 9_999, 4_325], 0, [3_745.6, 7_506.9, 18.7, 29.0], 16));
        // Too little for so many threads.
        let small = |threads| faster([1_000, 1_000, 634], 0, [15.8, 14.9, 6.7, 23.0], threads);
        assert_eq!((small(16), small(128)), (true, false));
    }

    #[test]
    fn values_are_counted_by_leaps() {
        let rng = &mut crate::conformance::Rng::new(11);
        for case in 0..2000 {
            let mut column: Vec<u32> = Vec::new();
            for value in 0..rng.below(12) as u32 {
                column.extend(std::iter::repeat_n(3 * value, rng.below(1 << (case % 8))));
            }
            let mut values = column.clone();
            values.dedup();
            for most in [0, 1, 5, 11, 100] {
                assert_eq!(distinct(&column, most), values.len().min(most + 1), "{column:?}, {most}");
            }
        }
    }

    /// The tables as they were coded before: a search for each cell, and a set of the rows.
    fn plainly(rules: &Rules, coding: &Coding, limit: usize) -> Res<BTreeMap<Symbol, (Vec<u32>, usize)>> {
        let mut host = BTreeMap::new();
        for (p, rows) in &rules.tables {
            let kinds = kinds(rules, p);
            let mut coded: BTreeSet<Vec<u32>> = BTreeSet::new();
            for row in rows.iter() {
                let mut codes = Vec::new();
                for (c, kind) in row.iter().zip(&kinds) {
                    codes.push(coding.code(*kind, c)?.ok_or_else(|| match kind {
                        Kind::Int => format!("`{p}` has the number {c}, outside the 32 bits of a column of type `int` on the device"),
                        Kind::Rank => "a constant without a code".to_string(),
                    })?);
                }
                coded.insert(codes);
            }
            fits(coded.len(), 1 + kinds.len(), limit)?;
            let mut data = vec![0; coded.len()];
            (0..kinds.len()).for_each(|j| data.extend(coded.iter().map(|row| row[j])));
            host.insert(p.clone(), (data, coded.len()));
        }
        Ok(host)
    }

    /// The only number without a code is told, also if it stands where a later thread begins or ends.
    #[test]
    fn a_number_without_a_code_is_told_wherever_it_stands() {
        let (n, t) = (100_000, Symbol::new("t"));
        let size = n / parts_for(n);
        for at in [0, size - 1, size, size + 1, n / 2, n - 1] {
            let mut numbers: Vec<i64> = (0..n as i64).collect();
            numbers[at] = 5_000_000_000;
            let rows: Vec<Vec<Term>> = numbers.iter().map(|i| vec![Term::int(*i)]).collect();
            let columns = streamlog_core::Table::of_pieces(vec![vec![Column::Ints(numbers)]]);
            for table in [rows.into(), columns] {
                let mut rules = Rules::default();
                rules.arity.insert(t.clone(), 1);
                rules.types.insert(t.clone(), vec![Ty::Int]);
                rules.tables.insert(t.clone(), table.into());
                let why =
                    code_tables(&rules, Vec::new(), MAX_ROWS).map(drop).expect_err("a number without a code");
                assert!(why.starts_with("`t` has the number 5000000000, outside"), "row {at}: {why}");
            }
        }
    }

    /// Tables of numbers, strings and rationals, in any order, with rows that come twice and
    /// numbers that have no code: the dictionary holds what it must, and the codes, or the first
    /// thing wrong, are those of a search for each cell.
    #[test]
    fn tables_are_coded_as_by_a_search_for_each_cell() {
        let mut state = 7u64;
        let mut below = |n: u64| {
            state = state.wrapping_mul(0x5851_F42D_4C95_7F2D).wrapping_add(0x1405_7B7E_F767_814F);
            (state >> 33) % n
        };
        let (mut taken, mut refused) = (0, 0);
        for round in 0..400 {
            let mut rules = Rules::default();
            for p in ["a", "b", "c"].into_iter().take(1 + below(3) as usize).map(Symbol::new) {
                let types: Vec<Ty> =
                    (0..below(4)).map(|_| [Ty::Int, Ty::Str, Ty::Rat][below(3) as usize].clone()).collect();
                // Now and then more rows than one thread takes.
                let rows = if round % 100 == 0 { 70_000 } else { below(40) };
                let wrong = below(3) == 0;
                let cell = |ty: &Ty, below: &mut dyn FnMut(u64) -> u64| match ty {
                    Ty::Int if wrong && below(30) == 0 => {
                        Term::int([1 << 31, -(1 << 31) - 1, (1 << 31) - 1, i64::MAX][below(4) as usize])
                    }
                    Ty::Int => Term::int(below(9) as i64 - 4 - ((below(2) as i64) << 30)),
                    Ty::Str => Term::Str(format!("s{}", below(50)).as_str().into()),
                    _ => {
                        let (n, d) = (below(20) as i64 - 10, 1 + below(3) as i64);
                        Term::number(Number::make(&Integer::from(n), &Integer::from(d)).expect("not by zero"))
                    }
                };
                let rows: Vec<Vec<Term>> =
                    (0..rows).map(|_| types.iter().map(|ty| cell(ty, &mut below)).collect()).collect();
                rules.arity.insert(p.clone(), types.len());
                let column = |j: usize| Column::of(rows.iter().map(|row| row[j].clone()).collect());
                let table = if types.is_empty() || below(2) == 0 {
                    streamlog_core::Table::from(rows)
                } else {
                    streamlog_core::Table::of_pieces(vec![(0..types.len()).map(column).collect()])
                };
                rules.tables.insert(p.clone(), table.into());
                if below(4) > 0 {
                    rules.types.insert(p, types);
                }
            }
            let given = [["s3", "s7", "t"].map(|s| Term::Str(s.into())).to_vec()];
            let known = if below(2) == 0 {
                vec![]
            } else {
                vec![Arc::new(Dictionary::of(given.iter()).expect("few"))]
            };
            let (coding, codes) = numbered(&rules, &known).expect("few constants");
            let limit = if below(4) == 0 { 12 } else { MAX_ROWS };
            let expected = plainly(&rules, &coding, limit);
            let coded = code_tables(&rules, codes, limit);
            taken += usize::from(expected.is_ok());
            refused += usize::from(expected.is_err());
            assert_eq!(
                coded.map(|tables| {
                    tables.iter().map(|(p, t)| (p.clone(), (t.data.to_vec(), t.rows))).collect()
                }),
                expected,
                "round {round}"
            );
        }
        assert!(taken > 100 && refused > 50, "{taken} taken, {refused} refused");
    }

    /// The largest tables of each width, and one row more: what [`MAX_ROWS`] allows is bounded by
    /// the elements alone, and neither the product nor a comparison wraps on the way.
    #[test]
    fn a_table_is_bounded_by_its_elements() {
        assert!(fits(MAX_ROWS, 1, MAX_ROWS).is_ok());
        assert!(fits(MAX_ROWS + 1, 1, usize::MAX).is_err());
        for cols in [2, 3, 4, 7, 64, 65_535, 65_537, 1 << 20] {
            let most = MAX_ROWS / cols;
            assert!(((most * cols) as u64) < u64::from(NONE) && most * cols + cols > MAX_ROWS);
            assert!(fits(most, cols, MAX_ROWS).is_ok(), "{most} rows of {cols} columns");
            let why = fits(most + 1, cols, MAX_ROWS).expect_err("one row too many");
            let rows = most + 1;
            assert_eq!(why, format!("a table of {rows} rows and {cols} columns is too large for the device"));
        }
        const { assert!(MAX_ROWS / 3 == 1_431_655_764) };
        for (rows, cols) in [(usize::MAX, 2), (1 << 16, 1 << 16), (usize::MAX / 2 + 1, 2)] {
            assert!(fits(rows, cols, MAX_ROWS).is_err(), "{rows} rows of {cols} columns");
        }
        assert!(fits(11, 3, 10).is_err() && fits(10, 3, 10).is_ok());
    }
}
