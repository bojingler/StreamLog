//! The engine that evaluates batches on a device (`docs/implementation/device-contract.md`).
//!
//! At construction the constants of every `ext(p)` are numbered in the canonical order,
//! so that the order of the numbers is the order `≺`, and the relations are uploaded once
//! as columns of numbers. A batch then becomes one plan, and its evaluation is a fixed
//! sequence of primitives over all its (request, row) pairs at once:
//!
//! `matches`, `scan`, `compact` (the matching pairs), `project` (their request number and
//! projected columns), `sort`, `gather`, `unique`, `scan`, `compact`, `gather` (the
//! distinct rows of every request, ascending). One download brings the rows of all
//! requests back; the CPU splits them by request and decodes them.
//!
//! A predicate whose extension depends on the sets a query passes (relation positions,
//! specification v0.12, §3.6) has no extension at load. A request on one names an instance
//! `p[V̄]`: its rows are computed when a batch first asks for it ([`Instances`]), and
//! uploaded as a store of its own, numbered by a dictionary of its own. A request reads one
//! relation, so codes need to be ranks only within the relation it reads; the requests of
//! a batch on one store form its plans. The instances are kept while their sets are alive
//! ([`Kept`](crate::engine::Kept)).
//!
//! Where an instance is computed: on the CPU, by the machine that runs the program
//! ([`Instances::rows`]), unless the engine computes instances itself
//! ([`ColumnEngine::computing_instances`], the engine of a device a run names). Then the
//! machine gives the instance as rules ([`Instances::rules`]), and they are evaluated on
//! this engine's device (`datalog`), joins, closures by the dense plan and all. What
//! they compute stays there: the columns that the evaluation leaves are the store of `p[V̄]`,
//! and only the rows of an answer become terms. Of the other instances that the rules
//! compute, those that a further instance may need are kept too, and its rules read them
//! ([`datalog::evaluate_from`]): two questions about one closure compute it once. An instance
//! whose rules the machine cannot give is computed on the CPU as before, and an evaluation
//! that fails on the device is an error of the batch, which the engine that stands in for the
//! device computes again.
//!
//! Requests that name constants need few rows of an instance as a rule. If all requests of a batch on one instance
//! name a constant at the same argument, and they are few, only the rows with these constants are computed, where the
//! recursion allows it ([`crate::demand`]). They are a store of their own, which is never taken for the
//! instance: a request reads it if its constant is among those it was computed for. In the same way an instance of which
//! all rows are computed may read a recursion below it for a few values only ([`mod@crate::restrict`]).

use crate::datalog::{self, Coding, Columns, Kind};
use crate::demand::{Demand, FACTS, Next, Parts, Remembered, Shares, facts, lock};
use crate::device::{ANY, CONST, Device, HEAD, NONE, Resting, SAME, one_after_the_other};
use crate::engine::{
    Cache, Claim, Claimed, Computed, Engine, Instance, InstanceRules, Instances, Rows, instance_of,
    is_a_limit,
};
use crate::follow::{Cost, Derived, Follow, Followers, Made, No};
use crate::pace::Work;
use crate::request::{Answer, Arg, Request};
use crate::restrict::{Restricted, Whole, names, restrict};
use crate::tuples::{Codes, Extensions, Tuples, Wrong};
use std::borrow::Cow;
use std::cell::RefCell;
use std::cmp::Ordering;
use std::collections::{BTreeMap, BTreeSet};
use std::sync::atomic::{AtomicUsize, Ordering as AtomicOrdering};
use std::sync::{Arc, Mutex, OnceLock};
use streamlog_core::ranks::{Cells, Ranks, ranks};
use streamlog_core::threads::in_parts;
use streamlog_core::{Symbol, Table, Term, canon_cmp};

/// The numbering of the constants: `code(c) < code(c')` exactly when `c ≺ c'`, for two
/// constants of one type. One numbering serves all types, because a column holds values of
/// one type and only values of one column, or of two columns of one type, are compared.
/// The relations computed at load share one; an instance has its own.
#[derive(Clone, Debug, Default)]
pub struct Dictionary {
    constants: Vec<Term>,
}

/// Why there is no dictionary.
const TOO_MANY: &str = "more constants than codes";

/// The terms themselves, copied on several threads if they are many: each copy writes to the
/// count of what it shares.
fn copied(terms: &[&Term]) -> Vec<Term> {
    let mut parts = in_parts(terms, |_, terms| terms.iter().copied().cloned().collect::<Vec<_>>());
    if parts.len() == 1 { parts.remove(0) } else { parts.into_iter().flatten().collect() }
}

/// The first place from `at` on that is not `before`; the places before it are first, all of them.
/// Searched in steps that double, so that a place nearby is found at once.
fn first_from<T>(items: &[T], at: usize, before: impl Fn(&T) -> bool) -> usize {
    let mut step = 1;
    let mut from = at;
    while from + step <= items.len() && before(&items[from + step - 1]) {
        from += step;
        step *= 2;
    }
    from + items[from..items.len().min(from + step)].partition_point(before)
}

impl Dictionary {
    /// The dictionary of the constants that occur in the given rows.
    pub fn of<'a>(rows: impl Iterator<Item = &'a Vec<Term>>) -> Result<Dictionary, String> {
        let cells: Vec<&Term> = rows.flatten().collect();
        let ranks = ranks(&[Cells::Refs(&cells)]).ok_or(TOO_MANY)?;
        Ok(Dictionary { constants: copied(&ranks.distinct) })
    }

    /// The dictionary of these constants, which ascend.
    pub(crate) fn ascending(constants: Vec<Term>) -> Dictionary {
        debug_assert!(constants.is_sorted_by(|a, b| canon_cmp(a, b) == Ordering::Less));
        Dictionary { constants }
    }

    pub fn len(&self) -> usize {
        self.constants.len()
    }

    pub fn is_empty(&self) -> bool {
        self.constants.is_empty()
    }

    /// The code of a constant, if it has one.
    pub fn code(&self, c: &Term) -> Option<u32> {
        self.constants.binary_search_by(|probe| canon_cmp(probe, c)).ok().map(|i| i as u32)
    }

    pub fn constant(&self, code: u32) -> Option<&Term> {
        self.constants.get(code as usize)
    }

    /// A dictionary of the constants of `known` and of the cells, and the code of every cell by
    /// it, one list of cells after the other. It is one of `known` itself if that has them all,
    /// so that what is coded by it stays as it is.
    ///
    /// The cells are numbered first ([`ranks`]), which finds each constant once however often it
    /// occurs. Only the distinct ones are looked up among the known ones: both ascend, so each is
    /// searched from where the one before it was found.
    pub(crate) fn joined(
        known: &[Arc<Dictionary>],
        cells: &[Cells<'_>],
    ) -> Result<(Arc<Dictionary>, Vec<u32>), String> {
        let largest = known.iter().max_by_key(|d| d.len()).cloned().unwrap_or_default();
        let count: usize = cells.iter().map(Cells::len).sum();
        let mut cells = cells.to_vec();
        for (i, d) in known.iter().enumerate() {
            let seen = |other: &Arc<Dictionary>| Arc::ptr_eq(other, d);
            if !seen(&largest) && !known[..i].iter().any(seen) {
                cells.push(Cells::Terms(&d.constants));
            }
        }
        let Ranks { distinct, mut codes } = ranks(&cells).ok_or(TOO_MANY)?;
        codes.truncate(count);
        if largest.is_empty() {
            return Ok((Arc::new(Dictionary { constants: copied(&distinct) }), codes));
        }

        // Where each distinct constant stands among those of the largest, or belongs.
        let mut at = 0;
        let mut new = 0;
        let mut code_of = Vec::with_capacity(distinct.len());
        let mut added: Vec<(usize, &Term)> = Vec::new();
        for c in distinct {
            at = first_from(&largest.constants, at, |known| canon_cmp(known, c) == Ordering::Less);
            code_of.push((at + new) as u32);
            if largest.constants.get(at).is_none_or(|known| canon_cmp(known, c) != Ordering::Equal) {
                added.push((at, c));
                new += 1;
            }
        }
        if (largest.len() + new) as u64 >= u64::from(NONE) {
            return Err(TOO_MANY.into());
        }
        codes.iter_mut().for_each(|code| *code = code_of[*code as usize]);
        if added.is_empty() {
            return Ok((largest, codes));
        }
        let mut constants = Vec::with_capacity(largest.len() + new);
        let mut from = 0;
        for (at, c) in added {
            constants.extend_from_slice(&largest.constants[from..at]);
            constants.push(c.clone());
            from = at;
        }
        constants.extend_from_slice(&largest.constants[from..]);
        Ok((Arc::new(Dictionary { constants }), codes))
    }

    /// The code in `other` of each constant of this dictionary, by its code here; `other` has
    /// them all. The codes ascend, as both dictionaries do.
    pub(crate) fn codes_in(&self, other: &Dictionary) -> Result<Vec<u32>, String> {
        if std::ptr::eq(self, other) {
            return Ok((0..self.len() as u32).collect());
        }
        let mut at = other.constants.iter().enumerate();
        let mut code = |c: &Term| at.find(|(_, o)| *o == c).map(|(i, _)| i as u32);
        self.constants
            .iter()
            .map(|c| code(c).ok_or_else(|| format!("`{c}` is missing in a dictionary that should have it")))
            .collect()
    }

    /// The dictionary of the constants that are `there`, by their codes here, and the code each
    /// of them has in it (`NONE` for the others).
    pub(crate) fn only(&self, there: &[bool]) -> (Dictionary, Vec<u32>) {
        let mut constants = Vec::new();
        let mut codes = vec![NONE; self.len()];
        for ((c, code), _) in self.constants.iter().zip(&mut codes).zip(there).filter(|(_, there)| **there) {
            *code = constants.len() as u32;
            constants.push(c.clone());
        }
        (Dictionary { constants }, codes)
    }
}

/// A relation on the device: a column of `rows` elements for each of `kinds` in the store,
/// from `at`.
#[derive(Clone)]
struct Relation {
    at: usize,
    rows: usize,
    /// What each column holds. The columns computed from terms hold ranks, whatever their type.
    kinds: Vec<Kind>,
    first: First,
}

/// The first column of a relation, on the host: it ascends, so a constant in the first argument of a
/// request selects a range of rows before the device is asked.
#[derive(Clone)]
enum First {
    /// Of a relation computed at load: the program holds the codes, too.
    Codes(Codes),
    /// Of any other. If it was computed on the device, the column is fetched when a request first has
    /// such a constant.
    Column(OnceLock<Vec<u32>>),
}

impl Relation {
    fn column(&self, j: usize) -> u32 {
        (self.at + j * self.rows) as u32
    }

    fn arity(&self) -> usize {
        self.kinds.len()
    }
}

/// The most pairs that are looked at together: the steps of a plan have several buffers of as many
/// elements, so these take 128 MiB at most each.
const MAX_PAIRS: usize = 1 << 25;

/// The most elements of the instances that are kept on the device though no request asked for
/// them, but only the computation of another one ([`Kept`](crate::engine::Kept), *aside*):
/// 512 MiB, the closure of a relation of about 6,600 constants in which each reaches each.
const ASIDE: usize = 1 << 27;

/// Relations on the device, in one buffer, and the dictionary of their codes.
struct Store<B> {
    coding: Coding,
    relations: BTreeMap<Symbol, Relation>,
    buffer: Arc<B>,
    /// The one relation of the store as the evaluation left it that computed it on this device:
    /// another evaluation can read it. `None` if the store was made from terms.
    columns: Option<Columns<B>>,
}

/// The rules of an instance, ready to be evaluated.
struct Planned<B> {
    rules: datalog::Rules,
    /// The predicate of the rules that stands for the instance.
    root: Symbol,
    /// The instances that the rules compute besides and that are worth keeping, by their predicates.
    others: BTreeMap<Symbol, Instance>,
    /// The relations that they read as another evaluation left them on the device.
    given: BTreeMap<Symbol, Columns<B>>,
    /// Which instances these are, those of them that are instances.
    known: BTreeMap<Symbol, Instance>,
    /// The predicates whose extensions belong to the load.
    at_load: BTreeSet<Symbol>,
    /// Whether the rules read only a part of a recursion below the root.
    through: bool,
}

/// The rules of an instance whose facts are on the device. They do not hold the sets, or the instance would stay for ever.
struct Facts<B> {
    planned: Planned<B>,
    others: BTreeMap<Symbol, Remembered>,
}

/// What was computed of instances on a device for single constants.
type PartsOn<B> = Shares<Arc<Store<B>>, Arc<Facts<B>>>;

/// A recursion below an instance of which only a part is computed, and that other instances may read too.
struct Below<B> {
    /// Its predicate, and how it is restricted.
    p: Symbol,
    restricted: Restricted,
    #[allow(clippy::type_complexity)]
    parts: Arc<Mutex<Parts<Arc<Store<B>>, Arc<Facts<B>>>>>,
    facts: usize,
}

impl<B> Below<B> {
    /// Enters what its part took by the report of the evaluation: the recursion itself, or all of them if it only leads to them.
    fn enter(&self, evaluation: &datalog::Evaluation) {
        let Restricted { argument, how, most, .. } = self.restricted;
        let own = ['?', '>'].map(|mark| format!("{}{mark}{argument}", self.p));
        let took = took(evaluation, &|p| how.is_none() || own.iter().any(|own| own == p.as_str()));
        lock(&self.parts).charge(most, (self.facts, self.facts), took);
    }
}

/// About how long the recursions over these predicates took that were evaluated value by value, and how long all their values would, if
/// that was asked.
fn took(evaluation: &datalog::Evaluation, over: &dyn Fn(&Symbol) -> bool) -> (u64, Option<u64>) {
    let mut took = (0, None);
    for apart in evaluation.components.iter().filter(|c| c.preds.iter().any(over)).filter_map(|c| c.apart) {
        took = (took.0 + apart.took, took.1.max(apart.whole));
    }
    took
}

/// What an evaluation of these rules took, by what it read and derived: the same on every run. (Eleven programs on an Apple M4 Max with
/// `cores`, 2026-12-29.) `given` are the relations that it read ready-made, with their rows.
fn cost(rules: &datalog::Rules, evaluation: &datalog::Evaluation, given: &BTreeMap<Symbol, usize>) -> Cost {
    let facts = rules.tables.values().map(|rows| rows.len()).sum::<usize>() as u64;
    let ready =
        given.iter().map(|(p, rows)| (p.clone(), Derived { inferences: *rows as u64, rows: *rows as u64 }));
    let mut cost = Cost { nanoseconds: 100_000 + 35 * facts, facts, derived: ready.collect() };
    for c in &evaluation.components {
        let inferences = c.rounds.iter().map(|round| round.inferences).sum::<u64>();
        for p in &c.preds {
            let added = c.rounds.iter().flat_map(|round| &round.added).filter(|(q, _)| q == p);
            let rows = added.map(|(_, rows)| *rows as u64).sum();
            cost.derived.insert(p.clone(), Derived { inferences: inferences / c.preds.len() as u64, rows });
        }
        cost.nanoseconds += match (&c.dense, &c.apart) {
            // Fifths of a nanosecond for each element of the matrices.
            (Some(dense), _) => ((c.rounds.len().saturating_sub(dense.from)) * dense.n * dense.n) as u64 / 5,
            (_, Some(apart)) => apart.took,
            _ if c.by_rows || c.by_index => 3 * inferences,
            _ => 30 * inferences,
        };
    }
    cost
}

impl<B> Planned<B> {
    /// The same rules reading these of their tables on the device. `None` if they make an instance of values that are no sets.
    fn with(&self, tables: BTreeMap<Symbol, Columns<B>>) -> Option<Facts<B>> {
        let mut rules = self.rules.clone();
        rules.tables.retain(|name, _| !tables.contains_key(name));
        rules.given.extend(tables.keys().cloned());
        let remembered = |(name, inst): (&Symbol, &Instance)| Some((name.clone(), Remembered::of(inst)?));
        let others = self.others.iter().map(remembered).collect::<Option<_>>()?;
        let planned = Planned {
            rules,
            root: self.root.clone(),
            others: BTreeMap::new(),
            given: self
                .given
                .iter()
                .map(|(name, columns)| (name.clone(), columns.clone()))
                .chain(tables)
                .collect(),
            known: BTreeMap::new(),
            at_load: self.at_load.clone(),
            through: false,
        };
        Some(Facts { planned, others })
    }

    /// The same with other rules for `root`, which may read less.
    fn reading(&self, rules: datalog::Rules, root: Symbol) -> Planned<B> {
        let read = |name: &&Symbol| rules.arity.contains_key(*name);
        let instances = |of: &BTreeMap<Symbol, Instance>| {
            of.iter().filter(|(name, _)| read(name)).map(|(n, i)| (n.clone(), i.clone())).collect()
        };
        let given = self.given.iter().filter(|(name, _)| read(name));
        Planned {
            others: instances(&self.others),
            given: given.map(|(name, columns)| (name.clone(), columns.clone())).collect(),
            known: instances(&self.known),
            at_load: self.at_load.clone(),
            through: false,
            rules,
            root,
        }
    }

    /// The instances that an evaluation of the rules makes besides that of the root.
    fn makes(&self) -> impl Iterator<Item = Instance> + '_ {
        self.others.values().cloned()
    }
}

/// The rows of a part, and what else its evaluation gave.
struct Computation<B> {
    store: Store<B>,
    /// About how long it took and, if that was asked, how long the whole instance would take, in nanoseconds.
    took: (u64, Option<u64>),
    /// The rules of the instance with the facts that the evaluation has left on the device.
    facts: Option<Arc<Facts<B>>>,
}

/// Whether so many elements can be numbered on a device.
fn sized(elements: usize) -> Result<(), String> {
    if elements as u64 >= u64::from(NONE) {
        return Err("the relations do not fit in one buffer".into());
    }
    Ok(())
}

impl<B> Store<B> {
    /// The relations `ext`, by the codes of one dictionary, uploaded as one buffer: the codes that
    /// the evaluation at load gave them, or else a dictionary made for them.
    fn new<D: Device<Buffer = B>>(device: &D, ext: &Extensions) -> Result<Store<B>, String> {
        let coded: Option<Vec<(&Symbol, &Codes)>> = ext.iter().map(|(p, t)| Some((p, t.codes()?))).collect();
        match coded.as_deref() {
            Some([first, others @ ..])
                if others.iter().all(|(_, codes)| codes.coding.same_as(&first.1.coding)) =>
            {
                Store::of_codes(device, coded.as_deref().unwrap_or_default(), &first.1.coding)
            }
            _ => Store::of_terms(device, &ext.iter().map(|(p, t)| (p, t.terms())).collect::<Vec<_>>()),
        }
    }

    /// The store of relations whose codes are of one dictionary.
    fn of_codes<D: Device<Buffer = B>>(
        device: &D,
        ext: &[(&Symbol, &Codes)],
        coding: &Coding,
    ) -> Result<Store<B>, String> {
        let mut store: Vec<&[u32]> = Vec::new();
        let (mut at, mut relations) = (0, BTreeMap::new());
        for (name, codes) in ext {
            store.extend((0..codes.kinds.len()).map(|w| codes.column(w)));
            let first = First::Codes((*codes).clone());
            relations.insert(
                (*name).clone(),
                Relation { at, rows: codes.rows, kinds: codes.kinds.clone(), first },
            );
            at += codes.rows * codes.kinds.len();
        }
        sized(at)?;
        let buffer = Arc::new(device.upload_columns(&store)?);
        Ok(Store { coding: coding.clone(), relations, buffer, columns: None })
    }

    /// The store of relations given as rows of terms.
    fn of_terms<D: Device<Buffer = B>>(device: &D, ext: &[(&Symbol, Rows)]) -> Result<Store<B>, String> {
        let ext: Vec<(&Symbol, Cow<'_, [Vec<Term>]>)> =
            ext.iter().map(|(name, rows)| (*name, rows.to_written())).collect();
        let dictionary = Dictionary::of(ext.iter().flat_map(|(_, rows)| rows.iter()))?;
        let mut store: Vec<u32> = Vec::new();
        let mut relations = BTreeMap::new();
        for (name, rows) in ext {
            let arity = rows.first().map_or(0, Vec::len);
            let at = store.len();
            for j in 0..arity {
                for row in rows.iter() {
                    let code = row.get(j).and_then(|c| dictionary.code(c));
                    store.push(
                        code.ok_or_else(|| format!("a row of `{name}` does not have {arity} constants"))?,
                    );
                }
            }
            let first = if arity == 0 { Vec::new() } else { store[at..at + rows.len()].to_vec() };
            if !first.is_sorted() {
                return Err(format!("the rows of `{name}` do not ascend"));
            }
            let kinds = vec![Kind::Rank; arity];
            let relation = Relation { at, rows: rows.len(), kinds, first: First::Column(first.into()) };
            relations.insert((*name).clone(), relation);
        }
        sized(store.len())?;
        let coding = Coding { dictionary: Arc::new(dictionary) };
        Ok(Store { coding, relations, buffer: Arc::new(device.upload_vec(store)?), columns: None })
    }

    /// The store of the relation `p` as an evaluation left it on the device: its columns are
    /// where they are, after the zeros.
    fn of(p: &Symbol, columns: Columns<B>) -> Store<B> {
        let Columns { data, rows, kinds, dictionary } = columns.clone();
        let relation = Relation { at: rows, rows, kinds, first: First::Column(OnceLock::new()) };
        Store {
            coding: Coding { dictionary },
            relations: BTreeMap::from([(p.clone(), relation)]),
            buffer: data,
            columns: Some(columns),
        }
    }

    /// The rows of the one relation of the store, as terms.
    fn rows<D: Device<Buffer = B>>(&self, device: &D) -> Result<Vec<Vec<Term>>, String> {
        let Some(relation) = self.relations.values().next() else { return Ok(Vec::new()) };
        let (n, arity) = (relation.rows, relation.arity());
        let data = device.download(&self.buffer, relation.at + n * arity)?;
        let constant = |i: usize, j: usize| {
            let code = data.get(relation.at + j * n + i)?;
            Some(self.coding.read(relation.kinds[j], *code)?.into_owned())
        };
        let row = |i: usize| (0..arity).map(|j| constant(i, j)).collect::<Option<Vec<Term>>>();
        (0..n).map(row).collect::<Option<_>>().ok_or("a number that is no code".into())
    }

    /// The number of its elements on the device, without the zeros.
    fn elements(&self) -> usize {
        self.relations.values().map(|rel| rel.rows * rel.arity()).sum()
    }

    /// The first column of a relation of the store, which has one.
    fn first<'r, D: Device<Buffer = B>>(&self, device: &D, rel: &'r Relation) -> Result<&'r [u32], String> {
        let first = match &rel.first {
            First::Codes(codes) => return Ok(codes.column(0)),
            First::Column(first) => first,
        };
        if first.get().is_none() {
            let column = device.download(&self.buffer, rel.at + rel.rows)?.split_off(rel.at);
            if !column.is_sorted() {
                return Err("the device returned rows that do not ascend".into());
            }
            // Another thread may have been faster: with the same column.
            let _ = first.set(column);
        }
        Ok(first.get().map_or(&[], Vec::as_slice))
    }
}

pub struct ColumnEngine<D: Device> {
    device: D,
    /// The extensions computed at load.
    load: Store<D::Buffer>,
    /// Where the rows of relation instances come from.
    instances: Option<Arc<dyn Instances>>,
    /// The instances that batches asked for, and those that these were computed from and
    /// others may need, each a store of its own, kept while their sets are alive.
    kept: Cache<Arc<Store<D::Buffer>>>,
    /// The most elements of the instances kept aside, and of the parts of one ([`ASIDE`]).
    aside: usize,
    /// Whether the instances are computed on this engine's device from the rules the
    /// machine gives, rather than on the CPU.
    computes_instances: bool,
    /// Whether only the rows of an instance that requests ask for may be computed.
    demand: Demand,
    /// What was computed so of the instances, and at which arguments that is not possible, by the predicate.
    parts: PartsOn<D::Buffer>,
    whole_only: Mutex<BTreeSet<(Symbol, usize)>>,
    /// The instances that are followed from set to set.
    follow: Follow,
    followers: Followers,
    /// How many instances were computed on the device, how many of those took the dense
    /// plan, how many were computed on the CPU, of how many on the device only a part was, and how many read only a part of
    /// a recursion below; and how many were not computed, but followed from the one before.
    computed: [AtomicUsize; 6],
    /// The most pairs of a plan with several requests; a larger batch is evaluated as several
    /// plans.
    pub max_pairs: usize,
}

/// What the engine keeps of a request that is sent to the device.
#[derive(Clone, Debug)]
pub struct Sent {
    /// The position of the request in the batch.
    pub slot: usize,
    /// The number of its projected columns.
    pub width: usize,
    /// What they hold.
    kinds: Vec<Kind>,
}

/// What is known of the rows that a request finds, projected, in the order of the relation.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Debug)]
pub enum Order {
    Any,
    /// They ascend, and equal ones follow each other.
    Ascending,
    /// They ascend, and no two are equal.
    Distinct,
}

impl Order {
    /// The rows of a relation ascend by their first column, then the second, and so on. Two that match
    /// differ first in a column with a variable that no column before has. If the projection
    /// begins with the first of these columns, it ascends as well, and with all of them it is distinct.
    fn of(request: &Request) -> Order {
        let mut free = (0..request.args.len()).filter(|j| request.args[*j] == Arg::Var(*j));
        if !request.project.iter().all(|k| free.next() == Some(*k)) {
            return Order::Any;
        }
        if free.next().is_none() { Order::Distinct } else { Order::Ascending }
    }
}

/// A batch, or a part of one, as the device sees it.
#[derive(Clone, Debug)]
pub struct Plan {
    /// The encoding that `matches` and `project` read (see [`crate::device`]).
    pub data: Vec<u32>,
    /// The number of its (request, row) pairs; at least one.
    pub pairs: usize,
    /// What holds for each of its requests.
    pub order: Order,
    /// Its requests, in the order of their numbers in the plan. Each looks at one row at
    /// least.
    pub sent: Vec<Sent>,
}

impl Plan {
    /// The widest projection of its requests.
    pub fn width(&self) -> usize {
        self.sent.iter().map(|s| s.width).max().unwrap_or(0)
    }
}

impl<D: Device> ColumnEngine<D> {
    /// `ext` maps every GPU-eligible predicate to its extension: distinct rows, ascending.
    pub fn new(device: D, ext: &Extensions) -> Result<ColumnEngine<D>, String> {
        let load = Store::new(&device, ext)?;
        Ok(ColumnEngine {
            device,
            load,
            instances: None,
            kept: Cache::new(ASIDE),
            aside: ASIDE,
            computes_instances: false,
            demand: Demand::Auto,
            parts: Shares::default(),
            whole_only: Mutex::default(),
            follow: Follow::Auto,
            followers: Followers::default(),
            computed: [0; 6].map(AtomicUsize::new),
            max_pairs: MAX_PAIRS,
        })
    }

    /// An engine on another device over the same extensions, as this one has coded them: to
    /// code them again takes far longer than to copy them.
    pub fn on<E: Device>(&self, device: E) -> Result<ColumnEngine<E>, String> {
        let elements = self.load.relations.values().map(|r| r.rows * r.arity()).sum();
        let buffer = Arc::new(device.upload(&self.device.download(&self.load.buffer, elements)?)?);
        let coding = Coding { dictionary: self.load.coding.dictionary.clone() };
        let relations = self.load.relations.clone();
        Ok(ColumnEngine {
            load: Store { coding, relations, buffer, columns: None },
            ..ColumnEngine::new(device, &BTreeMap::new())?
        })
    }

    /// The engine that also answers requests on the relation instances of `instances`.
    pub fn with_instances(mut self, instances: Option<Arc<dyn Instances>>) -> ColumnEngine<D> {
        self.instances = instances;
        self
    }

    /// The engine that computes the relation instances on its own device, from the rules
    /// that [`Instances::rules`] gives; those it does not give are still computed on the
    /// CPU.
    pub fn computing_instances(mut self) -> ColumnEngine<D> {
        self.computes_instances = true;
        self
    }

    /// The engine that computes instances only for the constants that requests name as `demand` says
    /// (otherwise [`Demand::Auto`]).
    pub fn by_demand(mut self, demand: Demand) -> ColumnEngine<D> {
        self.demand = demand;
        self
    }

    /// The engine that follows sets as `follow` says (otherwise [`Follow::Auto`]).
    pub fn following(mut self, follow: Follow) -> ColumnEngine<D> {
        self.follow = follow;
        self
    }

    /// The engine that keeps at most so many elements of the instances that no request asked
    /// for, but only the computation of another one, and of what was computed for single constants of one instance
    /// (otherwise 2²⁷, 512 MiB, of each).
    pub fn keeping_aside(mut self, elements: usize) -> ColumnEngine<D> {
        (self.kept, self.aside) = (Cache::new(elements), elements);
        self
    }

    /// The dictionary of the extensions computed at load.
    pub fn dictionary(&self) -> &Dictionary {
        &self.load.coding.dictionary
    }

    /// The extensions computed at load, on the device, as one buffer.
    pub fn store(&self) -> &D::Buffer {
        &self.load.buffer
    }

    /// The plans of a batch over the extensions computed at load. A request whose answer
    /// is empty whatever the rows are (an argument that no constant unifies with, a
    /// constant that occurs in no row, an empty range of the first column) is in no plan.
    pub fn plans(&self, batch: &[Request]) -> Result<Vec<Plan>, String> {
        let requests: Vec<(usize, &Request)> = batch.iter().enumerate().collect();
        self.plans_on(&self.load, &requests)
    }

    /// The rules of an instance, with the columns of the instances they read. `None` if it is to be computed on the
    /// CPU.
    fn rules(&self, inst: &Instance) -> Result<Option<Planned<D::Buffer>>, String> {
        let Some(instances) = self.instances.as_ref().filter(|_| self.computes_instances) else {
            return Ok(None);
        };
        let mut given = Vec::new();
        let mut known = |other: &Instance| {
            let columns = self.kept.read(other).and_then(|store| store.columns.clone());
            given.extend(columns.clone());
            columns.is_some()
        };
        let Some(InstanceRules { rules, made, given: names, at_load, .. }) =
            instances.rules(inst, &mut known)?
        else {
            return Ok(None);
        };
        let root = made.first().ok_or("rules that make no instance")?.0.clone();
        let others = made.into_iter().skip(1).collect();
        let given = names.iter().map(|(name, _)| name.clone()).zip(given).collect();
        let known = names.into_iter().collect();
        Ok(Some(Planned { rules, root, others, given, known, at_load, through: false }))
    }

    /// The rules of an instance whose sets have so many `facts`, or of its rows with the constants `asked` at an argument, that
    /// compute the recursions below it only where they are read; and those of these recursions that others may read too.
    #[allow(clippy::type_complexity)]
    fn restricted(
        &self,
        whole: &Planned<D::Buffer>,
        facts: usize,
        asked: Option<(usize, &[Term])>,
    ) -> Result<(Planned<D::Buffer>, Vec<Below<D::Buffer>>), Whole> {
        let always = self.demand == Demand::Always;
        // With so few facts nothing below has enough for a part.
        if self.demand == Demand::Never || (!always && facts < FACTS) {
            return Err(Whole::Now);
        }
        let mut below = BTreeMap::new();
        let mut may = |p: &Symbol, most: usize| {
            if whole.at_load.contains(p) {
                return false;
            }
            let Some(inst) = whole.others.get(p).or_else(|| whole.known.get(p)) else {
                // Nobody else reads it.
                return always || most.saturating_mul(FACTS) <= facts;
            };
            let Some((parts, facts)) = self.parts.of(inst, if always { 0 } else { FACTS }, !always) else {
                return false;
            };
            let mut account = lock(&parts);
            if whole.known.contains_key(p) {
                account.count_values(most);
                return false;
            }
            let pays = always || account.pay(most, facts);
            if !pays {
                account.count_values(most);
            }
            drop(account);
            if pays {
                below.insert(p.clone(), (parts, facts));
            }
            pays
        };
        let part = restrict(&whole.rules, &whole.root, asked, &mut may)?;
        let mut planned = whole.reading(part.rules, part.pred);
        planned.through = part.restricted.iter().any(|(p, r)| *p != whole.root && r.how.is_some());
        let below = below.into_iter().filter_map(|(p, (parts, facts))| {
            let restricted = *part.restricted.get(&p)?;
            Some(Below { p, restricted, parts, facts })
        });
        let below: Vec<Below<D::Buffer>> = below.collect();
        planned.rules.weigh = below.iter().any(|b| lock(&b.parts).next().weigh);
        Ok((planned, below))
    }

    /// Evaluates rules on this engine's device and keeps the instances besides the root that they
    /// make: the columns of the root, and what the evaluation reports. `tables` are tables of the rules whose columns
    /// are wanted too.
    #[allow(clippy::type_complexity)]
    fn evaluated(
        &self,
        inst: &Instance,
        Planned { rules, root, others, given, through, .. }: &Planned<D::Buffer>,
        tables: &mut BTreeMap<Symbol, Option<Columns<D::Buffer>>>,
        claim: &Claim<'_, Arc<Store<D::Buffer>>>,
    ) -> Result<(Columns<D::Buffer>, datalog::Evaluation), String> {
        let p = &inst.0;
        let mut found = None;
        let asked = others.keys().chain([root]).chain(tables.keys()).cloned().collect();
        let mut keep = |name: &Symbol, columns: Columns<D::Buffer>| {
            if name == root {
                found = Some(columns);
            } else if let Some(table) = tables.get_mut(name) {
                *table = Some(columns);
            } else if let Some(made) = others.get(name) {
                let size = columns.size();
                claim.keep(made, Arc::new(Store::of(&made.0, columns)), Some(size));
            }
        };
        let evaluation = datalog::evaluate_from(&self.device, rules, given, &asked, &mut keep)
            .map_err(|why| format!("the instance of `{p}` on the device: {why}"))?;
        self.computed[0].fetch_add(1, AtomicOrdering::Relaxed);
        self.computed[4].fetch_add(*through as usize, AtomicOrdering::Relaxed);
        let ready = given.iter().map(|(p, columns)| (p.clone(), columns.rows)).collect();
        self.followers.computed(inst, cost(rules, &evaluation, &ready));
        if evaluation.components.iter().any(|c| c.dense.is_some()) {
            self.computed[1].fetch_add(1, AtomicOrdering::Relaxed);
        }
        let columns = found.ok_or_else(|| format!("the instance of `{p}` was not computed on the device"))?;
        Ok((columns, evaluation))
    }

    /// The store of the instance `p[V̄]`, computed when a batch first asks for it. Before a
    /// new one is, those whose sets no task holds any more are released. Another thread that
    /// asks for the same one, or for one that shares with it what is not computed yet, waits. `ready` may have its rules.
    fn instance(
        &self,
        inst: &Instance,
        ready: &RefCell<Option<Arc<Planned<D::Buffer>>>>,
    ) -> Result<Arc<Store<D::Buffer>>, String> {
        let p = &inst.0;
        let Some(instances) = &self.instances else {
            return Err(format!("`{p}` has no extension: it is not GPU-eligible"));
        };
        let plan = || {
            let whole = match ready.take() {
                Some(whole) => Some(whole),
                None => self.rules(inst)?.map(Arc::new),
            };
            let planned = whole.map(|whole| match self.restricted(&whole, facts(inst), None) {
                Ok((planned, below)) => (Arc::new(planned), below),
                Err(_) => (whole, Vec::new()),
            });
            let others = planned.iter().flat_map(|(planned, _)| planned.makes());
            let makes = [inst.clone()].into_iter().chain(others).collect();
            Ok((planned, makes))
        };
        self.kept.ask(inst, plan, |planned, claim| {
            let store = match planned {
                Some((planned, below)) => {
                    let (columns, evaluation) =
                        self.evaluated(inst, &planned, &mut BTreeMap::new(), claim)?;
                    below.iter().for_each(|below| below.enter(&evaluation));
                    Store::of(p, columns)
                }
                None => {
                    self.computed[2].fetch_add(1, AtomicOrdering::Relaxed);
                    self.followers.computed(inst, Cost::on_the_cpu());
                    let rows = Tuples::from(instances.rows(p, &inst.1)?);
                    Store::new(&self.device, &BTreeMap::from([(p.clone(), rows)]))?
                }
            };
            let store = Arc::new(store);
            claim.keep(inst, store.clone(), None);
            Ok(store)
        })
    }

    /// The rows of the instance, whose sets have so many `facts`, that have one of the constants `asked` at the
    /// argument `g`. If the rules do not allow that, they are left in `ready`, which may have them before, too.
    fn part(
        &self,
        (inst, facts): (&Instance, usize),
        g: usize,
        asked: &[Term],
        next: &Next<Arc<Facts<D::Buffer>>>,
        ready: &RefCell<Option<Arc<Planned<D::Buffer>>>>,
    ) -> Result<Result<Computation<D::Buffer>, Whole>, String> {
        let p = &inst.0;
        // What is claimed is this part, under a name of its own: nobody takes it for the instance. (The constants
        // are no set value there, or the claim would belong to a set that no task holds.)
        let key = |part: &Symbol| {
            let asked = Term::Tup(asked.iter().cloned().collect());
            (part.clone(), inst.1.iter().cloned().chain([asked]).collect())
        };
        let part_of = Symbol::new(&format!("{p}?{g}"));
        // The facts as an earlier part left them, unless another instance that the rules make is there by now: then they read it.
        let left = || {
            let facts = next.facts.as_ref()?;
            let there = |(name, inst): (&Symbol, &Remembered)| Some((name.clone(), inst.there()?));
            let others: BTreeMap<Symbol, Instance> = facts.others.iter().map(there).collect::<Option<_>>()?;
            let made = others.values().any(|inst| self.kept.read(inst).is_some());
            let planned = &facts.planned;
            (!made)
                .then(|| Planned { others, ..planned.reading(planned.rules.clone(), planned.root.clone()) })
        };
        let plan = || {
            let whole = match ready.take() {
                Some(whole) => whole,
                None => match left().map_or_else(|| self.rules(inst), |left| Ok(Some(left)))? {
                    Some(planned) => Arc::new(planned),
                    None => return Ok((Err(Whole::Always), Vec::new())),
                },
            };
            match self.restricted(&whole, facts, Some((g, asked))) {
                Ok((planned, below)) => {
                    let makes = [key(&part_of)].into_iter().chain(planned.makes()).collect();
                    Ok((Ok((whole, planned, below)), makes))
                }
                Err(why) => {
                    ready.replace(Some(whole));
                    Ok((Err(why), Vec::new()))
                }
            }
        };
        let (whole, mut planned, below, claim) = match self.kept.claim(&key(&part_of), plan)? {
            Claimed::Planned(Ok((whole, planned, below)), claim) => (whole, planned, below, claim),
            Claimed::Planned(Err(why), _) => return Ok(Err(why)),
            Claimed::Kept(_) => return Ok(Err(Whole::Now)),
        };
        planned.rules.weigh |= next.weigh;
        // The tables that the part reads of the instance. Not if these are far larger than its sets, for each of which they
        // would be there; nor if the instance reads others, which are kept only as long as there is room, or makes some now, which
        // the next part is to read.
        let mut tables: BTreeMap<Symbol, Option<Columns<D::Buffer>>> = BTreeMap::new();
        let read = || whole.rules.tables.iter().filter(|(name, _)| planned.rules.tables.contains_key(*name));
        let rows: usize = read().map(|(_, rows)| rows.len()).sum();
        if next.keep && whole.given.is_empty() && planned.others.is_empty() && rows <= 4 * facts {
            tables.extend(read().map(|(name, _)| (name.clone(), None)));
        }
        let (columns, evaluation) = self.evaluated(inst, &planned, &mut tables, &claim)?;
        below.iter().for_each(|below| below.enter(&evaluation));
        let tables: BTreeMap<_, _> = tables.into_iter().filter_map(|(name, c)| Some((name, c?))).collect();
        let facts = if tables.is_empty() { None } else { whole.with(tables).map(Arc::new) };
        self.computed[3].fetch_add(1, AtomicOrdering::Relaxed);
        Ok(Ok(Computation { store: Store::of(p, columns), took: took(&evaluation, &|_| true), facts }))
    }

    /// The stores that the requests on an instance read, each with its requests: the instance, or
    /// where it pays the rows with the constants that all requests name at one argument.
    #[allow(clippy::type_complexity)]
    fn stores<'r>(
        &self,
        inst: &Instance,
        requests: Vec<(usize, &'r Request)>,
    ) -> Result<Vec<(Arc<Store<D::Buffer>>, Vec<(usize, &'r Request)>)>, String> {
        let ready = RefCell::new(None);
        if !self.computes_instances || self.demand == Demand::Never {
            return Ok(vec![(self.instance(inst, &ready)?, requests)]);
        }
        // The constants at an argument, each once, if every request has one there.
        let constants = |g: usize| -> Option<Vec<&Term>> {
            let at = |(_, request): &(usize, &'r Request)| match &request.args[g] {
                Arg::Const(c) => Some(c),
                _ => None,
            };
            let mut constants: Vec<&Term> = requests.iter().map(at).collect::<Option<_>>()?;
            constants.sort_by(|a, b| canon_cmp(a, b));
            constants.dedup();
            Some(constants)
        };
        let arity = requests.iter().map(|(_, request)| request.args.len()).min().unwrap_or(0);
        if let Some(store) = self.kept.there(inst) {
            if let Some(parts) = self.parts.counting(inst) {
                let named = (0..arity).find_map(|g| Some((g, constants(g)?)));
                lock(&parts).count(named.as_ref().map(|(g, constants)| (*g, &constants[..])));
            }
            return Ok(vec![(store, requests)]);
        }
        let always = self.demand == Demand::Always;
        let least = if always { 0 } else { FACTS };
        // Why the whole does not fit, if it was tried.
        let mut too_large = None;
        for g in 0..arity {
            if lock(&self.whole_only).contains(&(inst.0.clone(), g)) {
                continue;
            }
            let Some(constants) = constants(g) else { continue };
            let Some((parts, facts)) = self.parts.of(inst, least, !always) else { break };
            // The stores with the constants that were asked for before, and the other constants.
            let mut there: Vec<(&Term, Arc<Store<D::Buffer>>)> = Vec::new();
            let mut asked: Vec<Term> = Vec::new();
            let (pays, next) = {
                let mut parts = lock(&parts);
                parts.count(Some((g, &constants)));
                for c in constants {
                    match parts.with(g, c) {
                        Some(store) => there.push((c, store)),
                        None => asked.push(c.clone()),
                    }
                }
                (always || asked.is_empty() || parts.pay(asked.len(), facts), parts.next())
            };
            if !asked.is_empty() {
                if !pays && too_large.is_none() {
                    match self.instance(inst, &ready) {
                        // The rows that a few constants have may fit where all do not.
                        Err(why) if is_a_limit(&why) => {
                            lock(&parts).too_large();
                            too_large = Some(why);
                        }
                        whole => {
                            self.parts.forget(inst);
                            return Ok(vec![(whole?, requests)]);
                        }
                    }
                }
                let Computation { store, took, facts: left } =
                    match self.part((inst, facts), g, &asked, &next, &ready)? {
                        Ok(part) => part,
                        Err(why) => {
                            if why == Whole::Always {
                                lock(&self.whole_only).insert((inst.0.clone(), g));
                            }
                            continue;
                        }
                    };
                let (elements, store) = (store.elements(), Arc::new(store));
                let coded = if next.facts.is_some() { 0 } else { facts };
                let mut parts = lock(&parts);
                parts.enter((g, &asked, store.clone()), elements, (coded, facts), took, self.aside);
                parts.keep(left);
                drop(parts);
                there.extend(asked.iter().map(|c| (c, store.clone())));
            }
            // The requests by the store that has their rows.
            let mut by_store: Vec<(Arc<Store<D::Buffer>>, Vec<(usize, &'r Request)>)> = Vec::new();
            for (slot, request) in requests {
                let store = there.iter().find(|(c, _)| matches!(&request.args[g], Arg::Const(d) if d == *c));
                let (_, store) = store.ok_or("a request without its part")?;
                match by_store.iter_mut().find(|(other, _)| Arc::ptr_eq(other, store)) {
                    Some((_, requests)) => requests.push((slot, request)),
                    None => by_store.push((store.clone(), vec![(slot, request)])),
                }
            }
            return Ok(by_store);
        }
        self.parts.forget(inst);
        match too_large {
            Some(why) => Err(why),
            None => Ok(vec![(self.instance(inst, &ready)?, requests)]),
        }
    }

    /// Whether what the requests read of an instance was computed before and is kept.
    fn is_there(&self, inst: &Instance, requests: &[(usize, Request)]) -> bool {
        let of_a_part = || {
            let parts = self.parts.counting(inst)?;
            let parts = lock(&parts);
            let there = |g: usize| {
                requests
                    .iter()
                    .all(|(_, r)| matches!(&r.args[g], Arg::Const(c) if parts.with(g, c).is_some()))
            };
            Some((0..requests.first()?.1.args.len()).any(there))
        };
        self.follow != Follow::Always && (self.kept.knows(inst) || of_a_part().unwrap_or(false))
    }

    /// The answers to requests on an instance that is followed from the one before; and that is no matter of the device.
    fn followed(&self, inst: &Instance, requests: &[(usize, Request)]) -> Option<Vec<Answer>> {
        let instances = self.instances.as_ref().filter(|_| self.computes_instances)?;
        let mut make = |asked: Option<(usize, &[Term])>| {
            // What belongs to the load never changes: it is read from where it is.
            let Ok(Some(InstanceRules { mut rules, made, given, sets, .. })) =
                instances.rules(inst, &mut |other| other.1.is_empty())
            else {
                return Err(No::Never);
            };
            let root = made.first().ok_or(No::Never)?.0.clone();
            for (name, of_load) in given {
                let store = self.instance(&of_load, &RefCell::new(None)).map_err(|_| No::Now)?;
                // Tables of the program that are far larger than the sets would be copied for each row of sets.
                let rows = store.relations.values().map(|rel| rel.rows).sum::<usize>();
                if rows > 16 * facts(inst) + (1 << 12) {
                    return Err(No::Now);
                }
                rules.given.remove(&name);
                rules.tables.insert(name, Table::from(store.rows(&self.device).map_err(|_| No::Now)?).into());
            }
            // Here every number has a place, also one that has no code on a device.
            rules.types.clear();
            // The rows of a relation argument are flat (§3.6), so its set stands in none of the rules' constants, and the rules are the
            // same for every set.
            let table = asked.map(|(g, _)| names(&root, g)[0].clone());
            match (restrict(&rules, &root, asked, &mut |_, _| true), asked) {
                (Ok(part), _) => Ok(Made { rules: part.rules, root: part.pred, sets, asked: table }),
                (Err(_), Some(_)) => Err(No::Never),
                (Err(_), None) => Ok(Made { rules, root, sets, asked: None }),
            }
        };
        let requests: Vec<&Request> = requests.iter().map(|(_, request)| request).collect();
        let how = (if self.demand == Demand::Never { Follow::Never } else { self.follow }, self.aside);
        let (answers, new) = self.followers.answer(inst, &requests, how, &mut make)?;
        self.computed[5].fetch_add(new as usize, AtomicOrdering::Relaxed);
        Some(answers)
    }

    /// How many rows of sets are followed at the moment.
    pub fn sets_followed(&self) -> usize {
        self.followers.len()
    }

    /// The number of relation instances kept on the device.
    pub fn instances_kept(&self) -> usize {
        self.kept.len()
    }

    /// The number of relation instances of which only what requests asked for is kept.
    pub fn instances_in_part(&self) -> usize {
        self.parts.len()
    }

    /// How the relation instances this engine asked for so far were computed.
    pub fn instances_computed(&self) -> Computed {
        let [on_device, dense, on_cpu, in_part, through, followed] =
            self.computed.each_ref().map(|c| c.load(AtomicOrdering::Relaxed));
        Computed { on_device, dense, on_cpu, in_part, through, followed }
    }

    /// The plans of the requests `(slot, request)` on one store.
    fn plans_on(&self, store: &Store<D::Buffer>, batch: &[(usize, &Request)]) -> Result<Vec<Plan>, String> {
        let mut plans = Vec::new();
        let (mut heads, mut body, mut sent, mut pairs) = (Vec::new(), Vec::new(), Vec::new(), 0);
        let mut order = Order::Distinct;
        for &(slot, request) in batch {
            let (heads_before, body_before) = (heads.len(), body.len());
            let more = self.lower(store, request, &mut heads, &mut body, pairs)?;
            if more == 0 {
                continue;
            }
            // A request that looks at more rows than a plan is to have gets a plan of its own: it
            // looks at one relation, whose rows a 32-bit number counts.
            if pairs > 0 && pairs + more > self.max_pairs {
                // The plan is full, and the request opens the next one.
                heads.truncate(heads_before);
                body.truncate(body_before);
                let data = assemble(&heads, &body);
                plans.push(Plan { data, pairs, order, sent: std::mem::take(&mut sent) });
                (heads, body, pairs, order) = (Vec::new(), Vec::new(), 0, Order::Distinct);
                self.lower(store, request, &mut heads, &mut body, pairs)?;
            }
            let rel = &store.relations[&request.pred];
            let kinds = request.project.iter().map(|k| rel.kinds[*k]).collect();
            sent.push(Sent { slot, width: request.project.len(), kinds });
            pairs += more;
            order = order.min(Order::of(request));
        }
        if pairs > 0 {
            plans.push(Plan { data: assemble(&heads, &body), pairs, order, sent });
        }
        Ok(plans)
    }

    /// Appends the request to the plan under construction, unless its answer is empty
    /// whatever the device says. Returns the number of its pairs.
    fn lower(
        &self,
        store: &Store<D::Buffer>,
        request: &Request,
        heads: &mut Vec<u32>,
        body: &mut Vec<u32>,
        pairs: usize,
    ) -> Result<usize, String> {
        let Some(rel) = store.relations.get(&request.pred) else {
            return Err(format!("`{}` has no extension: it is not GPU-eligible", request.pred));
        };
        // A relation without rows has no arity of its own; nothing matches in it.
        if rel.rows == 0 {
            return Ok(0);
        }
        if request.args.len() != rel.arity() {
            return Err(format!(
                "`{}` has {} columns, the request has {}",
                request.pred,
                rel.arity(),
                request.args.len()
            ));
        }
        let mut pattern = Vec::with_capacity(3 * rel.arity());
        for (j, arg) in request.args.iter().enumerate() {
            let (kind, value) = match arg {
                Arg::Var(k) if *k == j => (ANY, 0),
                Arg::Var(k) if *k < j => (SAME, rel.column(*k)),
                Arg::Var(k) => return Err(format!("column {j} refers to the later column {k}")),
                // A constant that occurs in no row may have no code: no row can match.
                Arg::Const(c) => match store.coding.code(rel.kinds[j], c)? {
                    Some(code) => (CONST, code),
                    None => return Ok(0),
                },
                Arg::Void => return Ok(0),
            };
            pattern.extend([rel.column(j), kind, value]);
        }
        if let Some(k) = request.project.iter().find(|k| **k >= rel.arity()) {
            return Err(format!("the projection names column {k} of `{}`", request.pred));
        }
        // The rows ascend by the first column: a constant there selects a range.
        let (row_start, rows) = match pattern.get(1) {
            Some(&CONST) => {
                let c = pattern[2];
                let first = store.first(&self.device, rel)?;
                let low = first.partition_point(|x| *x < c);
                let high = first.partition_point(|x| *x <= c);
                (low, high - low)
            }
            _ => (0, rel.rows),
        };
        if rows == 0 {
            return Ok(0);
        }
        // Indices into the plan are fixed when the heads are complete: they are stored
        // relative to the body here.
        let pattern_at = body.len();
        body.extend(pattern);
        let projection_at = body.len();
        body.extend(request.project.iter().map(|k| rel.column(*k)));
        heads.extend([
            pairs as u32,
            row_start as u32,
            rows as u32,
            pattern_at as u32,
            rel.arity() as u32,
            projection_at as u32,
            request.project.len() as u32,
        ]);
        Ok(rows)
    }

    /// The rows that the plan of `data` finds, projected to `width` columns behind the number of
    /// their request: distinct, ascending, and how many.
    fn found(
        &self,
        store: &Store<D::Buffer>,
        data: &[u32],
        pairs: usize,
        order: Order,
        width: usize,
    ) -> Result<(Vec<u32>, usize), String> {
        let d = &self.device;
        let plan = d.upload(data)?;
        let flags = d.matches(&store.buffer, &plan, pairs)?;
        let (positions, found) = d.scan(&flags, pairs)?;
        if found == 0 {
            return Ok((Vec::new(), 0));
        }
        let matching = d.compact(&flags, &positions, pairs, found)?;
        drop((flags, positions));
        let rows = d.project(&store.buffer, &plan, &matching, found, width)?;
        drop(matching);
        self.each_once(rows, found, order, 1 + width)
    }

    /// The rows of a table of the device, each once and ascending, and how many.
    fn each_once(
        &self,
        rows: D::Buffer,
        n: usize,
        order: Order,
        cols: usize,
    ) -> Result<(Vec<u32>, usize), String> {
        let d = &self.device;
        let sorted = if order == Order::Any {
            let order = d.sort(&rows, n, cols)?;
            d.gather(&rows, n, cols, &order, n)?
        } else {
            rows
        };
        let (result, distinct) = if order == Order::Distinct {
            (sorted, n)
        } else {
            let first = d.unique(&sorted, n, cols)?;
            let (positions, distinct) = d.scan(&first, n)?;
            let kept = d.compact(&first, &positions, n, distinct)?;
            (d.gather(&sorted, n, cols, &kept, distinct)?, distinct)
        };
        let data = d.download(&result, cols * distinct)?;
        if data.len() != cols * distinct {
            return Err(format!(
                "the device returned {} elements for {distinct} rows of {cols} columns",
                data.len()
            ));
        }
        Ok((data, distinct))
    }

    /// As [`ColumnEngine::found`], for a plan with one request that looks at more than `max_pairs` rows:
    /// it looks at so many of them at a time.
    fn found_in_pieces(
        &self,
        store: &Store<D::Buffer>,
        plan: &Plan,
        width: usize,
    ) -> Result<(Vec<u32>, usize), String> {
        let mut pieces: Vec<(Vec<u32>, usize)> = Vec::new();
        let mut data = plan.data.clone();
        for start in (0..plan.pairs).step_by(self.max_pairs) {
            let rows = self.max_pairs.min(plan.pairs - start);
            // The first row and the number of rows in the head of the request.
            data[1 + 1] = plan.data[1 + 1] + start as u32;
            data[1 + 2] = rows as u32;
            let piece = self.found(store, &data, rows, plan.order, width)?;
            if piece.1 > 0 {
                pieces.push(piece);
            }
        }
        if pieces.len() < 2 {
            return Ok(pieces.pop().unwrap_or_default());
        }
        let cols = 1 + width;
        let row = |(data, n): &(Vec<u32>, usize), i: usize| -> Vec<u32> {
            (0..cols).map(|w| data[w * n + i]).collect()
        };
        // If the projection begins with the first columns the pieces ascend, and only the last row of
        // one may be the first of the next.
        let mut skipped = vec![0];
        for (before, after) in pieces.iter().zip(&pieces[1..]) {
            match row(before, before.1 - 1).cmp(&row(after, 0)) {
                std::cmp::Ordering::Less => skipped.push(0),
                std::cmp::Ordering::Equal => skipped.push(1),
                std::cmp::Ordering::Greater => break,
            }
        }
        let ascend = skipped.len() == pieces.len();
        if !ascend {
            skipped = vec![0; pieces.len()];
        }
        let pieces = || pieces.iter().zip(&skipped);
        let n = pieces().map(|((_, n), skip)| n - skip).sum();
        let columns: Vec<&[u32]> = (0..cols)
            .flat_map(|w| pieces().map(move |((data, n), skip)| &data[w * n + skip..(w + 1) * n]))
            .collect();
        if ascend {
            return Ok((one_after_the_other(&columns), n));
        }
        if (cols * n) as u64 >= u64::from(NONE) {
            return Err("the rows found do not fit in one buffer".into());
        }
        self.each_once(self.device.upload_columns(&columns)?, n, Order::Any, cols)
    }

    /// Evaluates one plan and writes the answers of its requests.
    fn run(&self, store: &Store<D::Buffer>, plan: &Plan, answers: &mut [Answer]) -> Result<(), String> {
        let (sent, width) = (&plan.sent, plan.width());
        let (data, distinct) = if plan.pairs > self.max_pairs && sent.len() == 1 {
            self.found_in_pieces(store, plan, width)?
        } else {
            self.found(store, &plan.data, plan.pairs, plan.order, width)?
        };
        // The rows arrive sorted by request and then by their columns, which is the
        // canonical order of the projected tuples.
        let table = Arc::new(data);
        let mut from = 0;
        for of_one in table[..distinct].chunk_by(|a, b| a == b) {
            let Some(s) = sent.get(of_one[0] as usize) else {
                return Err(format!(
                    "the device returned a row for request {}, which was not sent",
                    of_one[0]
                ));
            };
            if !answers[s.slot].is_empty() {
                return Err("the device returned rows that do not ascend".into());
            }
            let codes = Codes {
                table: table.clone(),
                stride: distinct,
                from,
                rows: of_one.len(),
                kinds: s.kinds.clone(),
                coding: store.coding.clone(),
            };
            answers[s.slot] = Answer::of_codes(codes).map_err(|wrong| match wrong {
                Wrong::NoCode(code) => format!("the device returned {code}, which is no code"),
                Wrong::Order => "the device returned rows that do not ascend".into(),
            })?;
            from += of_one.len();
        }
        Ok(())
    }
}

/// The plan of the heads and the body collected so far.
fn assemble(heads: &[u32], body: &[u32]) -> Vec<u32> {
    let requests = heads.len() / HEAD;
    let offset = (1 + heads.len()) as u32;
    let mut plan = Vec::with_capacity(1 + heads.len() + body.len());
    plan.push(requests as u32);
    for head in heads.chunks(HEAD) {
        plan.extend([head[0], head[1], head[2], head[3] + offset, head[4], head[5] + offset, head[6]]);
    }
    plan.extend(body);
    plan
}

impl<D: Device> Engine for ColumnEngine<D> {
    fn device(&self) -> &str {
        self.device.name()
    }

    fn evaluate(&self, batch: &[Request]) -> Result<Vec<Answer>, String> {
        let _resting = Resting(&self.device);
        let mut answers = vec![Answer::default(); batch.len()];
        // The requests by the store they read: the extensions computed at load, or an
        // instance, each request renumbered to the instance's own columns.
        let mut at_load = Vec::new();
        let mut at_instances: BTreeMap<Instance, Vec<(usize, Request)>> = BTreeMap::new();
        for (slot, request) in batch.iter().enumerate() {
            let known = self.load.relations.contains_key(&request.pred);
            match instance_of(request, known, self.instances.as_ref())? {
                None => at_load.push((slot, request)),
                // Whatever the instance is.
                Some((_, at)) if at.is_void() => {}
                Some((vs, at)) => {
                    at_instances.entry((request.pred.clone(), vs)).or_default().push((slot, at))
                }
            }
        }
        for plan in self.plans_on(&self.load, &at_load)? {
            self.run(&self.load, &plan, &mut answers)?;
        }
        if !at_instances.is_empty() {
            self.followers.tick();
        }
        for (inst, requests) in &at_instances {
            let found = if self.is_there(inst, requests) { None } else { self.followed(inst, requests) };
            if let Some(found) = found {
                requests.iter().zip(found).for_each(|((slot, _), answer)| answers[*slot] = answer);
                continue;
            }
            let requests = requests.iter().map(|(slot, r)| (*slot, r)).collect();
            let stores = self.stores(inst, requests);
            if stores.is_err() {
                // What the device does not take, the CPU computes from terms.
                self.followers.computed(inst, Cost::on_the_cpu());
            }
            for (store, requests) in stores? {
                for plan in self.plans_on(&store, &requests)? {
                    self.run(&store, &plan, &mut answers)?;
                }
            }
        }
        Ok(answers)
    }

    /// The rows that the requests look at, those of a range if the first argument is a
    /// constant; of them, each further condition is expected to leave one in as many as there
    /// are constants.
    fn work(&self, batch: &[Request]) -> Option<Work> {
        if !batch.iter().all(|request| self.load.relations.contains_key(&request.pred)) {
            return None;
        }
        let mut work = Work::default();
        for plan in self.plans(batch).ok()? {
            for (head, sent) in plan.data[1..].chunks(HEAD).zip(&plan.sent) {
                let looked_at = head[2] as usize;
                let further = batch[sent.slot].args.iter().enumerate().skip(1);
                let conditions = further.filter(|(j, arg)| !matches!(arg, Arg::Var(k) if k == j)).count();
                let rows = (0..conditions).fold(looked_at, |rows, _| rows / self.dictionary().len()).max(1);
                work.rows += rows;
                work.looked_at += looked_at - rows;
            }
        }
        Some(work)
    }

    fn instances_computed(&self) -> Computed {
        ColumnEngine::instances_computed(self)
    }

    fn spare(&self) {
        self.followers.clear();
    }
}
