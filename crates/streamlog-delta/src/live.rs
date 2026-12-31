//! Relations that follow their facts: when some rows of the tables come or go, what the rules derive from the tables is
//! corrected, not computed anew.
//!
//! Knowledge that changes is a set value, and mostly the next set differs from the one before in a few elements. [`Live`] holds the least model
//! of the rules for the tables as they are, and [`Live::change`] brings it to the next ones, by work that goes with what changes.
//! Everything happens on the host, one row after the other: for a few rows that is quicker than any device.
//!
//! **Without recursion** a row counts its derivations: one for every rule and every choice of rows for its atoms. A row that comes
//! or goes is put into each atom that reads its relation, the other atoms are looked up, and the heads get one derivation more or
//! less. The changes are taken one after the other, so that a rule with several atoms on one relation counts nothing twice: the atoms before the one
//! at hand do not take the row itself. A row that is there for a negated atom takes derivations away, and gives them when it goes. An
//! aggregate has a value for each group; if it changes, the rows with the old value go and those with the new one come.
//!
//! **With recursion** a count says nothing: rows may derive each other in a circle. If a derivation of a row is lost, the row goes for the
//! time being, unless a rule without recursion still derives it, and with it everything that was derived from it, directly or not.
//! Then each of them that the rows that are left still derive comes back, and with it what follows from it (*delete and
//! rederive*: Gupta, Mumick and Subrahmanian, 1993). What comes in is followed as in any evaluation.
//!
//! Counting is theirs too. Which of the known algorithms to take, and where each is weak, we have from Motik, Nenov, Piro and Horrocks,
//! *Maintenance of Datalog Materialisations Revisited* (2019); `docs/credits.md` has the references.
//!
//! **Closures.** A recursion over two columns that keeps one of them, and whose steps do not read it, has a form of its own ([`crate::walk`]): for
//! each value of that column it holds what is reached from there, and only the values are searched again that lose something.
//!
//! The relations are taken in the order in which they depend on each other, so all that a rule reads is up to date when its
//! head's turn comes. While the changes of one relation are told to its readers, it changes row by row for them.
//!
//! A change may touch more than it is worth. [`Live::change`] stops at a limit on its steps, and is of no use then: the caller computes
//! anew.

use crate::columnar::Dictionary;
use crate::datalog::{Atom, Rule, Rules, Slot, components, computed_of, holds, test_of};
use crate::device::{COUNT, GREATEST, LEAST, SUM};
use crate::indexed::Relation;
use crate::request::{Answer, Arg, Request, Template};
use crate::restrict::edges;
use crate::walk::{Changes, Nodes, Walk};
use std::cell::{Cell, RefCell};
use std::cmp::Ordering;
use std::collections::btree_map::Entry;
use std::collections::{BTreeMap, BTreeSet, HashMap};
use std::sync::Arc;
use streamlog_core::hash::Seed;
use streamlog_core::{Builtin, Completions, Elems, Integer, Symbol, Term, WeakElems, canon_cmp, changed};

/// A variable that has no value yet; also no constant's number.
const NONE: u32 = u32::MAX;

/// The constants, numbered as they come.
#[derive(Default)]
struct Constants {
    numbers: HashMap<Term, u32, Seed>,
    terms: Vec<Term>,
    /// The numbers in the canonical order of their constants, and the place of each there, as far as [`Constants::rank`] has brought them.
    order: Vec<u32>,
    ranks: Vec<u32>,
    /// The constants in that order, for answers with many rows.
    dictionary: Option<Arc<Dictionary>>,
}

impl Constants {
    fn number(&mut self, c: &Term) -> u32 {
        if let Some(number) = self.numbers.get(c) {
            return *number;
        }
        let number = self.terms.len() as u32;
        self.terms.push(c.clone());
        self.numbers.insert(c.clone(), number);
        number
    }

    /// Finds the places of the constants that came since the last time.
    fn rank(&mut self) {
        let known = self.order.len();
        if known == self.terms.len() {
            return;
        }
        self.dictionary = None;
        let terms = &self.terms;
        let cmp = |a: &u32, b: &u32| canon_cmp(&terms[*a as usize], &terms[*b as usize]);
        let new = known as u32..terms.len() as u32;
        if new.len() * 8 > known {
            self.order.extend(new);
            self.order.sort_by(cmp);
        } else {
            for number in new {
                let at = self.order.partition_point(|other| cmp(other, &number) == Ordering::Less);
                self.order.insert(at, number);
            }
        }
        self.ranks.resize(self.terms.len(), 0);
        self.order.iter().zip(0..).for_each(|(number, rank)| self.ranks[*number as usize] = rank);
    }
}

#[derive(Clone, Copy, Debug)]
enum Value {
    Var(usize),
    Is(u32),
}

impl Value {
    fn of(self, values: &[u32]) -> u32 {
        match self {
            Value::Var(v) => values[v],
            Value::Is(c) => c,
        }
    }
}

/// An atom of a body; predicates are numbers here.
enum Part {
    Reads { pred: usize, args: Vec<Value>, negated: bool },
    Aggregate(Aggregate),
    Test { op: u32, args: [Value; 2] },
    Compute { op: &'static Builtin, args: [Value; 2], out: Value },
}

/// `result = op{tuple | pred(args)}`.
struct Aggregate {
    pred: usize,
    args: Vec<Value>,
    op: u32,
    result: Value,
    /// The variables of the group, ascending, and the columns that have them; the column of the first component of the tuple.
    group: Vec<usize>,
    columns: Vec<usize>,
    value: usize,
    /// For the least and the greatest: the index of `pred` by the columns of the group.
    index: usize,
    /// For a count and a sum: the rows of each group that has some, and their sum.
    kept: RefCell<Kept>,
}

/// By the group: how many rows it has, and their sum.
type Kept = HashMap<Box<[u32]>, (i64, Integer), Seed>;

struct Body {
    head: usize,
    slots: Vec<Value>,
    parts: Vec<Part>,
    variables: usize,
}

/// What is done with a row that is put into an atom: which columns give variables their values, and which have to have a value.
#[derive(Default)]
struct Taken {
    gives: Vec<(usize, usize)>,
    same: Vec<(usize, Value)>,
}

impl Taken {
    /// For the arguments of an atom but for the columns `known`, and those variables that are bound already.
    fn of(args: &[Value], known: &[usize], bound: &mut BTreeSet<usize>) -> Taken {
        let mut taken = Taken::default();
        for (j, arg) in args.iter().enumerate().filter(|(j, _)| !known.contains(j)) {
            match arg {
                Value::Var(v) if bound.insert(*v) => taken.gives.push((j, *v)),
                _ => taken.same.push((j, *arg)),
            }
        }
        taken
    }

    /// Whether the row fits; the variables have their values then.
    fn by(&self, row: &[u32], values: &mut [u32]) -> bool {
        self.gives.iter().for_each(|(j, v)| values[*v] = row[*j]);
        self.same.iter().all(|(j, value)| value.of(values) == row[*j])
    }
}

/// What is done next in a body: with which atom, and for one on a relation, by which of its columns the rows are looked up.
struct Step {
    part: usize,
    index: usize,
    columns: Vec<usize>,
    key: Vec<Value>,
    taken: Taken,
    /// The result of a computation or an aggregate is compared: something before has given it.
    compared: bool,
}

/// A way through a body from some variables that have values on.
type Way = Vec<Step>;

/// An atom that reads a relation, and the ways from there: which of them looks at the fewest rows depends on the relations, and is found out
/// before each turn.
struct Reader {
    rule: usize,
    part: usize,
    negated: bool,
    taken: Taken,
    ways: Vec<Way>,
    best: Cell<usize>,
}

impl Reader {
    fn way(&self) -> &[Step] {
        &self.ways[self.best.get()]
    }
}

/// The rules of a predicate that recurs from their heads on, those without recursion first, and how many these are.
#[derive(Default)]
struct Rederive {
    ways: Vec<(usize, Taken, Way)>,
    plain: usize,
}

/// The row that comes or goes, and at which atom of the rule it is put.
#[derive(Clone, Copy)]
struct Event<'a> {
    part: usize,
    pred: usize,
    row: &'a [u32],
    negated: bool,
}

/// The values of the variables of a rule, or of a key; a few need no memory of their own.
struct Values([u32; 12], Vec<u32>);

impl Values {
    fn for_body(body: &Body) -> Values {
        Values([NONE; 12], if body.variables > 12 { vec![NONE; body.variables] } else { Vec::new() })
    }

    fn as_mut(&mut self, body: &Body) -> &mut [u32] {
        if body.variables > 12 { &mut self.1 } else { &mut self.0 }
    }
}

/// The values of some columns; up to eight need no memory of their own.
struct Key([u32; 8], Vec<u32>);

impl FromIterator<u32> for Key {
    fn from_iter<I: IntoIterator<Item = u32>>(values: I) -> Key {
        let mut key = Key([NONE; 8], Vec::new());
        for (i, x) in values.into_iter().enumerate() {
            match key.0.get_mut(i) {
                Some(place) => *place = x,
                None => {
                    if key.1.is_empty() {
                        key.1.extend(key.0);
                    }
                    key.1.push(x);
                }
            }
        }
        key
    }
}

impl std::ops::Deref for Key {
    type Target = [u32];
    fn deref(&self) -> &[u32] {
        if self.1.is_empty() { &self.0 } else { &self.1 }
    }
}

/// The change took more steps than it may.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Exceeded;

type Res<T> = Result<T, Exceeded>;

/// A recursion of the form of [`Walk`], and where its rows come from: from which relations, and from which of their columns the key and the node, or
/// the two ends of a step.
struct Form {
    /// The column of the key, 0 or 1.
    kept: usize,
    bases: Vec<(Symbol, [usize; 2])>,
    steps: Vec<(Symbol, [usize; 2])>,
}

/// Such a recursion.
struct Walked {
    pred: usize,
    walk: Walk,
    kept: usize,
    /// Whether its readers are to see it change row by row: a rule has several atoms on it, or looks up what was there before.
    several: bool,
    /// Its readers, if each can be told of all rows of a key at once.
    by_key: Option<Vec<ByKey>>,
}

/// A rule with one atom on a walk, and the ways through it once the key is known, each beginning with another atom.
struct ByKey {
    rule: usize,
    /// What stands for the key in the atom.
    key: Value,
    ways: Vec<Way>,
}

/// A relation that a walk is fed with.
struct Feed {
    walk: usize,
    base: bool,
    columns: [usize; 2],
}

/// Whose turn it is.
#[derive(Clone)]
enum Turn {
    /// A table, or a predicate that does not recur.
    Counts(usize),
    Recurs(Vec<usize>),
    Walks(usize),
}

/// Rows of one length, one behind the other, each with a sign: whether it comes or goes.
#[derive(Default)]
struct Rows {
    cells: Vec<u32>,
    signs: Vec<i32>,
}

impl Rows {
    fn push(&mut self, sign: i32, row: impl IntoIterator<Item = u32>) {
        self.cells.extend(row);
        self.signs.push(sign);
    }

    fn len(&self) -> usize {
        self.signs.len()
    }

    fn row(&self, i: usize) -> &[u32] {
        let arity = self.cells.len() / self.signs.len();
        &self.cells[i * arity..][..arity]
    }

    fn iter(&self) -> impl Iterator<Item = (i32, &[u32])> {
        (0..self.len()).map(|i| (self.signs[i], self.row(i)))
    }
}

/// An answer with many rows. The next one mostly differs from it in a few, whether it is to the same question or to one like it.
struct Last {
    pred: usize,
    /// The columns that have constants, and these.
    columns: Vec<usize>,
    key: Vec<u32>,
    template: Arc<Template>,
    seen: Seen,
    /// What the template makes of the rows, as a set of its own, whose pieces those that were given have too; and the one given last.
    set: Elems,
    given: WeakElems,
}

/// How the next answer is told from the last one.
enum Seen {
    /// By the constants in its only column.
    Nodes(Nodes),
    /// By what has come into the relation since, and what has gone: every row of it with these constants is a row of the answer.
    Since(Rows),
}

impl Last {
    /// Takes the terms out of the set and puts others in.
    fn change(&mut self, gone: Elems, come: Elems) {
        if !gone.is_empty() || !come.is_empty() {
            self.set = changed(std::mem::take(&mut self.set), gone, come);
            self.given = WeakElems::default();
        }
    }

    /// Whether what comes into this relation and goes is to be told.
    fn listens(&self, pred: usize) -> bool {
        self.pred == pred && matches!(self.seen, Seen::Since(_))
    }

    /// The set to be given: the same as last time if nothing has changed, and somebody still has that.
    fn give(&mut self) -> Elems {
        self.given.upgrade().unwrap_or_else(|| {
            let set = self.set.apart();
            self.given = set.downgrade();
            set
        })
    }
}

/// So many answers are held, each with at least so many rows.
const LASTS: usize = 8;
const LARGE: usize = if cfg!(small_pieces) { 4 } else { 256 };

/// An answer that differs from the one before in more than such a part of its rows is made anew.
const PART: usize = if cfg!(small_pieces) { 2 } else { 16 };

/// The least model of some rules, for tables that change.
pub struct Live {
    constants: RefCell<Constants>,
    preds: BTreeMap<Symbol, usize>,
    relations: Vec<Relation>,
    rules: Vec<Body>,
    order: Vec<Turn>,
    walks: Vec<Walked>,
    /// By the predicate: its walk, if it is one, and the walks that it feeds.
    walk_of: Vec<Option<usize>>,
    feeds: Vec<Vec<Feed>>,
    /// By the predicate: who reads it outside its component, and inside.
    readers: Vec<Vec<Reader>>,
    inside: Vec<Vec<Reader>>,
    /// By the predicate: the aggregates over it, and the way of the rule from its group on.
    aggregates: Vec<Vec<Reader>>,
    /// By the predicate, if it recurs.
    rederive: Vec<Rederive>,
    /// What was derived or lost and has not had its turn.
    pending: Vec<Rows>,
    /// The last large answers, the one given last first.
    lasts: Vec<Last>,
    steps: Cell<u64>,
    limit: u64,
}

fn index_by(walk_of: &[Option<usize>], relations: &mut [Relation], pred: usize, columns: &[usize]) -> usize {
    if walk_of[pred].is_some() { 0 } else { relations[pred].index(columns) }
}

/// The predicates of the rules that are held as closures.
pub(crate) fn closures(rules: &Rules) -> BTreeSet<Symbol> {
    walked(rules).1.into_keys().collect()
}

/// The recursions that have the form of [`Walk`], and the other rules: with some for the steps and beginnings that take more than one atom.
fn walked(rules: &Rules) -> (Rules, BTreeMap<Symbol, Form>) {
    let mut out = Rules { rules: Vec::new(), ..rules.clone() };
    let mut forms = BTreeMap::new();
    let derived: Vec<Symbol> = rules.derived().cloned().collect();
    let mut of: BTreeMap<&Symbol, Vec<&Rule>> = BTreeMap::new();
    rules.rules.iter().for_each(|rule| of.entry(&rule.head.pred).or_default().push(rule));
    for component in components(&derived, edges(&rules.rules)) {
        let own = component.preds.iter().filter_map(|p| of.get(p)).flatten();
        let [p] = &component.preds[..] else {
            out.rules.extend(own.map(|rule| (*rule).clone()));
            continue;
        };
        let own: Vec<&Rule> = own.copied().collect();
        match form(rules, p, &own) {
            Some((form, helpers)) => {
                for rule in helpers {
                    out.arity.insert(rule.head.pred.clone(), 2);
                    out.rules.push(rule);
                }
                forms.insert(p.clone(), form);
            }
            None => out.rules.extend(own.into_iter().cloned()),
        }
    }
    (out, forms)
}

fn form(rules: &Rules, p: &Symbol, own: &[&Rule]) -> Option<(Form, Vec<Rule>)> {
    if rules.arity[p] != 2 {
        return None;
    }
    let pair = |atom: &Atom| match atom.args[..] {
        [Slot::Var(a), Slot::Var(b)] if a != b => Some([a, b]),
        _ => None,
    };
    let recursive = |rule: &&&Rule| rule.body.iter().any(|atom| atom.pred == *p);
    let mut helpers: Vec<Rule> = Vec::new();
    // Where the pairs of two variables come from: from an atom that has no more, or from a rule for them.
    let source = |helpers: &mut Vec<Rule>,
                  mark: &str,
                  [first, second]: [usize; 2],
                  body: &[Atom]|
     -> Option<(Symbol, [usize; 2])> {
        if let [atom] = body {
            let plain = !atom.negated && atom.aggregate.is_none() && rules.arity.contains_key(&atom.pred);
            if let Some(found) = pair(atom).filter(|_| plain) {
                let column = |v: usize| found.iter().position(|w| *w == v);
                return Some((atom.pred.clone(), [column(first)?, column(second)?]));
            }
        }
        let pred = Symbol::new(&format!("{p}{mark}"));
        let head = Atom::new(&pred, vec![Slot::Var(first), Slot::Var(second)]);
        helpers.push(Rule { head, body: body.to_vec() });
        Some((pred, [0, 1]))
    };
    // The column that all recursive rules keep, and read nowhere else.
    let step = |rule: &Rule, kept: usize| -> Option<([usize; 2], Vec<Atom>)> {
        let mut calls = (0..rule.body.len()).filter(|i| rule.body[*i].pred == *p);
        let (at, None) = (calls.next()?, calls.next()) else { return None };
        let call = &rule.body[at];
        let (to, from) = (pair(&rule.head)?, pair(call)?);
        let others: Vec<Atom> =
            rule.body.iter().enumerate().filter(|(i, _)| *i != at).map(|(_, atom)| atom.clone()).collect();
        let [x, y, z] = [to[kept], from[1 - kept], to[1 - kept]];
        let slots = others.iter().flat_map(|a| a.args.iter().chain(a.aggregate.iter().map(|g| &g.result)));
        let elsewhere = slots.filter(|s| **s == Slot::Var(x)).count() > 0;
        (from[kept] == x && y != z && !elsewhere && !call.negated && call.aggregate.is_none())
            .then_some(([y, z], others))
    };
    let kept = (0..2).find(|kept| own.iter().filter(recursive).all(|rule| step(rule, *kept).is_some()))?;
    let (mut bases, mut steps) = (Vec::new(), Vec::new());
    for rule in own {
        if recursive(&rule) {
            let ([y, z], others) = step(rule, kept)?;
            steps.push(source(&mut helpers, "~step", [y, z], &others)?);
        } else if let Some(pair) = pair(&rule.head) {
            bases.push(source(&mut helpers, "~base", [pair[kept], pair[1 - kept]], &rule.body)?);
        } else {
            // A constant in the head, or one variable twice.
            let pred = Symbol::new(&format!("{p}~base"));
            let mut head = Atom { pred: pred.clone(), ..rule.head.clone() };
            head.args.swap(0, kept);
            helpers.push(Rule { head, body: rule.body.clone() });
            bases.push((pred, [0, 1]));
        }
    }
    bases.sort();
    bases.dedup();
    steps.sort();
    steps.dedup();
    if steps.is_empty() {
        return None;
    }
    // The rules have to stand for themselves: an atom may have needed what the recursive one bound.
    let mut alone = Rules { arity: rules.arity.clone(), rules: helpers, ..Rules::default() };
    alone.arity.extend(["~step", "~base"].map(|mark| (Symbol::new(&format!("{p}{mark}")), 2)));
    alone.check().ok()?;
    Some((Form { kept, bases, steps }, alone.rules))
}

impl Live {
    /// The model of the rules for their tables, by so many steps at most; `None` if they read what another evaluation left, or have an
    /// aggregate beside another atom on the same relation.
    pub fn new(rules: &Rules, limit: u64) -> Option<Res<Live>> {
        if !rules.given.is_empty() || rules.check().is_err() {
            return None;
        }
        let (rules, forms) = walked(rules);
        let preds: BTreeMap<Symbol, usize> = rules.arity.keys().cloned().zip(0..).collect();
        let n = preds.len();
        let lists = || (0..n).map(|_| Vec::new()).collect::<Vec<Vec<Reader>>>();
        let mut live = Live {
            constants: RefCell::default(),
            relations: rules.arity.values().map(|arity| Relation::new(*arity)).collect(),
            rules: Vec::new(),
            order: Vec::new(),
            walks: Vec::new(),
            walk_of: vec![None; n],
            feeds: (0..n).map(|_| Vec::new()).collect(),
            readers: lists(),
            inside: lists(),
            aggregates: lists(),
            rederive: (0..n).map(|_| Default::default()).collect(),
            pending: (0..n).map(|_| Rows::default()).collect(),
            lasts: Vec::new(),
            steps: Cell::new(0),
            limit,
            preds,
        };

        // The turns: the tables, then each component after those that it reads.
        live.order.extend(rules.tables.keys().map(|p| Turn::Counts(live.preds[p])));
        let fed =
            forms.iter().flat_map(|(p, form)| form.bases.iter().chain(&form.steps).map(move |(q, _)| (p, q)));
        let derived: Vec<Symbol> = rules.derived().cloned().collect();
        let mut component = vec![usize::MAX; n];
        for found in components(&derived, edges(&rules.rules).chain(fed)) {
            let own: Vec<usize> = found.preds.iter().map(|p| live.preds[p]).collect();
            own.iter().for_each(|p| component[*p] = live.order.len());
            live.order.push(match (&own[..], forms.get(&found.preds[0])) {
                ([pred], Some(form)) => {
                    let walk = live.walks.len();
                    let sources =
                        form.bases.iter().map(|s| (s, true)).chain(form.steps.iter().map(|s| (s, false)));
                    for ((source, columns), base) in sources {
                        live.feeds[live.preds[source]].push(Feed { walk, base, columns: *columns });
                    }
                    live.walk_of[*pred] = Some(walk);
                    let walked = Walked {
                        pred: *pred,
                        walk: Walk::default(),
                        kept: form.kept,
                        several: false,
                        by_key: None,
                    };
                    live.walks.push(walked);
                    Turn::Walks(walk)
                }
                ([pred], None) => Turn::Counts(*pred),
                _ => Turn::Recurs(own),
            });
        }

        for rule in &rules.rules {
            let body = live.compiled(rule)?;
            // Within its component an atom is positive, or the rules are not stratified.
            for part in &body.parts {
                let (pred, positive) = match part {
                    Part::Reads { pred, negated, .. } => (*pred, !negated),
                    Part::Aggregate(aggregate) => (aggregate.pred, false),
                    _ => continue,
                };
                if component[pred] == component[body.head] {
                    if !positive {
                        return None;
                    }
                    if let Turn::Counts(pred) = live.order[component[pred]] {
                        live.order[component[pred]] = Turn::Recurs(vec![pred]);
                    }
                }
            }
            live.rules.push(body);
        }
        for walked in &mut live.walks {
            let on_it = |part: &&Part| matches!(part, Part::Reads { pred, .. } if *pred == walked.pred);
            // The least and the greatest value before a change are looked up too.
            let ordered = |part: &Part| matches!(part, Part::Aggregate(a) if a.pred == walked.pred && matches!(a.op, LEAST | GREATEST));
            walked.several = live
                .rules
                .iter()
                .any(|body| body.parts.iter().filter(on_it).count() > 1 || body.parts.iter().any(ordered));
        }
        for rule in 0..live.rules.len() {
            live.prepare(rule, &component)?;
        }
        for walk in 0..live.walks.len() {
            live.walks[walk].by_key = live.by_key(walk);
        }

        // What holds though there are no rows at all: `n = count{x | q(x)}`, `not q(c)`.
        for rule in 0..live.rules.len() {
            if live.rules[rule].parts.iter().any(|part| matches!(part, Part::Reads { negated: false, .. })) {
                continue;
            }
            let way = live.way(rule, None, &mut BTreeSet::new())?;
            let (body, mut heads) = (&live.rules[rule], Rows::default());
            let head = body.head;
            let found = live.go(body, &way, None, &mut vec![NONE; body.variables], &mut |values| {
                heads.push(1, body.slots.iter().map(|slot| slot.of(values)));
                true
            });
            if found.is_err() {
                return Some(Err(Exceeded));
            }
            heads.iter().for_each(|(sign, row)| live.pending[head].push(sign, row.iter().copied()));
        }
        for (p, rows) in &rules.tables {
            let pred = live.preds[p];
            rows.iter().for_each(|row| live.enter(pred, 1, &row));
        }
        Some(live.settle().map(|()| live))
    }

    /// Notes that a row of a table comes or goes.
    fn enter(&mut self, pred: usize, sign: i32, row: &[Term]) {
        let constants = self.constants.get_mut();
        self.pending[pred].push(sign, row.iter().map(|c| constants.number(c)));
    }

    fn compiled(&mut self, rule: &Rule) -> Option<Body> {
        let mut variables = 0;
        let mut value = |slot: &Slot| match slot {
            Slot::Var(v) => {
                variables = variables.max(v + 1);
                Value::Var(*v)
            }
            Slot::Const(c) => Value::Is(self.constants.borrow_mut().number(c)),
        };
        let mut parts = Vec::with_capacity(rule.body.len());
        for atom in &rule.body {
            let args: Vec<Value> = atom.args.iter().map(&mut value).collect();
            if let Some(op) = test_of(&atom.pred) {
                parts.push(Part::Test { op, args: args.try_into().ok()? });
            } else if computed_of(&atom.pred).is_some() {
                let [left, right, out] = args[..] else { return None };
                let op = streamlog_core::builtin(atom.pred.as_str())?;
                parts.push(Part::Compute { op, args: [left, right], out });
            } else if let Some(aggregate) = &atom.aggregate {
                let pred = self.preds[&atom.pred];
                let result = value(&aggregate.result);
                let free = |v: usize| !aggregate.tuple.contains(&v);
                let mut group: Vec<usize> = Vec::new();
                let mut columns = Vec::new();
                for (j, arg) in args.iter().enumerate() {
                    if let Value::Var(v) = arg {
                        if free(*v) && !group.contains(v) {
                            group.push(*v);
                            columns.push(j);
                        }
                    }
                }
                let first = aggregate.tuple.first();
                let value =
                    args.iter().position(|a| matches!((a, first), (Value::Var(v), Some(w)) if v == w));
                let ordered = matches!(aggregate.op, LEAST | GREATEST);
                let value = if aggregate.op == COUNT { 0 } else { value? };
                let index =
                    if ordered { index_by(&self.walk_of, &mut self.relations, pred, &columns) } else { 0 };
                parts.push(Part::Aggregate(Aggregate {
                    pred,
                    args,
                    op: aggregate.op,
                    result,
                    group,
                    columns,
                    value,
                    index,
                    kept: RefCell::default(),
                }));
            } else {
                parts.push(Part::Reads { pred: self.preds[&atom.pred], args, negated: atom.negated });
            }
        }
        let slots = rule.head.args.iter().map(&mut value).collect();
        let reads = |p: usize| {
            let of = |part: &&Part| match part {
                Part::Reads { pred, .. } => *pred == p,
                Part::Aggregate(aggregate) => aggregate.pred == p,
                _ => false,
            };
            parts.iter().filter(of).count()
        };
        if parts.iter().any(|part| matches!(part, Part::Aggregate(a) if reads(a.pred) > 1)) {
            return None;
        }
        Some(Body { head: self.preds[&rule.head.pred], slots, parts, variables })
    }

    /// The ways through the rule: from each of its atoms on a relation, and from its head if that recurs.
    fn prepare(&mut self, rule: usize, component: &[usize]) -> Option<()> {
        let of = |value: &Value| if let Value::Var(v) = value { Some(*v) } else { None };
        let head = self.rules[rule].head;
        for part in 0..self.rules[rule].parts.len() {
            let mut bound = BTreeSet::new();
            let (pred, negated, taken, aggregate) = match &self.rules[rule].parts[part] {
                Part::Reads { pred, args, negated } => {
                    (*pred, *negated, Taken::of(args, &[], &mut bound), false)
                }
                // Its group and its result are given.
                Part::Aggregate(a) => {
                    bound.extend(a.group.iter().copied().chain(of(&a.result)));
                    (a.pred, false, Taken::default(), true)
                }
                _ => continue,
            };
            let mut ways = vec![self.way(rule, Some(part), &mut bound.clone())?];
            // The others begin with an atom that is not the first one by the number of known columns.
            let begins = ways[0].iter().map(|step| step.part);
            let positive =
                |i: &usize| matches!(self.rules[rule].parts[*i], Part::Reads { negated: false, .. });
            let others: Vec<usize> = begins.filter(positive).skip(1).collect();
            for first in others {
                ways.push(self.way_by(rule, Some(part), &mut bound.clone(), Some(first))?);
            }
            let reader = Reader { rule, part, negated, taken, ways, best: Cell::new(0) };
            if aggregate {
                self.aggregates[pred].push(reader);
            } else if component[pred] == component[head] {
                self.inside[pred].push(reader);
            } else {
                self.readers[pred].push(reader);
            }
        }
        if matches!(self.order[component[head]], Turn::Recurs(_)) {
            let mut bound = BTreeSet::new();
            let taken = Taken::of(&self.rules[rule].slots, &[], &mut bound);
            let way = self.way(rule, None, &mut bound)?;
            let inside =
                |part: &Part| matches!(part, Part::Reads { pred, .. } if component[*pred] == component[head]);
            let recursive = self.rules[rule].parts.iter().any(inside);
            let Rederive { ways, plain } = &mut self.rederive[head];
            if recursive {
                ways.push((rule, taken, way));
            } else {
                ways.insert(*plain, (rule, taken, way));
                *plain += 1;
            }
        }
        Some(())
    }

    /// The ways through the readers of a walk from a key on. `None` if one of them has to hear of every row: an aggregate, another
    /// walk, a rule with several atoms on this one or with a negated one.
    fn by_key(&mut self, walk: usize) -> Option<Vec<ByKey>> {
        let Walked { pred, kept, several, .. } = self.walks[walk];
        if several || !self.aggregates[pred].is_empty() || !self.feeds[pred].is_empty() {
            return None;
        }
        let readers: Vec<(usize, usize)> = self.readers[pred].iter().map(|r| (r.rule, r.part)).collect();
        let by_key = readers.into_iter().map(|(rule, part)| {
            let Part::Reads { args, negated: false, .. } = &self.rules[rule].parts[part] else { return None };
            let key = args[kept];
            let begin: BTreeSet<usize> = if let Value::Var(v) = key { [v].into() } else { [].into() };
            let positive =
                |i: &usize| matches!(self.rules[rule].parts[*i], Part::Reads { negated: false, .. });
            let first: Vec<usize> = (0..self.rules[rule].parts.len()).filter(positive).collect();
            let ways =
                first.into_iter().map(|first| self.way_by(rule, None, &mut begin.clone(), Some(first)));
            Some(ByKey { rule, key, ways: ways.collect::<Option<_>>()? })
        });
        by_key.collect()
    }

    /// About how many rows the way through the body looks at; `of` is a walk and the key whose rows are concerned.
    fn looks_at(&self, body: &Body, way: &[Step], of: Option<(usize, u32)>) -> usize {
        let (mut sum, mut rows) = (0_usize, 1_usize);
        for Step { part, index, columns, .. } in way {
            let Part::Reads { pred, args, negated: false } = &body.parts[*part] else { continue };
            let finds = match self.walk_of[*pred].map(|walk| &self.walks[walk]) {
                _ if columns.len() == args.len() => 1,
                None => self.relations[*pred].found_by(*index),
                Some(Walked { walk, kept, .. }) if columns[..] == [*kept] => match of {
                    Some((this, key)) if this == *pred => walk.reached(key),
                    _ => walk.rows() / walk.keys().max(1),
                },
                Some(Walked { walk, .. }) => walk.rows(),
            };
            rows = rows.saturating_mul(finds.max(1));
            sum = sum.saturating_add(rows);
        }
        sum
    }

    /// Finds the best way of each of these readers as the relations are now.
    fn choose(&self, readers: &[Reader]) {
        for reader in readers.iter().filter(|reader| reader.ways.len() > 1) {
            let body = &self.rules[reader.rule];
            let looks_at = |i: &usize| self.looks_at(body, &reader.ways[*i], None);
            reader.best.set((0..reader.ways.len()).min_by_key(looks_at).unwrap_or(0));
        }
    }

    /// Tells the readers of a walk that all rows of a key come or go. Each rule begins where it finds the fewest rows.
    fn tell_key(&self, walk: usize, key: u32, sign: i32, pending: &mut [Rows]) -> Res<()> {
        let Walked { by_key, pred, .. } = &self.walks[walk];
        for ByKey { rule, key: of_key, ways } in by_key.iter().flatten() {
            let body = &self.rules[*rule];
            let mut values = Values::for_body(body);
            let values = values.as_mut(body);
            match of_key {
                Value::Var(v) => values[*v] = key,
                Value::Is(c) if *c != key => continue,
                Value::Is(_) => {}
            }
            if let Some(way) = ways.iter().min_by_key(|way| self.looks_at(body, way, Some((*pred, key)))) {
                self.go(body, way, None, values, &mut |values| {
                    pending[body.head].push(sign, body.slots.iter().map(|slot| slot.of(values)));
                    true
                })?;
            }
        }
        Ok(())
    }

    fn way(&mut self, rule: usize, from: Option<usize>, bound: &mut BTreeSet<usize>) -> Option<Way> {
        self.way_by(rule, from, bound, None)
    }

    /// An order for the other atoms of a body, once these variables have values: what only looks at them or computes from them as soon as it
    /// can, and of the atoms on relations next the one with the most columns known; but `first` before all of these.
    fn way_by(
        &mut self,
        rule: usize,
        from: Option<usize>,
        bound: &mut BTreeSet<usize>,
        mut first: Option<usize>,
    ) -> Option<Way> {
        let mut left: Vec<usize> = (0..self.rules[rule].parts.len()).filter(|i| Some(*i) != from).collect();
        let mut way = Vec::new();
        while !left.is_empty() {
            let known = |value: &Value, bound: &BTreeSet<usize>| match value {
                Value::Var(v) => bound.contains(v),
                Value::Is(_) => true,
            };
            let parts = &self.rules[rule].parts;
            let ready = |i: &usize| match &parts[*i] {
                Part::Reads { args, negated, .. } => *negated && args.iter().all(|a| known(a, bound)),
                Part::Aggregate(a) => a.group.iter().all(|v| bound.contains(v)),
                Part::Test { args, .. } | Part::Compute { args, .. } => args.iter().all(|a| known(a, bound)),
            };
            let next = left.iter().position(ready).or_else(|| {
                if let Some(first) = first.take() {
                    return left.iter().position(|i| *i == first);
                }
                let columns = |i: usize| match &parts[i] {
                    Part::Reads { args, negated: false, .. } => {
                        Some(args.iter().filter(|a| known(a, bound)).count())
                    }
                    _ => None,
                };
                let all = left.iter().enumerate().filter_map(|(at, i)| Some((columns(*i)?, at)));
                all.max_by_key(|(columns, at)| (*columns, usize::MAX - at)).map(|(_, at)| at)
            })?;
            let part = left.remove(next);
            let mut step = Step {
                part,
                index: 0,
                columns: Vec::new(),
                key: Vec::new(),
                taken: Taken::default(),
                compared: true,
            };
            match &parts[part] {
                Part::Reads { pred, args, .. } => {
                    let pred = *pred;
                    step.columns = (0..args.len()).filter(|j| known(&args[*j], bound)).collect();
                    step.key = step.columns.iter().map(|j| args[*j]).collect();
                    step.taken = Taken::of(args, &step.columns, bound);
                    step.index = self.index(pred, &step.columns);
                }
                Part::Aggregate(Aggregate { result: Value::Var(v), .. })
                | Part::Compute { out: Value::Var(v), .. } => step.compared = !bound.insert(*v),
                _ => {}
            }
            way.push(step);
        }
        Some(way)
    }

    /// The index of a relation by these columns; a walk needs none.
    fn index(&mut self, pred: usize, columns: &[usize]) -> usize {
        index_by(&self.walk_of, &mut self.relations, pred, columns)
    }

    /// Whether the relation has the row, as it is to be seen now.
    fn has(&self, pred: usize, row: &[u32]) -> bool {
        match self.walk_of[pred] {
            Some(walk) => {
                let Walked { walk, kept, .. } = &self.walks[walk];
                walk.contains(row[*kept], row[1 - kept])
            }
            None => self.relations[pred].find(row).is_some_and(|at| self.relations[pred].is_visible(at)),
        }
    }

    /// Gives `f` the rows of a relation that have these values in these columns, for which `index` is made, until it says no.
    fn each(
        &self,
        pred: usize,
        (index, columns): (usize, &[usize]),
        key: impl Fn(usize) -> u32,
        mut f: impl FnMut(&[u32]) -> Res<bool>,
    ) -> Res<bool> {
        let Some(walk) = self.walk_of[pred] else {
            let relation = &self.relations[pred];
            for at in relation.matching(index, key) {
                self.step()?;
                if !f(relation.row(at))? {
                    return Ok(false);
                }
            }
            return Ok(true);
        };
        let Walked { walk, kept, .. } = &self.walks[walk];
        let known = |column: usize| columns.iter().position(|j| *j == column).map(&key);
        let mut rows: Vec<[u32; 2]> = Vec::new();
        walk.each(known(*kept), known(1 - kept), &mut |key, node| {
            rows.push(if *kept == 0 { [key, node] } else { [node, key] });
        });
        for row in &rows {
            self.step()?;
            if !f(row)? {
                return Ok(false);
            }
        }
        Ok(true)
    }

    fn term(&self, number: u32) -> Term {
        self.constants.borrow().terms[number as usize].clone()
    }

    fn step(&self) -> Res<()> {
        self.charge(1)
    }

    fn charge(&self, steps: usize) -> Res<()> {
        self.steps.set(self.steps.get() + steps as u64);
        if self.steps.get() > self.limit { Err(Exceeded) } else { Ok(()) }
    }

    /// Goes the way from here on, and gives `found` the values of each solution, until it says no.
    fn go(
        &self,
        body: &Body,
        way: &[Step],
        event: Option<Event<'_>>,
        values: &mut [u32],
        found: &mut dyn FnMut(&[u32]) -> bool,
    ) -> Res<bool> {
        let Some((step, rest)) = way.split_first() else { return Ok(found(values)) };
        self.step()?;
        // Gives a variable its value, or compares it.
        let is = |value: &Value, x: u32, values: &mut [u32]| match value {
            Value::Var(v) if !step.compared => {
                values[*v] = x;
                true
            }
            known => known.of(values) == x,
        };
        let holds = match &body.parts[step.part] {
            Part::Test { op, args } => {
                let constants = self.constants.borrow();
                let [left, right] = args.map(|a| &constants.terms[a.of(values) as usize]);
                holds(*op, canon_cmp(left, right))
            }
            Part::Compute { op, args, out } => {
                let inputs = args.map(|a| self.term(a.of(values)));
                match op.complete(&inputs) {
                    Ok(Completions::One(result)) => {
                        let result = self.constants.borrow_mut().number(&result);
                        is(out, result, values)
                    }
                    _ => false,
                }
            }
            Part::Aggregate(a) => {
                let group: Vec<u32> = a.group.iter().map(|v| values[*v]).collect();
                self.aggregated(a, &group)?.is_some_and(|result| is(&a.result, result, values))
            }
            Part::Reads { pred, negated: true, .. } => {
                let row: Vec<u32> = step.key.iter().map(|value| value.of(values)).collect();
                match event {
                    // Of the atoms on the row itself the first one counts; a positive one and a negated one never hold together.
                    Some(event) if event.pred == *pred && event.row == row => {
                        event.negated && step.part > event.part
                    }
                    _ => !self.has(*pred, &row),
                }
            }
            Part::Reads { pred, .. } => {
                let itself =
                    event.filter(|event| event.pred == *pred && (event.negated || step.part < event.part));
                let key: Key = step.key.iter().map(|value| value.of(values)).collect();
                return self.each(
                    *pred,
                    (step.index, &step.columns),
                    |i| key[i],
                    |row| {
                        if itself.is_some_and(|event| event.row == row) || !step.taken.by(row, values) {
                            return Ok(true);
                        }
                        self.go(body, rest, event, values, found)
                    },
                );
            }
        };
        if holds { self.go(body, rest, event, values, found) } else { Ok(true) }
    }

    /// Adds the heads that the rule derives with the row at one of its atoms to `heads`, each once for every solution.
    fn derive(&self, reader: &Reader, row: &[u32], once: bool, sign: i32, heads: &mut Rows) -> Res<()> {
        let body = &self.rules[reader.rule];
        let mut values = Values::for_body(body);
        let values = values.as_mut(body);
        self.step()?;
        if reader.taken.by(row, values) {
            let Part::Reads { pred, .. } = &body.parts[reader.part] else { return Ok(()) };
            // A recursion does not count, so it does not matter to it which of several atoms took the row.
            let event = Event { part: reader.part, pred: *pred, row, negated: reader.negated };
            self.go(body, reader.way(), once.then_some(event), values, &mut |values| {
                heads.push(sign, body.slots.iter().map(|slot| slot.of(values)));
                true
            })?;
        }
        Ok(())
    }

    /// The value of the aggregate for a group; `None` if there is none.
    fn aggregated(&self, a: &Aggregate, group: &[u32]) -> Res<Option<u32>> {
        let result = match a.op {
            COUNT => Term::Int(self.kept(a, group).0.into()),
            SUM => Term::Int(self.kept(a, group).1),
            op => {
                let mut best: Option<Term> = None;
                self.each(
                    a.pred,
                    (a.index, &a.columns),
                    |i| group[i],
                    |row| {
                        if Self::alike(&a.args, row) {
                            let term = self.term(row[a.value]);
                            let wanted = if op == LEAST { Ordering::Less } else { Ordering::Greater };
                            if best.as_ref().is_none_or(|best| canon_cmp(&term, best) == wanted) {
                                best = Some(term);
                            }
                        }
                        Ok(true)
                    },
                )?;
                match best {
                    Some(best) => best,
                    None => return Ok(None),
                }
            }
        };
        Ok(Some(self.constants.borrow_mut().number(&result)))
    }

    fn kept(&self, a: &Aggregate, group: &[u32]) -> (i64, Integer) {
        a.kept.borrow().get(group).cloned().unwrap_or((0, Integer::from(0)))
    }

    /// Whether a row fits the arguments of an atom by itself: its constants, and variables that stand in several columns.
    fn alike(args: &[Value], row: &[u32]) -> bool {
        args.iter().enumerate().all(|(j, arg)| match arg {
            Value::Is(c) => *c == row[j],
            Value::Var(v) => {
                let first = args.iter().position(|a| matches!(a, Value::Var(w) if w == v));
                first.is_none_or(|first| row[first] == row[j])
            }
        })
    }

    /// Whether one of these rules derives the row from what is there.
    fn derivable(&self, pred: usize, row: &[u32], plain: bool) -> Res<bool> {
        let rules = &self.rederive[pred];
        for (rule, taken, way) in &rules.ways[..if plain { rules.plain } else { rules.ways.len() }] {
            let body = &self.rules[*rule];
            let mut values = Values::for_body(body);
            let values = values.as_mut(body);
            self.step()?;
            if taken.by(row, values) && !self.go(body, way, None, values, &mut |_| false)? {
                return Ok(true);
            }
        }
        Ok(false)
    }

    /// Takes rows out of tables and puts others in, and brings everything that is derived up to date, by at most so many steps. Every row that goes is
    /// there, and none that comes. After an error the relations are of no use any more.
    pub fn change(&mut self, changes: &[Change], limit: u64) -> Res<()> {
        self.steps.set(0);
        self.limit = limit;
        for Change { table, gone, come } in changes {
            if let Some(pred) = self.preds.get(table).copied() {
                gone.iter().for_each(|row| self.enter(pred, -1, row));
                come.iter().for_each(|row| self.enter(pred, 1, row));
            }
        }
        self.settle()
    }

    /// Gives every relation its turn.
    fn settle(&mut self) -> Res<()> {
        for turn in 0..self.order.len() {
            match &self.order[turn] {
                Turn::Counts(pred) if self.pending[*pred].len() > 0 => self.count(*pred)?,
                Turn::Recurs(preds) if preds.iter().any(|p| self.pending[*p].len() > 0) => {
                    self.recur(&preds.clone())?;
                }
                Turn::Walks(walk) if self.walks[*walk].walk.is_pending() => self.walk(*walk)?,
                _ => {}
            }
        }
        Ok(())
    }

    /// The turn of a walk.
    fn walk(&mut self, walk: usize) -> Res<()> {
        let bound = self.constants.borrow().terms.len();
        let number = walk;
        let Walked { pred, walk, kept, by_key, .. } = &mut self.walks[walk];
        let (pred, kept) = (*pred, *kept);
        let is_read = !self.readers[pred].is_empty()
            || !self.aggregates[pred].is_empty()
            || self.lasts.iter().any(|last| last.listens(pred));
        let mut told = Changes { by_key: by_key.is_some(), ..Changes::default() };
        let tell = (is_read || !self.feeds[pred].is_empty()).then_some(&mut told);
        // A step here is far less than one through a rule.
        const LESS: u64 = 16;
        let (before, mut spent) = (self.steps.get(), 0);
        let settled = walk.settle(bound, (self.limit - before).saturating_mul(LESS), &mut spent, tell);
        self.steps.set(before + spent / LESS);
        settled.ok_or(Exceeded)?;
        let Changes { rows, fresh, gone, .. } = told;
        if self.lasts.iter().any(|last| last.listens(pred)) {
            // Who listens is told every row.
            let mut events = Rows::default();
            let mut note = |sign, key, nodes: &Nodes| {
                nodes.each(|node| events.push(sign, if kept == 0 { [key, node] } else { [node, key] }));
            };
            gone.iter().for_each(|(key, nodes)| note(-1, *key, nodes));
            let walk = &self.walks[number].walk;
            fresh.iter().filter_map(|key| Some((key, walk.all_of(*key)?))).for_each(|(k, n)| note(1, *k, n));
            self.note(pred, &events);
        }
        if !fresh.is_empty() || !gone.is_empty() {
            let mut pending = std::mem::take(&mut self.pending);
            let keys: Vec<u32> = gone.iter().map(|(key, _)| *key).collect();
            self.walks[number].walk.see(gone);
            keys.iter().try_for_each(|key| self.tell_key(number, *key, -1, &mut pending))?;
            self.walks[number].walk.see_no_more(&keys);
            fresh.iter().try_for_each(|key| self.tell_key(number, *key, 1, &mut pending))?;
            self.pending = pending;
        }
        if self.walks[number].several {
            let otherwise = rows.iter().map(|(key, node, comes)| ((*key, *node), !comes));
            self.walks[number].walk.otherwise.extend(otherwise);
        }
        let mut events = Rows::default();
        for (key, node, comes) in rows {
            events.push(if comes { 1 } else { -1 }, if kept == 0 { [key, node] } else { [node, key] });
        }
        self.tell(pred, &events, &[])
    }

    /// The turn of a relation that does not recur: its rows have some derivations more and some less.
    fn count(&mut self, pred: usize) -> Res<()> {
        let pending = std::mem::take(&mut self.pending[pred]);
        self.charge(pending.len())?;
        let relation = &mut self.relations[pred];
        let mut touched = Vec::with_capacity(pending.len());
        for (sign, row) in pending.iter() {
            let at = relation.place(row);
            relation.count[at as usize] += sign;
            touched.push(at);
        }
        touched.sort_unstable();
        touched.dedup();
        let (mut events, mut places) = (Rows::default(), Vec::new());
        for at in touched {
            debug_assert!(relation.count[at as usize] >= 0, "a derivation is lost that was not there");
            match (relation.is_visible(at), relation.count[at as usize] > 0) {
                (false, false) => relation.remove(at),
                (before, after) if before != after => {
                    events.push(if after { 1 } else { -1 }, relation.row(at).iter().copied());
                    places.push(at);
                }
                _ => {}
            }
        }
        self.tell(pred, &events, &places)
    }

    /// Lets those who read the relation from now on see the row, or not. A walk has it already, or has it no more.
    fn show(&mut self, pred: usize, row: &[u32], at: Option<&u32>, visible: bool) {
        match (self.walk_of[pred], at) {
            (Some(walk), _) => {
                let Walked { walk, kept, several, .. } = &mut self.walks[walk];
                if *several {
                    walk.otherwise.remove(&(row[*kept], row[1 - *kept]));
                }
            }
            (None, Some(at)) => self.relations[pred].show(*at, visible),
            _ => {}
        }
    }

    /// Tells everybody who reads the relation outside its component that these rows come or go, one after the other. Until then they see it as it was.
    /// `places` are those of the rows, if the relation has places.
    fn tell(&mut self, pred: usize, events: &Rows, places: &[u32]) -> Res<()> {
        // A row costs as much as a few steps where it belongs to a group.
        self.charge(events.len() * (self.feeds[pred].len() + 3 * self.aggregates[pred].len()))?;
        for Feed { walk, base, columns: [first, second] } in &self.feeds[pred] {
            let Walk { base_changes, step_changes, .. } = &mut self.walks[*walk].walk;
            let changes = if *base { base_changes } else { step_changes };
            changes.extend(events.iter().map(|(sign, row)| (row[*first], row[*second], sign > 0)));
        }
        self.note(pred, events);
        // The groups of the aggregates that these rows belong to, with their values before.
        let mut groups: Vec<BTreeMap<Box<[u32]>, Option<u32>>> = Vec::new();
        for reader in &self.aggregates[pred] {
            let Part::Aggregate(a) = &self.rules[reader.rule].parts[reader.part] else { continue };
            let mut of_this = BTreeMap::new();
            for (_, row) in events.iter().filter(|(_, row)| Self::alike(&a.args, row)) {
                let group: Box<[u32]> = a.columns.iter().map(|j| row[*j]).collect();
                if let Entry::Vacant(place) = of_this.entry(group) {
                    let before = self.aggregated(a, place.key())?;
                    place.insert(before);
                }
            }
            groups.push(of_this);
        }
        if let (true, Some(walk)) = (self.readers[pred].is_empty(), self.walk_of[pred]) {
            // Nobody looks at the rows one by one.
            self.walks[walk].walk.otherwise.clear();
        }
        if events.len() > 0 {
            self.choose(&self.readers[pred]);
            self.choose(&self.aggregates[pred]);
        }
        // What is derived waits for its turn.
        let mut pending = std::mem::take(&mut self.pending);
        for (i, (sign, row)) in events.iter().enumerate() {
            if sign > 0 {
                self.show(pred, row, places.get(i), true);
            }
            for reader in &self.readers[pred] {
                let sign = if reader.negated { -sign } else { sign };
                self.derive(reader, row, true, sign, &mut pending[self.rules[reader.rule].head])?;
            }
            if sign < 0 {
                self.show(pred, row, places.get(i), false);
            }
        }
        for (reader, groups) in self.aggregates[pred].iter().zip(groups) {
            let body = &self.rules[reader.rule];
            let Part::Aggregate(a) = &body.parts[reader.part] else { continue };
            if matches!(a.op, COUNT | SUM) {
                let mut kept = a.kept.borrow_mut();
                let constants = self.constants.borrow();
                for (sign, row) in events.iter().filter(|(_, row)| Self::alike(&a.args, row)) {
                    let group: Vec<u32> = a.columns.iter().map(|j| row[*j]).collect();
                    if !kept.contains_key(&group[..]) {
                        kept.insert(group.clone().into(), (0, Integer::from(0)));
                    }
                    let (rows, sum) = kept.get_mut(&group[..]).expect("it was entered");
                    *rows += i64::from(sign);
                    if a.op == SUM {
                        if let Term::Int(x) = &constants.terms[row[a.value] as usize] {
                            *sum = if sign > 0 { sum.add(x) } else { sum.sub(x) };
                        }
                    }
                    if *rows == 0 {
                        kept.remove(&group[..]);
                    }
                }
            }
            for (group, before) in groups {
                let after = self.aggregated(a, &group)?;
                if before == after {
                    continue;
                }
                for (result, sign) in [(before, -1), (after, 1)] {
                    let Some(result) = result else { continue };
                    let mut values = vec![NONE; body.variables];
                    a.group.iter().zip(&group).for_each(|(v, x)| values[*v] = *x);
                    match a.result {
                        Value::Is(c) if c != result => continue,
                        // One of the group has its value already.
                        Value::Var(v) if values[v] != NONE && values[v] != result => continue,
                        Value::Var(v) => values[v] = result,
                        Value::Is(_) => {}
                    }
                    self.go(body, reader.way(), None, &mut values, &mut |values| {
                        pending[body.head].push(sign, body.slots.iter().map(|slot| slot.of(values)));
                        true
                    })?;
                }
            }
        }
        self.pending = pending;
        let gone = places.iter().zip(&events.signs).filter(|(_, sign)| **sign < 0);
        gone.for_each(|(at, _)| self.relations[pred].remove(*at));
        Ok(())
    }

    /// Tells the last answers that hold rows of this relation that these come or go. If they are many, the next answer is made anew.
    fn note(&mut self, pred: usize, events: &Rows) {
        if events.len() == 0 || !self.lasts.iter().any(|last| last.listens(pred)) {
            return;
        }
        self.lasts.retain_mut(|last| {
            let (true, Seen::Since(rows)) = (last.pred == pred, &mut last.seen) else { return true };
            let known = |row: &[u32]| last.columns.iter().zip(&last.key).all(|(j, x)| row[*j] == *x);
            for (sign, row) in events.iter().filter(|(_, row)| known(row)) {
                rows.push(sign, row.iter().copied());
            }
            rows.len() <= last.set.len() / PART
        });
    }

    /// The turn of a component that recurs.
    fn recur(&mut self, preds: &[usize]) -> Res<()> {
        // At first nobody knows how large they become; then the order by known columns is as good as any.
        if preds.iter().all(|pred| self.relations[*pred].placed() > 0) {
            preds.iter().for_each(|pred| self.choose(&self.inside[*pred]));
        }
        let (mut lost, mut won) = (Vec::new(), Vec::new());
        for pred in preds {
            for (sign, row) in std::mem::take(&mut self.pending[*pred]).iter() {
                if sign < 0 { &mut lost } else { &mut won }.push((*pred, Box::<[u32]>::from(row)));
            }
        }
        // Out goes what has lost a derivation, and what was derived from that; all is as it was while this is found out.
        let mut out: Vec<(usize, u32)> = Vec::new();
        let goes = |live: &mut Live, out: &mut Vec<(usize, u32)>, pred: usize, row: &[u32]| -> Res<()> {
            let Some(at) = live.relations[pred].find(row) else { return Ok(()) };
            if live.relations[pred].is_visible(at)
                && !live.relations[pred].marked[at as usize]
                && !live.derivable(pred, row, true)?
            {
                live.relations[pred].marked[at as usize] = true;
                out.push((pred, at));
            }
            Ok(())
        };
        let any_lost = !lost.is_empty();
        for (pred, row) in lost {
            goes(self, &mut out, pred, &row)?;
        }
        let mut heads = Rows::default();
        let mut next = 0;
        while let Some((pred, at)) = out.get(next).copied() {
            next += 1;
            for reader in 0..self.inside[pred].len() {
                let reader = &self.inside[pred][reader];
                let head = self.rules[reader.rule].head;
                self.derive(reader, self.relations[pred].row(at), false, 1, &mut heads)?;
                for (_, row) in std::mem::take(&mut heads).iter() {
                    goes(self, &mut out, head, row)?;
                }
            }
        }
        out.iter().for_each(|(pred, at)| self.relations[*pred].show(*at, false));

        // In comes what is derived from the rest, and what follows from that.
        let mut come: Vec<(usize, u32)> = Vec::new();
        let back = out.iter().map(|(pred, at)| (*pred, self.relations[*pred].row(*at).into()));
        let candidates: Vec<(usize, Box<[u32]>)> = back.chain(won).collect();
        for (pred, row) in candidates {
            // A derivation that is told as new holds, unless it or a row that it reads was lost since.
            if self.has(pred, &row) || (any_lost && !self.derivable(pred, &row, false)?) {
                continue;
            }
            let mut todo = vec![(pred, row)];
            while let Some((pred, row)) = todo.pop() {
                if self.has(pred, &row) {
                    continue;
                }
                let at = self.relations[pred].place(&row);
                self.relations[pred].show(at, true);
                come.push((pred, at));
                for reader in &self.inside[pred] {
                    self.derive(reader, &row, false, 1, &mut heads)?;
                    let head = self.rules[reader.rule].head;
                    todo.extend(std::mem::take(&mut heads).iter().map(|(_, row)| (head, row.into())));
                }
            }
        }

        // What has changed after all, told as if it were to happen now.
        let mut events: BTreeMap<usize, (Rows, Vec<u32>)> = BTreeMap::new();
        let mut note = |relation: &Relation, pred: usize, at: u32, sign: i32| {
            let (rows, places) = events.entry(pred).or_default();
            rows.push(sign, relation.row(at).iter().copied());
            places.push(at);
        };
        for (pred, at) in out {
            if !self.relations[pred].is_visible(at) {
                self.relations[pred].show(at, true);
                note(&self.relations[pred], pred, at, -1);
            }
        }
        for (pred, at) in come {
            if !std::mem::take(&mut self.relations[pred].marked[at as usize]) {
                self.relations[pred].show(at, false);
                note(&self.relations[pred], pred, at, 1);
            }
        }
        events.into_iter().try_for_each(|(pred, (rows, places))| self.tell(pred, &rows, &places))
    }

    /// The steps of the last change.
    pub fn steps(&self) -> u64 {
        self.steps.get()
    }

    /// The numbers that it keeps in memory, about; constants count as four.
    pub fn size(&self) -> usize {
        let relations: usize = self.relations.iter().map(Relation::size).sum();
        let walks: usize = self.walks.iter().map(|walked| walked.walk.size()).sum();
        // A term of its own takes as much again as a dozen numbers.
        let of = |last: &Last| match &last.seen {
            Seen::Nodes(nodes) => nodes.size() + 4 * last.set.len(),
            Seen::Since(rows) => rows.cells.len() + 16 * last.set.len(),
        };
        let lasts: usize = self.lasts.iter().map(of).sum();
        relations + walks + lasts + 4 * self.constants.borrow().terms.len()
    }

    /// How many constants it knows; those that no row has any more are among them.
    pub fn constants(&self) -> usize {
        self.constants.borrow().terms.len()
    }

    /// How many of the recursions are closures, with the form of their own.
    pub fn closures(&self) -> usize {
        self.walks.len()
    }

    /// The number of rows of a predicate.
    pub fn count_of(&self, pred: &Symbol) -> usize {
        self.preds.get(pred).map_or(0, |p| match self.walk_of[*p] {
            Some(walk) => self.walks[walk].walk.rows(),
            None => self.relations[*p].rows(),
        })
    }

    /// The rows of `pred` that the request selects, projected, each once and ascending; `request` is over the columns of `pred`, whatever
    /// predicate it names.
    pub fn answer(&mut self, pred: &Symbol, request: &Request) -> Answer {
        let Some(pred) = self.preds.get(pred).copied().filter(|_| !request.is_void()) else {
            return Answer::default();
        };
        let (mut columns, mut key) = (Vec::new(), Vec::new());
        for (j, arg) in request.args.iter().enumerate() {
            if let Arg::Const(c) = arg {
                let Some(number) = self.constants.get_mut().numbers.get(c) else { return Answer::default() };
                columns.push(j);
                key.push(*number);
            }
        }
        let width = request.project.len();
        let template = request.template.clone().filter(|template| width > 0 && template.has_all(width));
        let listening = listening(request);
        let by = template.clone();
        if let Some(template) = &listening {
            if let Some(set) = self.since(pred, &columns, &key, template) {
                return Answer::of_set(set, by);
            }
        } else if width == 1 {
            let template = template.unwrap_or_else(Template::only);
            return Answer::of_set(self.column(pred, columns, key, request, template), by);
        }
        let index = self.index(pred, &columns);
        self.constants.get_mut().rank();
        let constants = self.constants.borrow();
        let (mut found, mut any) = (Vec::new(), false);
        let same = |(j, arg): (usize, &Arg), row: &[u32]| !matches!(arg, Arg::Var(k) if row[*k] != row[j]);
        self.limit = u64::MAX;
        let _ = self.each(
            pred,
            (index, &columns),
            |i| key[i],
            |row| {
                if request.args.iter().enumerate().all(|arg| same(arg, row)) {
                    any = true;
                    found.extend(request.project.iter().map(|k| constants.ranks[row[*k] as usize]));
                }
                Ok(true)
            },
        );
        if width == 0 {
            return Answer::ascending(if any { vec![Vec::new()] } else { Vec::new() });
        }
        let rows = in_order(found, width);
        let n = rows.len() / width;
        let term = |rank: &u32| constants.terms[constants.order[*rank as usize] as usize].clone();
        if let Some(template) = listening.filter(|_| n >= LARGE || width == 1) {
            let made = rows.chunks_exact(width).map(|row| template.under(&|w| term(&row[w]))).collect();
            let made = Term::set(made);
            let Term::Set(set) = &made else { unreachable!("a set") };
            let set = set.clone();
            drop(made);
            drop(constants);
            let seen = Seen::Since(Rows::default());
            return Answer::of_set(self.keep(pred, columns, key, template, seen, set), by);
        }
        if n * 8 < constants.terms.len() {
            return Answer::ascending(
                rows.chunks_exact(width).map(|row| row.iter().map(term).collect()).collect(),
            );
        }
        // Terms of their own for so many rows would take longer than all the rest.
        let mut table = vec![0; n];
        (0..width).for_each(|j| table.extend(rows.iter().skip(j).step_by(width)));
        drop(constants);
        let constants = self.constants.get_mut();
        let Constants { terms, order, dictionary, .. } = constants;
        let all =
            || Arc::new(Dictionary::ascending(order.iter().map(|n| terms[*n as usize].clone()).collect()));
        Answer::of_ranks(table, n, width, dictionary.get_or_insert_with(all).clone())
    }
}

impl Live {
    /// The answer that was the last one to the same question, with what has come and gone since, if it is held.
    fn since(
        &mut self,
        pred: usize,
        columns: &[usize],
        key: &[u32],
        template: &Arc<Template>,
    ) -> Option<Elems> {
        let same = |last: &Last| last.listens(pred) && last.columns == columns && last.key == key;
        let at = self.lasts.iter().position(|last| same(last) && last.template == *template)?;
        let constants = self.constants.get_mut();
        let last = &mut self.lasts[at];
        let Seen::Since(rows) = &mut last.seen else { return None };
        let rows = std::mem::take(rows);
        // A row may have come and gone again.
        let mut net: Vec<(&[u32], i32)> = rows.iter().map(|(sign, row)| (row, sign)).collect();
        net.sort_unstable();
        let (mut gone, mut come) = (Vec::new(), Vec::new());
        for of_one in net.chunk_by(|a, b| a.0 == b.0) {
            let list = match of_one.iter().map(|(_, sign)| sign).sum::<i32>() {
                0 => continue,
                less if less < 0 => &mut gone,
                _ => &mut come,
            };
            let mut row = (0..).zip(of_one[0].0).filter(|(j, _)| !columns.contains(j)).map(|(_, x)| *x);
            let row: Key = row.by_ref().collect();
            list.push(template.under(&|w| constants.terms[row[w] as usize].clone()));
        }
        last.change(ascending(gone), ascending(come));
        let set = last.give();
        self.lasts[..=at].rotate_right(1);
        Some(set)
    }

    /// Holds the set for the next answer, if it is large, and gives it.
    fn keep(
        &mut self,
        pred: usize,
        columns: Vec<usize>,
        key: Vec<u32>,
        template: Arc<Template>,
        seen: Seen,
        set: Elems,
    ) -> Elems {
        if set.len() < LARGE {
            return set;
        }
        let other = |last: &Last| {
            (last.pred, &last.columns, &last.key, &last.template) != (pred, &columns, &key, &template)
        };
        self.lasts.retain(other);
        self.lasts.truncate(LASTS - 1);
        let (set, given) = (set.in_pieces(), WeakElems::default());
        self.lasts.insert(0, Last { pred, columns, key, template, seen, set, given });
        self.lasts[0].give()
    }

    /// The answer with one column.
    fn column(
        &mut self,
        pred: usize,
        columns: Vec<usize>,
        key: Vec<u32>,
        request: &Request,
        template: Arc<Template>,
    ) -> Elems {
        let column = request.project[0];
        let walk = self.walk_of[pred].map(|walk| &self.walks[walk]).filter(|walked| {
            columns == [walked.kept] && column != walked.kept && request.args[column] == Arg::Var(column)
        });
        let looked_up;
        let nodes = match walk.and_then(|walked| walked.walk.all_of(key[0])) {
            Some(nodes) => nodes,
            None => {
                let index = self.index(pred, &columns);
                let same =
                    |(j, arg): (usize, &Arg), row: &[u32]| !matches!(arg, Arg::Var(k) if row[*k] != row[j]);
                let mut found = Vec::new();
                self.limit = u64::MAX;
                let _ = self.each(
                    pred,
                    (index, &columns),
                    |i| key[i],
                    |row| {
                        if request.args.iter().enumerate().all(|arg| same(arg, row)) {
                            found.push(row[column]);
                        }
                        Ok(true)
                    },
                );
                looked_up = Nodes::of_some(found, self.constants.get_mut().terms.len());
                &looked_up
            }
        };
        let constants = self.constants.get_mut();
        let n = nodes.len();
        if n >= LARGE {
            // The one to the same question, or else the last one to a question like it.
            let like = |last: &Last| {
                last.pred == pred
                    && last.columns == columns
                    && last.template == template
                    && matches!(last.seen, Seen::Nodes(_))
            };
            let at = self.lasts.iter().position(|last| like(last) && last.key == key);
            if let Some(at) = at.or_else(|| self.lasts.iter().position(like)) {
                let last = &mut self.lasts[at];
                let Seen::Nodes(before) = &last.seen else { unreachable!("it is like this one") };
                if let Some((gone, come)) = Nodes::apart(before, nodes, n / PART) {
                    let made = |numbers: Vec<u32>| {
                        let term = |number: u32| constants.terms[number as usize].clone();
                        ascending(numbers.into_iter().map(|x| template.under(&|_| term(x))).collect())
                    };
                    if !gone.is_empty() || !come.is_empty() {
                        last.change(made(gone), made(come));
                        last.seen = Seen::Nodes(nodes.clone());
                    }
                    last.key = key;
                    let set = last.give();
                    self.lasts[..=at].rotate_right(1);
                    return set;
                }
            }
        }
        constants.rank();
        let mut ranks = Vec::with_capacity(n);
        nodes.each(|number| ranks.push(constants.ranks[number as usize]));
        ranks.sort_unstable();
        let term = |rank: u32| constants.terms[constants.order[rank as usize] as usize].clone();
        // What stands in the order of the constants is in the order of the terms made of them, too.
        let set = ranks.into_iter().map(|rank| template.under(&|_| term(rank))).collect::<Vec<_>>().into();
        let seen = Seen::Nodes(if n < LARGE { Nodes::of_some(Vec::new(), 0) } else { nodes.clone() });
        self.keep(pred, columns, key, template, seen, set)
    }
}

/// What the answer to this request is made of, if every row of the relation with the constants asked for is a row of it, and each another one: then
/// what comes and goes there tells the next answer from this one. The questions for one column with others known mostly name another
/// constant each time, and are left out.
pub(crate) fn listening(request: &Request) -> Option<Arc<Template>> {
    let width = request.project.len();
    let is_known = |arg: &Arg| matches!(arg, Arg::Const(_));
    let free = request.args.iter().enumerate().filter(|(_, arg)| !is_known(arg));
    // Of two columns that are to be equal only one is asked for.
    let every = free.map(|(j, _)| j).eq(request.project.iter().copied());
    match &request.template {
        _ if !every || width == 0 || width == 1 && request.args.len() > 1 => None,
        None => (width == 1).then(Template::only),
        Some(template) => template.has_all(width).then(|| template.clone()),
    }
}

/// A few terms as a set.
fn ascending(mut terms: Vec<Term>) -> Elems {
    terms.sort_unstable_by(canon_cmp);
    terms.into()
}

/// The rows of so many columns, ascending and each once. One or two columns are sorted as numbers, which takes a fraction of the time.
fn in_order(mut rows: Vec<u32>, width: usize) -> Vec<u32> {
    match width {
        1 => {
            rows.sort_unstable();
            rows.dedup();
            rows
        }
        2 => {
            let pair = |row: &[u32]| u64::from(row[0]) << 32 | u64::from(row[1]);
            let mut pairs: Vec<u64> = rows.chunks_exact(2).map(pair).collect();
            pairs.sort_unstable();
            pairs.dedup();
            pairs.into_iter().flat_map(|pair| [(pair >> 32) as u32, pair as u32]).collect()
        }
        _ => {
            let mut all: Vec<&[u32]> = rows.chunks_exact(width).collect();
            all.sort_unstable();
            all.dedup();
            all.concat()
        }
    }
}

/// What changes in a table.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Change {
    pub table: Symbol,
    pub gone: Vec<Vec<Term>>,
    pub come: Vec<Vec<Term>>,
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::conformance::Rng;
    use std::collections::BTreeSet;

    #[test]
    fn rows_are_put_in_order_and_each_stands_once() {
        let rng = &mut Rng::new(3);
        for round in 0..400 {
            let (width, n) = (1 + round % 4, rng.below(60));
            // Few values, so that rows occur again, and the largest one.
            let mut value = || [0, 1, 7, 1 << 31, u32::MAX - 1, u32::MAX][rng.below(6)];
            let rows: Vec<u32> = (0..n * width).map(|_| value()).collect();
            let expected: BTreeSet<&[u32]> = rows.chunks_exact(width).collect();
            let expected: Vec<u32> = expected.into_iter().flatten().copied().collect();
            assert_eq!(in_order(rows.clone(), width), expected, "{width} columns: {rows:?}");
        }
    }
}
