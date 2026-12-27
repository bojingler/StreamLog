//! A recursion computed only for the constants that requests name.
//!
//! The extension of a relation instance `p[V̄]` is computed when a query asks (specification §5, *Extensions*),
//! and a query mostly asks about one constant: where one node leads to, not every node. The answer is a set
//! (R-TAB-ALL, R-GPU-ALL), and how it is computed is left open. So [`restrict`] rewrites the rules of an
//! instance for an argument `g` of `p` and the constants asked there, to rules for `p'`: the rows of `p` that have one of
//! them at `g`. The predicates whose extensions belong to the load are computed there, and whole.
//!
//! **Which recursions.** `p` has to be a component of its own, and each of its recursive rules has to treat `g` in
//! one of two ways:
//!
//! - It *keeps* `g`: its head and every atom of `p` in its body have the same variable there. Then
//!   the rows of `p'` come from rows of `p'` alone, and the rules stay as they are; only those without recursion are
//!   restricted, `p'(x, ȳ) :- asked(x), base(x, ȳ)`.
//! - It *changes* `g`: `p(v, ȳ) :- step(v, w), p(w, ȳ)`, passing on all other arguments as they are and reading them
//!   nowhere else. Then `d(a, w)` holds what such steps lead to from an `a` that is asked, `a` itself included, and
//!   `p'(a, ȳ) :- d(a, v), base(v, ȳ)`. If the base is the step, as in the closure of a graph, `d` is not needed: `p'(a, y)
//!   :- asked(a), step(a, y)` and `p'(a, w) :- p'(a, v), step(v, w)`.
//!
//! Rules of both kinds go together if those that keep `g` have one atom of `p` each and read the variable at `g` nowhere
//! else: then the order of the two kinds of steps does not matter, and the changing ones can go first. All
//! other recursions are computed whole, also one whose step does not say where it leads to without the atom of `p`.
//!
//! In each case the recursion that is left keeps an argument, the constant asked for, so it is evaluated value by
//! value (`apart`) if it has two columns.
//!
//! **When** ([`Demand`]). A part costs the coding of the facts, as the whole does, and then little. So the part is computed for
//! few constants, and the whole for many, or as soon as the parts of an instance have taken as long as the whole would: a program that goes on
//! asking about the same sets never waits for more than twice what the better way takes, as far as the estimates hold. The facts
//! stay on the device from the second part on, so that further ones need not code them again.

use crate::datalog::{Atom, Rule, Rules, Slot, computed_of, has_code, test_of};
use crate::engine::Instance;
use std::collections::{BTreeMap, BTreeSet};
use std::sync::{Arc, Mutex, MutexGuard, PoisonError, Weak};
use streamlog_core::{Symbol, Term, canon_cmp};

/// Whether an engine that computes instances on its device may compute a part of one. The answers are the
/// same.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub enum Demand {
    /// By how many constants are asked for, and by what the parts have taken so far.
    #[default]
    Auto,
    /// Never: always the whole.
    Never,
    /// Wherever the recursion and the requests allow it (tests).
    Always,
}

/// How a recursion was restricted.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub enum How {
    /// Every recursive rule keeps the argument.
    Keeps,
    /// Every recursive rule changes it.
    Changes,
    /// Some keep it, the others change it.
    Both,
    /// They change it, and the base is the step: the steps from a constant are its rows, one at least.
    Closure,
}

/// The rules for a part of a relation.
#[derive(Clone, Debug)]
pub struct Part {
    pub rules: Rules,
    /// `p'`: all columns of `p`, and of its rows those asked for.
    pub pred: Symbol,
    pub how: How,
}

/// What a rule does with the argument.
enum Kind {
    /// It has no atom of `p`.
    Base,
    Keeps {
        /// It has one atom of `p`.
        linear: bool,
        /// It reads the variable of the argument in other places too.
        elsewhere: bool,
    },
    /// The place of the atom of `p` in the body.
    Changes(usize),
}

/// The slots of an atom, and that of its value if it is an aggregate.
fn slots(atom: &Atom) -> impl Iterator<Item = &Slot> {
    atom.args.iter().chain(atom.aggregate.iter().map(|a| &a.result))
}

/// How often the atoms read the variable.
fn reads<'a>(atoms: impl IntoIterator<Item = &'a Atom>, v: usize) -> usize {
    atoms.into_iter().flat_map(slots).filter(|s| **s == Slot::Var(v)).count()
}

/// A variable that the rule does not have.
fn another(rule: &Rule) -> usize {
    let vars = rule.body.iter().chain([&rule.head]).flat_map(slots);
    vars.filter_map(|s| if let Slot::Var(v) = s { Some(v + 1) } else { None }).max().unwrap_or(0)
}

/// The predicates that the rules for `from` lead to, itself included.
fn reached(rules: &Rules, from: &Symbol) -> BTreeSet<Symbol> {
    let mut seen = BTreeSet::from([from.clone()]);
    let mut todo = vec![from.clone()];
    while let Some(p) = todo.pop() {
        for atom in rules.rules.iter().filter(|r| r.head.pred == p).flat_map(|r| &r.body) {
            let relation = test_of(&atom.pred).is_none() && computed_of(&atom.pred).is_none();
            if relation && seen.insert(atom.pred.clone()) {
                todo.push(atom.pred.clone());
            }
        }
    }
    seen
}

fn kind(rule: &Rule, p: &Symbol, g: usize) -> Option<Kind> {
    let places: Vec<usize> = (0..rule.body.len()).filter(|i| rule.body[*i].pred == *p).collect();
    if places.is_empty() {
        return Some(Kind::Base);
    }
    if places.iter().any(|i| rule.body[*i].negated || rule.body[*i].aggregate.is_some()) {
        return None;
    }
    let Slot::Var(v) = rule.head.args[g] else { return None };
    if places.iter().all(|i| rule.body[*i].args[g] == Slot::Var(v)) {
        let elsewhere = reads(&rule.body, v) > places.len() || reads([&rule.head], v) > 1;
        return Some(Kind::Keeps { linear: places.len() == 1, elsewhere });
    }
    let [at] = places[..] else { return None };
    let Slot::Var(w) = rule.body[at].args[g] else { return None };
    let others = || rule.body.iter().enumerate().filter(|(i, _)| *i != at).map(|(_, atom)| atom);
    let mut passed = BTreeSet::from([v, w]);
    for (j, (here, there)) in rule.head.args.iter().zip(&rule.body[at].args).enumerate() {
        if j == g {
            continue;
        }
        let Slot::Var(y) = here else { return None };
        if here != there || !passed.insert(*y) || reads(others(), *y) > 0 {
            return None;
        }
    }
    Some(Kind::Changes(at))
}

/// The atoms with their variables numbered as they occur, those of `first` before all others.
fn numbered(atoms: &[&Atom], first: [usize; 2]) -> Vec<Atom> {
    let mut numbers = BTreeMap::from([(first[0], 0), (first[1], 1)]);
    let mut number = |v: usize| {
        let next = numbers.len();
        *numbers.entry(v).or_insert(next)
    };
    let mut renamed = |s: &Slot| if let Slot::Var(v) = s { Slot::Var(number(*v)) } else { s.clone() };
    let mut out: Vec<Atom> = atoms.iter().map(|atom| (*atom).clone()).collect();
    for atom in &mut out {
        atom.args.iter_mut().for_each(|s| *s = renamed(s));
        if let Some(aggregate) = &mut atom.aggregate {
            aggregate.result = renamed(&aggregate.result);
            for v in &mut aggregate.tuple {
                if let Slot::Var(w) = renamed(&Slot::Var(*v)) {
                    *v = w;
                }
            }
        }
    }
    out
}

/// Whether the base `p(v, y) :- B(v, y)` is the step `B(v, w)`: the same atoms in the same order. (Calls of
/// `member` on one set by the same pattern read one table.)
fn same(base: &Rule, step: &Rule, at: usize, g: usize) -> bool {
    let (Slot::Var(v), Slot::Var(y)) = (&base.head.args[g], &base.head.args[1 - g]) else { return false };
    let (Slot::Var(x), Slot::Var(w)) = (&step.head.args[g], &step.body[at].args[g]) else { return false };
    let others: Vec<&Atom> = step.body.iter().enumerate().filter(|(i, _)| *i != at).map(|(_, a)| a).collect();
    v != y && numbered(&base.body.iter().collect::<Vec<_>>(), [*v, *y]) == numbered(&others, [*x, *w])
}

/// The rules for the rows of `p` that have one of the constants `asked` at the argument `g`. `None` if `p` is not
/// recursive, or its recursion has another form (see the module's documentation).
pub fn restrict(rules: &Rules, p: &Symbol, g: usize, asked: &[Term]) -> Option<Part> {
    if rules.tables.contains_key(p) || rules.given.contains(p) {
        return None;
    }
    let arity = *rules.arity.get(p).filter(|arity| g < **arity)?;
    let of_p: Vec<&Rule> = rules.rules.iter().filter(|r| r.head.pred == *p).collect();
    let kinds: Vec<Kind> = of_p.iter().map(|rule| kind(rule, p, g)).collect::<Option<_>>()?;
    let changes = kinds.iter().any(|k| matches!(k, Kind::Changes(_)));
    let keeps = kinds.iter().any(|k| matches!(k, Kind::Keeps { .. }));
    let commute =
        !kinds.iter().any(|k| matches!(k, Kind::Keeps { linear, elsewhere } if !linear || *elsewhere));
    if !(changes || keeps) || (changes && keeps && !commute) {
        return None;
    }
    // No other predicate below `p` leads back to it.
    if reached(rules, p).iter().any(|q| q != p && reached(rules, q).contains(p)) {
        return None;
    }

    let mut out = rules.clone();
    out.rules.retain(|r| r.head.pred != *p);
    out.wanted = None;
    let [of_asked, from, part] = ["=", ">", "?"].map(|mark| Symbol::new(&format!("{p}{mark}{g}")));
    let mut declare = |q: &Symbol, columns: usize, types: &dyn Fn(&[streamlog_core::Ty]) -> Vec<_>| {
        out.arity.insert(q.clone(), columns);
        if let Some(of_p) = rules.types.get(p) {
            out.types.insert(q.clone(), types(of_p));
        }
    };
    declare(&part, arity, &|types| types.to_vec());
    declare(&of_asked, 1, &|types| vec![types[g].clone()]);
    if changes {
        declare(&from, 2, &|types| vec![types[g].clone(); 2]);
    }
    // A number that a column of numbers cannot hold is in no row.
    let mut asked: Vec<Term> = asked.iter().filter(|c| has_code(rules, p, g, c)).cloned().collect();
    asked.sort_by(canon_cmp);
    asked.dedup();
    let itself = |v: usize| Atom::new(&of_asked, vec![Slot::Var(v)]);
    let but = |rule: &Rule, at: usize| -> Vec<Atom> {
        rule.body.iter().enumerate().filter(|(i, _)| *i != at).map(|(_, atom)| atom.clone()).collect()
    };

    let closure = match (&of_p[..], &kinds[..]) {
        ([base, step], [Kind::Base, Kind::Changes(at)]) | ([step, base], [Kind::Changes(at), Kind::Base]) => {
            (arity == 2 && same(base, step, *at, g)).then_some((*base, *step, *at))
        }
        _ => None,
    };
    if let Some((base, step, at)) = closure {
        let Slot::Var(v) = base.head.args[g] else { return None };
        let head = Atom { pred: part.clone(), ..base.head.clone() };
        out.rules
            .push(Rule { head, body: [itself(v)].into_iter().chain(base.body.iter().cloned()).collect() });
        // p'(a, w) :- p'(a, v), step(v, w).
        let a = another(step);
        let row = |other: &Slot| {
            let mut args = vec![Slot::Var(a); 2];
            args[1 - g] = other.clone();
            Atom::new(&part, args)
        };
        let mut body = vec![row(&step.head.args[g])];
        body.extend(but(step, at));
        out.rules.push(Rule { head: row(&step.body[at].args[g]), body });
    }
    for (rule, kind) in of_p.iter().zip(&kinds).filter(|_| closure.is_none()) {
        let mut head = Atom { pred: part.clone(), ..rule.head.clone() };
        let a = Slot::Var(another(rule));
        let pair = |other: &Slot| Atom::new(&from, vec![a.clone(), other.clone()]);
        let mut body = rule.body.clone();
        match kind {
            Kind::Keeps { .. } => {
                body.iter_mut().filter(|atom| atom.pred == *p).for_each(|atom| atom.pred = part.clone());
            }
            Kind::Base if !changes => match &rule.head.args[g] {
                Slot::Var(v) => body.insert(0, itself(*v)),
                Slot::Const(c) if asked.contains(c) => {}
                Slot::Const(_) => continue,
            },
            Kind::Base => {
                body.insert(0, pair(&rule.head.args[g]));
                head.args[g] = a;
            }
            Kind::Changes(at) => {
                head = pair(&rule.body[*at].args[g]);
                body = but(rule, *at);
                body.insert(0, pair(&rule.head.args[g]));
            }
        }
        out.rules.push(Rule { head, body });
    }
    if changes && closure.is_none() {
        out.rules.push(Rule { head: Atom::new(&from, vec![Slot::Var(0); 2]), body: vec![itself(0)] });
    }
    out.tables.insert(of_asked, asked.into_iter().map(|c| vec![c]).collect::<Vec<_>>().into());

    // Nothing that `p'` does not read.
    let needed = reached(&out, &part);
    out.rules.retain(|r| needed.contains(&r.head.pred));
    out.tables.retain(|q, _| needed.contains(q));
    out.arity.retain(|q, _| needed.contains(q));
    out.types.retain(|q, _| needed.contains(q));
    out.given.retain(|q| needed.contains(q));
    out.computed.retain(|q| needed.contains(q));
    // A rule may be left without the atom that bound one of its variables: `p(x, y) :- u(x), p(z, y)`. (The rows of the
    // tables are as they were.)
    let empty = |(q, _): (&Symbol, &_)| (q.clone(), Vec::new().into());
    Rules { tables: out.tables.iter().map(empty).collect(), ..out.clone() }.check().ok()?;
    let how = match (closure.is_some(), changes, keeps) {
        (true, ..) => How::Closure,
        (_, true, true) => How::Both,
        (_, true, false) => How::Changes,
        _ => How::Keeps,
    };
    Some(Part { rules: out, pred: part, how })
}

/// For one constant that is asked for, an instance has so many facts at least that a part of it pays: by then it
/// takes less than the whole (M4 Max, 2026-12-27: with 5,000 nodes and 10,000 links up to about 100 constants).
pub(crate) const FACTS: usize = 128;

/// What it takes to code a fact, in nanoseconds: the whole and every part do it.
const CODED: u64 = 100;

/// So many parts are computed of an instance whose whole nobody can estimate.
const UNWEIGHED: usize = 4;

/// What was computed of an instance for the constants that requests named. `S` is where the rows are, and `F` the
/// rules of the instance with its facts as they are on the device.
pub(crate) struct Parts<S, F> {
    /// By the argument and the constant.
    found: BTreeMap<(usize, Term), S>,
    /// The elements of all of them.
    elements: usize,
    computed: usize,
    /// What they took, in nanoseconds, estimated by what they found: the same on every run.
    spent: u64,
    /// What the whole would take; `u64::MAX` if it has more rows than a table may have.
    whole: Option<u64>,
    /// From the second part on, if the instance reads nothing but its facts.
    facts: Option<F>,
}

impl<S, F> Default for Parts<S, F> {
    fn default() -> Parts<S, F> {
        Parts { found: BTreeMap::new(), elements: 0, computed: 0, spent: 0, whole: None, facts: None }
    }
}

impl<S: Clone, F: Clone> Parts<S, F> {
    /// Where the rows with the constant at the argument are, if they were computed.
    pub fn with(&self, g: usize, c: &Term) -> Option<S> {
        // A key to look for would be a copy; there are few.
        self.found.get(&(g, c.clone())).cloned()
    }

    /// Whether to compute the rows with `asked` further constants alone, rather than all; the instance has so
    /// many facts.
    pub fn pay(&self, asked: usize, facts: usize) -> bool {
        match self.whole {
            Some(u64::MAX) => true,
            _ if asked.saturating_mul(FACTS) > facts => false,
            Some(whole) => self.spent < whole,
            None => self.computed < UNWEIGHED,
        }
    }

    /// What the next part begins with. The first one is not to look further than to itself: most sets are asked about once.
    pub fn next(&self) -> Next<F> {
        match &self.facts {
            Some(facts) => Next { facts: Some(facts.clone()), weigh: self.whole.is_none(), keep: false },
            None => Next {
                facts: None,
                weigh: self.computed > 0 && self.whole.is_none(),
                keep: self.computed > 0,
            },
        }
    }

    /// The facts, as a part has left them on the device.
    pub fn keep(&mut self, facts: Option<F>) {
        self.facts = self.facts.take().or(facts);
    }

    /// Enters a part with `elements` elements, for which so many `facts` were coded. `took` is the estimate of its
    /// evaluation, and `whole` that of the whole one, whose facts will be coded, all of them. All parts together have at most
    /// `limit` elements: with more the ones before are forgotten.
    pub fn enter(
        &mut self,
        (g, asked, store): (usize, &[Term], S),
        elements: usize,
        (coded, facts): (usize, usize),
        (took, whole): (u64, Option<u64>),
        limit: usize,
    ) {
        if self.elements + elements > limit {
            self.found.clear();
            self.elements = 0;
        }
        self.elements += elements;
        self.found.extend(asked.iter().map(|c| ((g, c.clone()), store.clone())));
        self.computed += 1;
        self.spent = self.spent.saturating_add(took).saturating_add(CODED * coded as u64);
        self.whole = whole.map(|whole| whole.saturating_add(CODED * facts as u64)).or(self.whole);
    }

    /// The whole has turned out to have too many rows.
    pub fn too_large(&mut self) {
        self.whole = Some(u64::MAX);
    }
}

/// What a part begins with.
pub(crate) struct Next<F> {
    /// The facts on the device; otherwise they are coded.
    pub facts: Option<F>,
    /// Whether it says what the whole would take.
    pub weigh: bool,
    /// Whether it leaves the facts on the device.
    pub keep: bool,
}

/// The instances of which parts were computed, each by the addresses of its sets. While a weak reference to a set is
/// there no other one has its address. Two sets that are equal and not one in memory count as different here, which is
/// quickly decided and changes no answer.
pub(crate) struct Shares<S, F>(Mutex<BTreeMap<Address, Share<S, F>>>);

/// The predicate of an instance and where its sets are.
type Address = (Symbol, Vec<usize>);

struct Share<S, F> {
    sets: Vec<Weak<[Term]>>,
    parts: Shared<Parts<S, F>>,
}

type Shared<T> = Arc<Mutex<T>>;

pub(crate) fn lock<T>(m: &Mutex<T>) -> MutexGuard<'_, T> {
    m.lock().unwrap_or_else(PoisonError::into_inner)
}

impl<S, F> Default for Shares<S, F> {
    fn default() -> Shares<S, F> {
        Shares(Mutex::new(BTreeMap::new()))
    }
}

/// The sets of an instance; `None` if one of its values is none.
fn sets(inst: &Instance) -> Option<Vec<&Arc<[Term]>>> {
    inst.1.iter().map(|v| if let Term::Set(set) = v { Some(set) } else { None }).collect()
}

fn address(p: &Symbol, sets: &[&Arc<[Term]>]) -> Address {
    (p.clone(), sets.iter().map(|set| Arc::as_ptr(set).cast::<Term>().addr()).collect())
}

impl<S, F> Shares<S, F> {
    /// The parts of the instance, and the facts it has: the elements of its sets. If it is new, those of sets that no
    /// task holds any more go first. `None` for an instance without sets, or with fewer facts than `least`.
    pub fn of(&self, inst: &Instance, least: usize) -> Option<(Shared<Parts<S, F>>, usize)> {
        let sets = sets(inst)?;
        let facts = sets.iter().map(|set| set.len()).sum();
        if facts < least {
            return None;
        }
        let key = address(&inst.0, &sets);
        let mut shares = lock(&self.0);
        if let Some(share) = shares.get(&key) {
            return Some((share.parts.clone(), facts));
        }
        let (kept, gone) = std::mem::take(&mut *shares)
            .into_iter()
            .partition(|(_, share)| share.sets.iter().all(|set| set.strong_count() > 0));
        *shares = kept;
        let parts = Shared::<Parts<S, F>>::default();
        let sets = sets.into_iter().map(Arc::downgrade).collect();
        shares.insert(key, Share { sets, parts: parts.clone() });
        drop(shares);
        // They may be large: not under the lock.
        drop::<BTreeMap<_, _>>(gone);
        Some((parts, facts))
    }

    /// The whole instance is there, so its parts are not needed any more.
    pub fn forget(&self, inst: &Instance) {
        let gone = sets(inst).map(|sets| lock(&self.0).remove(&address(&inst.0, &sets)));
        drop(gone);
    }

    /// The number of instances of which there are parts.
    pub fn len(&self) -> usize {
        lock(&self.0).len()
    }
}
