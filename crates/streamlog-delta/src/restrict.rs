//! The rules of an instance rewritten so that a recursion is computed only where somebody reads it.
//!
//! The answer to a query is a set (specification §3.6, R-TAB-ALL, R-GPU-ALL), and how it is computed is left open. What a
//! query can match is known before: it names constants, or a rule above the recursion binds an argument
//! by its other atoms. [`restrict`] passes that on, from the predicate asked for through the rules below it, and
//! rewrites each recursion it comes to for the values at one argument `g`: to rules for `p?g`, the rows of `p` that have
//! one of them there. The relation `p=g` has these values.
//!
//! **Which recursions.** `p` has to be a component of its own, and each of its recursive rules has to treat `g` in
//! one of two ways:
//!
//! - It *keeps* `g`: its head and every atom of `p` in its body have the same variable there. Then
//!   the rows of `p?g` come from rows of `p?g` alone, and the rules stay as they are; only those without recursion are
//!   restricted, `p?g(x, ȳ) :- p=g(x), base(x, ȳ)`.
//! - It *changes* `g`: `p(v, ȳ) :- step(v, w), p(w, ȳ)`, passing on all other arguments as they are and reading them
//!   nowhere else. Then `p>g(a, w)` holds what such steps lead to from an `a` that is asked, `a` itself included, and
//!   `p?g(a, ȳ) :- p>g(a, v), base(v, ȳ)`. If the base is the step, as in the closure of a graph, `p>g` is not needed:
//!   `p?g(a, y) :- p=g(a), step(a, y)` and `p?g(a, w) :- p?g(a, v), step(v, w)`.
//!
//! Rules of both kinds go together if those that keep `g` have one atom of `p` each and read the variable at `g` nowhere
//! else: then the order of the two kinds of steps does not matter, and the changing ones can go first. All
//! other recursions are computed whole, also one whose step does not say where it leads to without the atom of `p`.
//!
//! In each case the recursion that is left keeps an argument, the value asked for, so it is evaluated value by
//! value (`apart`) if it has two columns.
//!
//! **Which values.** Every atom of `p` outside its own rules has to say which ones it reads: by a constant, or by a
//! variable that other atoms of its rule bind, none of which depends on `p`. Those before it come first, as the rule is
//! evaluated from left to right; those after it are taken if none before it binds the variable. Whatever part of a body is
//! taken, it has every value for which the whole body holds, so nothing is missed. A negated atom holds of a row that is not there: it is
//! asked only for values that the atoms before it bind, and for these all rows are there. The same is true of the group of an
//! aggregate; the variables of its tuple range over all rows, so they never say which ones.
//!
//! A predicate between that does not recur is restricted in the same way if it leads to a recursion, by a further atom in each of its rules.
//!
//! **Which value it was.** Often nobody wants to know: `led(y) :- asked(x), p(x, y)` holds of what some `x` leads to, whichever it is. To compute
//! the rows for each `x` would be as many searches as there are values, and mostly they find the same. If every reader has a
//! variable at `g` that its rule needs only for atoms which have nothing else in common with the rest, and all readers ask for the same
//! values, one constant stands for them all: `p?g(0, y)` holds if there is such an `x` with `p(x, y)`, and `led(y) :- p?g(0, y)`. The recursive rules
//! have to pass the value on from one atom of `p` and read it nowhere else. Without any atom that says the values it is the same, for all there are.
//! To leave out an argument that is only asked to be there comes from Ramakrishnan, Beeri and Krishnamurthy, *Optimizing Existential
//! Datalog Queries* (1988).

use crate::datalog::{Atom, Rule, Rules, Slot, components, computed_of, has_code, test_of};
use std::collections::{BTreeMap, BTreeSet};
use streamlog_core::{Symbol, Table, Term, canon_cmp};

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

/// The rules for a part of a relation, or for all of one that reads only a part of others.
#[derive(Clone, Debug)]
pub struct Part {
    pub rules: Rules,
    /// The predicate that has the rows asked for: of all columns, and of the rows those with one of the constants. The one that was
    /// asked about itself if all of its rows were.
    pub pred: Symbol,
    /// The predicates of which only a part is computed.
    pub restricted: BTreeMap<Symbol, Restricted>,
}

/// How a predicate is restricted.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Restricted {
    /// The argument.
    pub argument: usize,
    /// `None` if it does not recur, but leads to a predicate that does.
    pub how: Option<How>,
    /// So many values are asked for at most, by the rows of the tables that they come from; `usize::MAX` if these do not tell.
    pub most: usize,
    /// Whether one constant stands for all values, since nobody wants to know which one it was.
    pub any: bool,
}

/// Why there is no part.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Whole {
    /// The rules have no recursion that can be restricted by what was asked for: they never do.
    Always,
    /// They have one, but it is there already, or it is not to be restricted, or something else says better which rows are read.
    Now,
}

/// The names of what comes with a predicate restricted at `g`: the values asked for, what the steps lead to, the part.
pub(crate) fn names(p: &Symbol, g: usize) -> [Symbol; 3] {
    ["=", ">", "?"].map(|mark| Symbol::new(&format!("{p}{mark}{g}")))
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

/// Whether the atom reads a relation, negated or aggregated as it may be.
fn on_relation(atom: &Atom) -> bool {
    test_of(&atom.pred).is_none() && computed_of(&atom.pred).is_none()
}

/// Whether the atom binds its variables to the rows of a relation.
fn binds(atom: &Atom) -> bool {
    on_relation(atom) && !atom.negated && atom.aggregate.is_none()
}

/// The slots of an atom, and that of its value if it is an aggregate.
fn slots(atom: &Atom) -> impl Iterator<Item = &Slot> {
    atom.args.iter().chain(atom.aggregate.iter().map(|a| &a.result))
}

fn variables(atom: &Atom) -> impl Iterator<Item = usize> + '_ {
    slots(atom).filter_map(|s| if let Slot::Var(v) = s { Some(*v) } else { None })
}

/// How often the atoms read the variable.
fn reads<'a>(atoms: impl IntoIterator<Item = &'a Atom>, v: usize) -> usize {
    atoms.into_iter().flat_map(variables).filter(|w| *w == v).count()
}

/// The one constant that stands for all values of an argument of which nobody wants to know which one it was.
fn any() -> Slot {
    Slot::Const(Term::int(0))
}

/// The atoms of the rule that say something of the variable `v` of its atom `at`, by their places: those that have it, and those that have a
/// variable in common with these. `None` if one of these variables is needed elsewhere, in the head or in that atom.
fn beside(rule: &Rule, at: usize, v: usize) -> Option<BTreeSet<usize>> {
    let (mut vars, mut taken) = (BTreeSet::from([v]), BTreeSet::new());
    loop {
        let mut others = (0..rule.body.len()).filter(|i| *i != at && !taken.contains(i));
        let Some(more) = others.find(|i| variables(&rule.body[*i]).any(|w| vars.contains(&w))) else { break };
        taken.insert(more);
        vars.extend(variables(&rule.body[more]));
    }
    let asking = &rule.body[at];
    let needed = variables(&rule.head).any(|w| vars.contains(&w)) || reads([asking], v) > 1;
    (!needed && !variables(asking).any(|w| w != v && vars.contains(&w))).then_some(taken)
}

/// A variable that the rule does not have.
fn another(rule: &Rule) -> usize {
    rule.body.iter().chain([&rule.head]).flat_map(variables).map(|v| v + 1).max().unwrap_or(0)
}

/// Each predicate that a rule defines, with every one that the rule reads.
pub(crate) fn edges(rules: &[Rule]) -> impl Iterator<Item = (&Symbol, &Symbol)> {
    rules.iter().flat_map(|r| r.body.iter().filter(|a| on_relation(a)).map(|a| (&r.head.pred, &a.pred)))
}

/// The predicates that the rules for `from` lead to, itself included.
fn reached(rules: &[Rule], from: &Symbol) -> BTreeSet<Symbol> {
    let mut next: BTreeMap<&Symbol, Vec<&Symbol>> = BTreeMap::new();
    edges(rules).for_each(|(head, read)| next.entry(head).or_default().push(read));
    let mut seen = BTreeSet::from([from.clone()]);
    let mut todo = vec![from];
    while let Some(p) = todo.pop() {
        for &q in next.get(p).into_iter().flatten() {
            if seen.insert(q.clone()) {
                todo.push(q);
            }
        }
    }
    seen
}

/// The rules while they are rewritten, by the predicates that they define and read, so that a step looks only at those it
/// changes: a program may have thousands of predicates one above the other.
#[derive(Default)]
struct Net {
    numbers: BTreeMap<Symbol, usize>,
    /// `None` for one that was taken out.
    rules: Vec<Option<Rule>>,
    /// The number of the predicate that each rule defines.
    head: Vec<usize>,
    /// By the number of a predicate: its rules, and those that read it.
    own: Vec<Vec<usize>>,
    readers: Vec<Vec<usize>>,
    /// The last search that came by each predicate, and how many there were.
    seen: Vec<usize>,
    searches: usize,
    /// How many values the predicates that were made for them have at most.
    most: BTreeMap<Symbol, usize>,
}

impl Net {
    fn number(&mut self, p: &Symbol) -> usize {
        if let Some(number) = self.numbers.get(p) {
            return *number;
        }
        let number = self.own.len();
        self.numbers.insert(p.clone(), number);
        self.own.push(Vec::new());
        self.readers.push(Vec::new());
        self.seen.push(0);
        number
    }

    fn add(&mut self, rule: Rule) {
        let (at, head) = (self.rules.len(), self.number(&rule.head.pred));
        self.head.push(head);
        self.own[head].push(at);
        for atom in rule.body.iter().filter(|atom| on_relation(atom)) {
            let read = self.number(&atom.pred);
            if self.readers[read].last() != Some(&at) {
                self.readers[read].push(at);
            }
        }
        self.rules.push(Some(rule));
    }

    /// The rules for `p`.
    fn defining(&self, p: &Symbol) -> impl Iterator<Item = &Rule> {
        let own = self.numbers.get(p).map_or(&[][..], |p| &self.own[*p]);
        own.iter().filter_map(|at| self.rules[*at].as_ref())
    }

    /// The rules for other predicates that read `p`.
    fn reading(&self, p: &Symbol) -> impl Iterator<Item = &Rule> {
        let p = self.numbers.get(p).copied();
        let readers = p.map_or(&[][..], |p| &self.readers[p]);
        let others = readers.iter().filter(move |at| Some(self.head[**at]) != p);
        others.filter_map(|at| self.rules[*at].as_ref())
    }

    /// Takes the rules for `p` out.
    fn take(&mut self, p: &Symbol) -> Vec<Rule> {
        let p = self.number(p);
        std::mem::take(&mut self.own[p]).into_iter().filter_map(|at| self.rules[at].take()).collect()
    }

    /// Lets every rule that reads `p` read `part` in its place.
    fn rename(&mut self, p: &Symbol, part: &Symbol) {
        let (from, to) = (self.number(p), self.number(part));
        let readers = std::mem::take(&mut self.readers[from]);
        for at in &readers {
            let Some(rule) = &mut self.rules[*at] else { continue };
            rule.body.iter_mut().filter(|atom| atom.pred == *p).for_each(|atom| atom.pred = part.clone());
        }
        self.readers[to].extend(readers);
    }

    /// Lets every other rule that reads `p` ask for the one constant at the argument `g`, without the atoms that said which values.
    fn ask_for_any(&mut self, p: &Symbol, g: usize) {
        let p_number = self.number(p);
        for at in self.readers[p_number].clone() {
            let Some(rule) = self.rules[at].as_mut().filter(|rule| rule.head.pred != *p) else { continue };
            let asks = |rule: &Rule| {
                (0..rule.body.len()).find_map(|i| match rule.body[i].args.get(g) {
                    Some(Slot::Var(v)) if rule.body[i].pred == *p => Some((i, *v)),
                    _ => None,
                })
            };
            while let Some((i, v)) = asks(rule) {
                let said = beside(rule, i, v).unwrap_or_default();
                rule.body[i].args[g] = any();
                let mut places = 0..;
                rule.body.retain(|_| places.next().is_some_and(|i| !said.contains(&i)));
            }
        }
    }

    /// Looks for the predicates whose rules lead to `p`, itself included.
    fn look_above(&mut self, p: &Symbol) {
        let p = self.number(p);
        self.searches += 1;
        self.seen[p] = self.searches;
        let mut todo = vec![p];
        while let Some(p) = todo.pop() {
            for at in self.readers[p].iter().filter(|at| self.rules[**at].is_some()) {
                let head = self.head[*at];
                if self.seen[head] != self.searches {
                    self.seen[head] = self.searches;
                    todo.push(head);
                }
            }
        }
    }

    /// Whether the rules for `q` lead to the predicate that was looked at last.
    fn is_above(&self, q: &Symbol) -> bool {
        self.numbers.get(q).is_some_and(|q| self.seen[*q] == self.searches)
    }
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

/// The rules for the rows of the recursion `p` with a value of `p=g` at the argument `g`, in place of its own rules. `None` if the
/// recursion has another form. `asks` says what becomes of the values.
fn recursion(
    net: &Net,
    arities: &BTreeMap<Symbol, usize>,
    p: &Symbol,
    g: usize,
    asks: Asks,
) -> Option<(Vec<Rule>, How)> {
    let of_p: Vec<&Rule> = net.defining(p).collect();
    let kinds: Vec<Kind> = of_p.iter().map(|rule| kind(rule, p, g)).collect::<Option<_>>()?;
    let changes = kinds.iter().any(|k| matches!(k, Kind::Changes(_)));
    let keeps = kinds.iter().any(|k| matches!(k, Kind::Keeps { .. }));
    let commute =
        !kinds.iter().any(|k| matches!(k, Kind::Keeps { linear, elsewhere } if !linear || *elsewhere));
    if !(changes || keeps) || ((changes || asks != Asks::Which) && keeps && !commute) {
        return None;
    }
    let [of_asked, from, part] = names(p, g);
    let itself = |slot: &Slot| Atom::new(&of_asked, vec![slot.clone()]);
    let but = |rule: &Rule, at: usize| -> Vec<Atom> {
        rule.body.iter().enumerate().filter(|(i, _)| *i != at).map(|(_, atom)| atom.clone()).collect()
    };
    let mut out = Vec::new();

    let closure = match (&of_p[..], &kinds[..]) {
        ([base, step], [Kind::Base, Kind::Changes(at)]) | ([step, base], [Kind::Changes(at), Kind::Base]) => {
            (arities[p] == 2 && same(base, step, *at, g)).then_some((*base, *step, *at))
        }
        _ => None,
    };
    if let Some((base, step, at)) = closure {
        let head = Atom { pred: part.clone(), ..base.head.clone() };
        let body = [itself(&base.head.args[g])].into_iter().chain(base.body.iter().cloned()).collect();
        out.push(Rule { head, body });
        // p?g(a, w) :- p?g(a, v), step(v, w).
        let a = another(step);
        let row = |other: &Slot| {
            let mut args = vec![Slot::Var(a); 2];
            args[1 - g] = other.clone();
            Atom::new(&part, args)
        };
        let mut body = vec![row(&step.head.args[g])];
        body.extend(but(step, at));
        out.push(Rule { head: row(&step.body[at].args[g]), body });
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
            Kind::Base if !changes => body.insert(0, itself(&rule.head.args[g])),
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
        out.push(Rule { head, body });
    }
    if changes && closure.is_none() {
        out.push(Rule { head: Atom::new(&from, vec![Slot::Var(0); 2]), body: vec![itself(&Slot::Var(0))] });
    }
    out.iter_mut().for_each(|rule| asks.begin(rule, &of_asked, if rule.head.pred == part { g } else { 0 }));
    // A rule may be left without the atom that bound one of its variables: `p(x, y) :- u(x), p(z, y)`.
    let read = of_p.iter().flat_map(|rule| &rule.body).filter_map(|atom| arities.get_key_value(&atom.pred));
    let mut alone = Rules { rules: out, ..Rules::default() };
    alone.arity.extend(read.map(|(q, arity)| (q.clone(), *arity)));
    alone.arity.extend([(of_asked, 1), (from, 2), (part, arities[p])]);
    alone.check().ok()?;
    let how = match (closure.is_some(), changes, keeps) {
        (true, ..) => How::Closure,
        (_, true, true) => How::Both,
        (_, true, false) => How::Changes,
        _ => How::Keeps,
    };
    Some((alone.rules, how))
}

/// What the readers of a predicate want to know of the values that they ask for.
#[derive(Clone, Copy, PartialEq, Eq)]
enum Asks {
    /// Which rows belong to which value.
    Which,
    /// The rows of any of them.
    Any,
    /// The rows of any value there is.
    All,
}

impl Asks {
    /// Lets a rule that begins with the values asked for begin with one constant at this argument of its head.
    fn begin(self, rule: &mut Rule, of_asked: &Symbol, argument: usize) {
        if self == Asks::Which || rule.body.first().is_none_or(|atom| atom.pred != *of_asked) {
            return;
        }
        rule.head.args[argument] = any();
        if self == Asks::All {
            rule.body.remove(0);
        }
    }
}

/// The rule that says which values all atoms on `p` outside its own rules ask for at the argument `g`, if nobody wants to know which one a
/// row belongs to; without a body if they take any. (`p` was looked at last.)
fn for_any(net: &Net, arities: &BTreeMap<Symbol, usize>, p: &Symbol, g: usize) -> Option<Rule> {
    let mut found: Option<Rule> = None;
    for rule in net.reading(p) {
        for (at, atom) in rule.body.iter().enumerate().filter(|(_, atom)| atom.pred == *p) {
            let Slot::Var(v) = atom.args[g] else { return None };
            if !binds(atom) {
                return None;
            }
            let said: Vec<&Atom> = beside(rule, at, v)?.into_iter().map(|i| &rule.body[i]).collect();
            if said.iter().any(|atom| on_relation(atom) && net.is_above(&atom.pred)) {
                return None;
            }
            // What binds its variables first, and then what needs them, each in its order.
            let (first, then): (Vec<&Atom>, Vec<&Atom>) = said.into_iter().partition(|atom| binds(atom));
            let body = numbered(&[first, then].concat(), [v, another(rule)]);
            let says = Rule { head: Atom::new(&names(p, g)[0], vec![Slot::Var(0)]), body };
            match &found {
                None => found = Some(says),
                Some(other) if *other == says => {}
                _ => return None,
            }
        }
    }
    let says = found?;
    if !says.body.is_empty() {
        let read = says.body.iter().filter_map(|atom| arities.get_key_value(&atom.pred));
        let mut alone = Rules { rules: vec![says.clone()], ..Rules::default() };
        alone.arity.extend(read.map(|(q, arity)| (q.clone(), *arity)));
        alone.arity.insert(says.head.pred.clone(), 1);
        alone.check().ok()?;
    }
    Some(says)
}

/// The atoms of the rule that say which values of the variable `v` its atom `at` on a predicate reads. None of them reads one of the
/// predicates above this one, which was looked at last. `None` if there are no such atoms.
fn sayers(net: &Net, rule: &Rule, at: usize, v: usize) -> Option<Vec<Atom>> {
    let (before, after) = (&rule.body[..at], &rule.body[at + 1..]);
    let asking = &rule.body[at];
    let known = |atom: &&Atom| binds(atom) && !net.is_above(&atom.pred);
    // The atoms, in their order, that have a variable in common with `v`, directly or through others, and the tests on them.
    let connected = |atoms: Vec<&Atom>, through: &dyn Fn(usize) -> bool| -> Option<Vec<Atom>> {
        let mut vars = BTreeSet::from([v]);
        let mut taken = vec![false; atoms.len()];
        loop {
            let more = (0..atoms.len())
                .filter(|i| !taken[*i] && binds(atoms[*i]) && variables(atoms[*i]).any(|w| vars.contains(&w)))
                .collect::<Vec<_>>();
            if more.is_empty() {
                break;
            }
            for i in more {
                taken[i] = true;
                vars.extend(variables(atoms[i]).filter(|w| through(*w)));
            }
        }
        let mut bound = BTreeSet::new();
        let mut out = Vec::new();
        for (atom, taken) in atoms.into_iter().zip(taken) {
            if taken {
                bound.extend(variables(atom));
            } else if test_of(&atom.pred).is_none()
                || !variables(atom).all(|w| bound.contains(&w))
                || out.is_empty()
            {
                continue;
            }
            out.push(atom.clone());
        }
        (bound.contains(&v)).then_some(out)
    };
    let or_test = |atom: &&Atom| known(atom) || test_of(&atom.pred).is_some();
    if let Some(found) = connected(before.iter().filter(or_test).collect(), &|_| true) {
        return Some(found);
    }
    // All atoms before it together, if one of them computes the value: a number that another one excludes may have no code.
    let bound = before.iter().filter(|a| computed_of(&a.pred).is_some() || a.aggregate.is_some());
    let mut results =
        bound.filter_map(|a| if a.aggregate.is_some() { slots(a).last() } else { a.args.get(2) });
    if results.any(|s| *s == Slot::Var(v)) {
        return before.iter().all(|atom| !net.is_above(&atom.pred)).then(|| before.to_vec());
    }
    if !binds(asking) {
        return None;
    }
    // What other atoms bind besides says nothing here: only what is read of the atoms after it alone.
    let elsewhere: BTreeSet<usize> = before.iter().chain([asking]).flat_map(variables).collect();
    connected(after.iter().filter(or_test).collect(), &|w| !elsewhere.contains(&w))
}

/// How many values the column `j` of the predicate can have at most, by the rows of the tables that they come from. Those of a column in
/// `seen` are counted already.
fn most(net: &Net, rules: &Rules, p: &Symbol, j: usize, seen: &mut BTreeSet<(Symbol, usize)>) -> usize {
    if rules.given.contains(p) {
        return usize::MAX;
    }
    if !seen.insert((p.clone(), j)) {
        return 0;
    }
    if let Some(rows) = rules.tables.get(p) {
        return rows.len();
    }
    if let Some(most) = net.most.get(p) {
        return *most;
    }
    let own = net.defining(p);
    own.fold(0, |sum, rule| sum.saturating_add(values(net, rules, &rule.body, &rule.head.args[j], seen)))
}

/// The same for a slot of a rule with this body.
fn values(
    net: &Net,
    rules: &Rules,
    body: &[Atom],
    slot: &Slot,
    seen: &mut BTreeSet<(Symbol, usize)>,
) -> usize {
    if matches!(slot, Slot::Const(_)) {
        return 1;
    }
    // Every atom that binds it bounds it: the smallest table, or else the first of the others.
    let columns = body.iter().filter(|a| binds(a));
    let columns = columns.filter_map(|a| Some((&a.pred, a.args.iter().position(|s| s == slot)?)));
    let size = |(p, _): &(&Symbol, usize)| rules.tables.get(*p).map_or(usize::MAX, |rows| rows.len());
    columns.min_by_key(size).map_or(usize::MAX, |(p, j)| most(net, rules, p, j, seen))
}

/// The rules that say which values the atoms on `p` outside its own rules ask for at the argument `g`, how many these are at
/// most, and the constants among them. `None` if one of the atoms does not say it. (`p` was looked at last.)
fn supply(net: &Net, rules: &Rules, p: &Symbol, g: usize) -> Option<(Vec<Rule>, usize, Vec<Term>)> {
    let [of_asked, ..] = names(p, g);
    let (mut out, mut constants) = (Vec::new(), Vec::new());
    let (mut sum, mut seen) = (0_usize, BTreeSet::new());
    for rule in net.reading(p) {
        for (at, atom) in rule.body.iter().enumerate().filter(|(_, atom)| atom.pred == *p) {
            let slot = &atom.args[g];
            let v = match slot {
                Slot::Const(c) => {
                    constants.push(c.clone());
                    continue;
                }
                Slot::Var(v) => *v,
            };
            // Nothing says the variables of an aggregate's tuple, which stand nowhere else.
            let body = sayers(net, rule, at, v)?;
            sum = sum.saturating_add(values(net, rules, &body, slot, &mut seen));
            let rule = Rule { head: Atom::new(&of_asked, vec![slot.clone()]), body };
            if !out.contains(&rule) {
                out.push(rule);
            }
        }
    }
    constants.sort_by(canon_cmp);
    constants.dedup();
    sum = sum.saturating_add(constants.len());
    Some((out, sum, constants))
}

/// The best way so far to restrict a predicate.
struct Best {
    g: usize,
    /// How many values there are at most, and whether they come from the constants asked for.
    most: usize,
    by: bool,
    asks: Asks,
    /// The rules that say the values, and those that are constants.
    says: Vec<Rule>,
    constants: Vec<Term>,
    /// The new rules, if it recurs.
    form: Option<(Vec<Rule>, How)>,
}

/// The constants as a table of one column, those without a code left out: a number that a column of numbers cannot hold is in no row.
fn table(rules: &Rules, p: &Symbol, g: usize, constants: &[Term]) -> crate::engine::Rows {
    let mut constants: Vec<Term> = constants.iter().filter(|c| has_code(rules, p, g, c)).cloned().collect();
    constants.sort_by(canon_cmp);
    constants.dedup();
    Table::from(constants.into_iter().map(|c| vec![c]).collect::<Vec<_>>()).into()
}

/// The rules for the rows of `root` with one of the constants `asked` at an argument, or for all of its rows, that compute every
/// recursion below it only where its rows are read. `may` says of a predicate of which so many values at most are asked for whether
/// only a part of it is to be computed (`usize::MAX`: nobody knows how many, or for all). It is told of those that are given too, of which
/// that cannot be.
pub fn restrict(
    rules: &Rules,
    root: &Symbol,
    asked: Option<(usize, &[Term])>,
    may: &mut dyn FnMut(&Symbol, usize) -> bool,
) -> Result<Part, Whole> {
    let arity = *rules.arity.get(root).ok_or(Whole::Always)?;
    if rules.given.contains(root) {
        return Err(Whole::Now);
    }
    if rules.tables.contains_key(root) || asked.is_some_and(|(g, _)| g >= arity) {
        return Err(Whole::Always);
    }
    let needed = reached(&rules.rules, root);
    // A number that a column cannot hold, in a head: to compute the whole fails on the device, and the CPU does it. A part whose rules never come
    // to this head would only lack the row.
    let without_code = |atom: &Atom| {
        let mut slots = atom.args.iter().enumerate();
        slots.any(|(j, slot)| matches!(slot, Slot::Const(c) if !has_code(rules, &atom.pred, j, c)))
    };
    if rules.rules.iter().any(|r| needed.contains(&r.head.pred) && without_code(&r.head)) {
        return Err(Whole::Always);
    }
    let mut net = Net::default();
    rules.rules.iter().filter(|r| needed.contains(&r.head.pred)).for_each(|r| net.add(r.clone()));
    let mut out = Rules { rules: Vec::new(), wanted: None, ..rules.clone() };
    let derived: Vec<Symbol> = needed.iter().filter(|p| !rules.tables.contains_key(*p)).cloned().collect();
    // Each after those that it reads, and whether it recurs and whether it leads to one that does; one that is given may.
    let components = components(&derived, edges(&rules.rules));
    let own: BTreeSet<&Symbol> =
        edges(&rules.rules).filter(|(head, read)| head == read).map(|(p, _)| p).collect();
    let recurs: Vec<bool> =
        components.iter().map(|c| c.preds.len() > 1 || own.contains(&c.preds[0])).collect();
    let mut leads: Vec<bool> = Vec::with_capacity(components.len());
    for (c, component) in components.iter().enumerate() {
        let given = component.preds.iter().any(|p| rules.given.contains(p));
        leads.push(recurs[c] || given || component.after.iter().any(|d| leads[*d]));
    }

    let mut restricted: BTreeMap<Symbol, Restricted> = BTreeMap::new();
    let mut pred = root.clone();
    // What has only the constants asked for, or values that come from these; and whether a recursion may be restricted by them.
    let mut by_constants: BTreeSet<Symbol> =
        asked.map(|(g, _)| names(root, g)[0].clone()).into_iter().collect();
    let mut possible = false;
    for (c, component) in components.iter().enumerate().rev() {
        let [p] = &component.preds[..] else {
            if asked.is_some() && component.preds.contains(root) {
                return Err(Whole::Always);
            }
            continue;
        };
        if !leads[c] || (p == root && asked.is_none()) {
            continue;
        }
        let given = rules.given.contains(p);
        net.look_above(p);
        // By which argument, which rules say the values at it, and what is to be known of them. Fewer values are better, and among as many those
        // that the constants say.
        let mut best: Option<Best> = None;
        for g in 0..out.arity[p] {
            let mut ways: Vec<(Asks, Vec<Rule>, usize, Vec<Term>)> = Vec::new();
            match asked {
                Some((at, constants)) if p == root => {
                    if g != at {
                        continue;
                    }
                    ways.push((Asks::Which, Vec::new(), constants.len(), constants.to_vec()));
                }
                _ => {
                    let supply = supply(&net, &out, p, g);
                    ways.extend(supply.map(|(says, most, constants)| (Asks::Which, says, most, constants)));
                    ways.extend(for_any(&net, &out.arity, p, g).filter(|_| !given).map(|says| {
                        let all = says.body.is_empty();
                        let (asks, says) = if all { (Asks::All, vec![]) } else { (Asks::Any, vec![says]) };
                        (asks, says, 1, Vec::new())
                    }));
                }
            }
            for (asks, says, most, constants) in ways {
                let by = says.iter().flat_map(|r| &r.body).any(|atom| by_constants.contains(&atom.pred));
                let better = best.as_ref().is_none_or(|best| (most, !by) < (best.most, !best.by));
                if !better && (possible || !by) {
                    continue;
                }
                let form = if recurs[c] {
                    let Some(rules) = recursion(&net, &out.arity, p, g, asks) else { continue };
                    Some(rules)
                } else {
                    None
                };
                possible |= by && (recurs[c] || given);
                if better {
                    best = Some(Best { g, most, by, asks, says, constants, form });
                }
            }
        }
        let Some(Best { g, most, asks, says, constants, form, .. }) = best else {
            if p == root {
                return Err(Whole::Always);
            }
            may(p, usize::MAX);
            continue;
        };
        if p != root && (!may(p, most) || given) {
            // What is below it is not seen any more.
            possible = true;
            continue;
        }

        let [of_asked, from, part] = names(p, g);
        let types = rules.types.get(p);
        let mut declare = |q: &Symbol, columns: usize, types: Option<Vec<_>>| {
            out.arity.insert(q.clone(), columns);
            out.types.extend(types.map(|types| (q.clone(), types)));
        };
        declare(&part, rules.arity[p], types.cloned());
        declare(&of_asked, 1, types.map(|types| vec![types[g].clone()]));
        declare(&from, 2, types.map(|types| vec![types[g].clone(); 2]));
        let constants = (p == root || !constants.is_empty()).then(|| table(rules, p, g, &constants));
        if says.iter().flat_map(|r| &r.body).any(|atom| by_constants.contains(&atom.pred)) || p == root {
            by_constants.extend([of_asked.clone(), part.clone()]);
        }
        // One search may be for many values, and each of them is one that the rules for `p` ask of what is below.
        let values = match (asks, &says[..]) {
            (Asks::Any, [says]) => values(&net, &out, &says.body, &says.head.args[0], &mut BTreeSet::new()),
            _ => most,
        };
        net.most.insert(of_asked.clone(), values);
        // The rules for `p` are replaced, and all others read the part.
        let own = net.take(p);
        if asks != Asks::Which {
            net.ask_for_any(p, g);
        }
        net.rename(p, &part);
        let how = match form {
            Some((new, how)) => {
                new.into_iter().for_each(|rule| net.add(rule));
                Some(how)
            }
            None => {
                for mut rule in own {
                    rule.head.pred = part.clone();
                    rule.body.insert(0, Atom::new(&of_asked, vec![rule.head.args[g].clone()]));
                    asks.begin(&mut rule, &of_asked, g);
                    net.add(rule);
                }
                None
            }
        };
        if asks == Asks::All {
            // Nothing says them.
        } else if says.is_empty() {
            out.tables.insert(of_asked, constants.unwrap_or_default());
        } else {
            says.into_iter().for_each(|rule| net.add(rule));
            if let Some(constants) = constants {
                let written = Symbol::new(&format!("{of_asked}."));
                out.arity.insert(written.clone(), 1);
                out.types.extend(types.map(|types| (written.clone(), vec![types[g].clone()])));
                let [head, read] = [&of_asked, &written].map(|q| Atom::new(q, vec![Slot::Var(0)]));
                net.add(Rule { head, body: vec![read] });
                out.tables.insert(written, constants);
            }
        }
        if p == root {
            pred = part;
        }
        restricted.insert(p.clone(), Restricted { argument: g, how, most, any: asks != Asks::Which });
    }

    // Whether a recursion is restricted, and if constants were asked for, by these.
    let by = |p: &Symbol, r: &Restricted| asked.is_none() || by_constants.contains(&names(p, r.argument)[0]);
    if !restricted.iter().any(|(p, r)| r.how.is_some() && by(p, r)) {
        return Err(if possible { Whole::Now } else { Whole::Always });
    }
    // Nothing that nobody reads.
    out.rules = net.rules.into_iter().flatten().collect();
    let needed = reached(&out.rules, &pred);
    out.rules.retain(|r| needed.contains(&r.head.pred));
    out.tables.retain(|q, _| needed.contains(q));
    out.arity.retain(|q, _| needed.contains(q));
    out.types.retain(|q, _| needed.contains(q));
    out.given.retain(|q| needed.contains(q));
    out.computed.retain(|q| needed.contains(q));
    Ok(Part { rules: out, pred, restricted })
}
