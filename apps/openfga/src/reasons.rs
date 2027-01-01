//! Why somebody may, and what is missing if not.
//!
//! What the user has comes from the rules in StreamLog. Here a shortest way is looked for that leads to it by the tuples and the definitions, and put into words; nothing is decided
//! again. If no such way is found for something that the rules say, one of both is wrong, and that is reported instead of a reason.

use crate::model::{Allowed, Means, Model, Name, Relation};
use crate::store::{Tuple, Tuples, Who};
use std::collections::{BTreeMap, BTreeSet, VecDeque};

/// A relation to an object.
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub struct Node {
    pub name: Name,
    pub object: String,
}

/// An answer with its reason.
#[derive(Clone, Debug, PartialEq)]
pub struct Why {
    pub yes: bool,
    /// The answer in one sentence.
    pub answer: String,
    /// The reason, a line for each step; what belongs to a step before it is indented.
    pub steps: Vec<String>,
}

pub struct Reasons<'a> {
    pub model: &'a Model,
    /// The file in which the model stands.
    pub file: &'a str,
    pub tuples: &'a Tuples,
    pub user: &'a Who,
    /// What the user has, as far as it can matter.
    pub has: &'a BTreeSet<Node>,
}

/// How a part of a definition is fulfilled.
#[derive(Clone)]
enum By<'a> {
    /// The user is the set of users with this relation to this object.
    Itself,
    /// A tuple names the user, or everybody.
    Named(&'a Tuple),
    /// A tuple names those who have a relation, and the user has it.
    Those(&'a Tuple, Node),
    Same(Node),
    /// A tuple names the object from which it comes.
    From(&'a Tuple, Node),
    All(&'a Means, Vec<By<'a>>),
    /// The first part, and the second does not hold.
    Except(&'a Means, Box<By<'a>>, &'a Means),
}

/// So many tuples, and so many definitions.
type Cost = (usize, usize);
/// For each node a way of least cost.
type Ways<'a> = BTreeMap<Node, (Cost, By<'a>)>;

/// What the user has, in the order in which it is looked at, and for each what rests on it.
struct Search<'a> {
    order: Vec<&'a Node>,
    above: BTreeMap<&'a Node, Vec<&'a Node>>,
}

/// So many steps a reason may have that is told.
const MOST_STEPS: usize = 200;
/// A longer explanation would not be read.
const MOST_LINES: usize = 120;
/// So many groups or parents of one object are looked into.
const MOST_ALIKE: usize = 8;

impl<'a> Reasons<'a> {
    pub fn why(&self, goal: &Node) -> Result<Why, String> {
        let yes = self.has.contains(goal);
        let word = if yes { "has" } else { "does not have" };
        let answer = format!("{} {word} `{}` on {}", self.user, goal.name.relation, goal.object);
        let mut steps = Vec::new();
        let search = self.search();
        let ways = self.ways(&search, &BTreeSet::new());
        if let Some(node) = self.has.iter().find(|node| !ways.contains_key(node)) {
            let what = format!("`{}` on {}", node.name.relation, node.object);
            return Err(format!(
                "the rules say that {} has {what}, and no reason is to be found: this is a fault of this program",
                self.user
            ));
        }
        if yes {
            let ((tuples, definitions), _) = ways[goal];
            if tuples + definitions > MOST_STEPS {
                steps.push(format!(
                    "the shortest reason goes over {tuples} tuples, which is too much to be told"
                ));
                return Ok(Why { yes, answer, steps });
            }
            self.tell(goal, &ways, &mut BTreeSet::new(), &mut steps);
            // The nodes of least cost first: then one look at each is mostly enough.
            let mut order: Vec<&Node> = self.has.iter().collect();
            order.sort_by_key(|node| ways[*node].0);
            let another = self.another(goal, &ways, &Search { order, ..search }, &mut Vec::new());
            steps.push(if another {
                "there are other reasons as well; this is a shortest one".into()
            } else {
                "there is no other reason".into()
            });
        } else {
            self.lacks(
                goal,
                &format!("`{}` on {}", goal.name.relation, goal.object),
                &ways,
                0,
                &mut BTreeSet::new(),
                &mut steps,
            );
            if steps.len() > MOST_LINES {
                steps.truncate(MOST_LINES);
                steps.push("… and more".into());
            }
        }
        Ok(Why { yes, answer, steps })
    }

    /// What rests on what, among that which the user has.
    fn search(&self) -> Search<'a> {
        let mut above: BTreeMap<&Node, Vec<&Node>> = BTreeMap::new();
        for node in self.has {
            self.relation(node).means.each(&mut |means| {
                let below = match means {
                    Means::Direct => self.those(node).into_iter().map(|(_, to)| to).collect(),
                    Means::Same(other) => vec![node.same(other)],
                    Means::From(other, set) => {
                        self.parents(node, other, set).into_iter().map(|(_, to)| to).collect()
                    }
                    _ => vec![],
                };
                for to in below.iter().filter_map(|to| self.has.get(to)) {
                    above.entry(to).or_default().push(node);
                }
            });
        }
        Search { order: self.has.iter().collect(), above }
    }

    fn relation(&self, node: &Node) -> &'a Relation {
        &self.model.relations[&node.name]
    }

    /// The tuples that name the user, or everybody of that type.
    fn names(&self, node: &Node) -> Vec<&'a Tuple> {
        if self.user.those().is_some() {
            return vec![];
        }
        let all = self.user.all().filter(|all| all != self.user.text());
        let names = [Some(self.user.text()), all.as_deref()];
        let get = |name| self.tuples.get(name, &node.name.relation, &node.object);
        names.into_iter().flatten().filter_map(get).collect()
    }

    /// The tuples that name all who have a relation, with that relation.
    fn those(&self, node: &Node) -> Vec<(&'a Tuple, Node)> {
        let set = |tuple: &'a Tuple| {
            let (object, name) = tuple.user.those()?;
            Some((tuple, Node { name, object: object.into() }))
        };
        self.tuples.those(&node.name.relation, &node.object).filter_map(set).collect()
    }

    fn parents(&self, node: &Node, relation: &str, tupleset: &str) -> Vec<(&'a Tuple, Node)> {
        let parent = |tuple: &'a Tuple| {
            let name = Name::new(tuple.user.kind(), relation);
            (tuple, Node { name, object: tuple.user.text().into() })
        };
        self.tuples.ones(tupleset, &node.object).map(parent).collect()
    }

    fn is_itself(&self, node: &Node) -> bool {
        self.user.those().is_some_and(|(object, name)| object == node.object && name == node.name)
    }

    /// Whether this part of a definition holds, by what the user has.
    fn holds(&self, node: &Node, means: &Means) -> bool {
        match means {
            Means::Direct => {
                !self.names(node).is_empty() || self.those(node).iter().any(|(_, to)| self.has.contains(to))
            }
            Means::Same(other) => self.has.contains(&node.same(other)),
            Means::From(other, set) => {
                self.parents(node, other, set).iter().any(|(_, to)| self.has.contains(to))
            }
            Means::Or(parts) => parts.iter().any(|part| self.holds(node, part)),
            Means::And(parts) => parts.iter().all(|part| self.holds(node, part)),
            Means::Except(base, but) => self.holds(node, base) && !self.holds(node, but),
        }
    }

    // -------------------------------------------------------------------------------------------- Why

    /// The ways to everything that the user has, without going over the nodes in `without`.
    fn ways(&self, search: &Search<'a>, without: &BTreeSet<&Node>) -> Ways<'a> {
        let mut ways = Ways::new();
        let mut todo: VecDeque<&Node> = search.order.iter().copied().collect();
        let mut waits: BTreeSet<&Node> = search.order.iter().copied().collect();
        while let Some(node) = todo.pop_front() {
            waits.remove(node);
            if without.contains(node) {
                continue;
            }
            let Some(found) = self.best(node, &ways) else { continue };
            if ways.get(node).is_none_or(|(cost, _)| found.0 < *cost) {
                ways.insert(node.clone(), found);
                // Whatever rests on it may be had for less now.
                for above in search.above.get(node).into_iter().flatten() {
                    if waits.insert(above) {
                        todo.push_back(above);
                    }
                }
            }
        }
        ways
    }

    fn best(&self, node: &Node, ways: &Ways<'a>) -> Option<(Cost, By<'a>)> {
        if self.is_itself(node) {
            return Some(((0, 1), By::Itself));
        }
        self.best_of(node, &self.relation(node).means, ways)
    }

    fn best_of(&self, node: &Node, means: &'a Means, ways: &Ways<'a>) -> Option<(Cost, By<'a>)> {
        let over = |node: Node, tuples: usize, by: &dyn Fn(Node) -> By<'a>| {
            let ((t, d), _) = ways.get(&node)?;
            Some(((t + tuples, d + 1), by(node)))
        };
        let least = |all: &mut dyn Iterator<Item = (Cost, By<'a>)>| all.min_by_key(|(cost, _)| *cost);
        match means {
            Means::Direct => {
                if let Some(tuple) = self.names(node).first() {
                    return Some(((1, 0), By::Named(tuple)));
                }
                least(
                    &mut self
                        .those(node)
                        .into_iter()
                        .filter_map(|(tuple, to)| over(to, 1, &|to| By::Those(tuple, to))),
                )
            }
            Means::Same(other) => over(node.same(other), 0, &By::Same),
            Means::From(other, set) => {
                let all = self.parents(node, other, set);
                least(&mut all.into_iter().filter_map(|(tuple, to)| over(to, 1, &|to| By::From(tuple, to))))
            }
            Means::Or(parts) => least(&mut parts.iter().filter_map(|part| self.best_of(node, part, ways))),
            Means::And(parts) => {
                let all: Vec<(Cost, By<'a>)> =
                    parts.iter().map(|part| self.best_of(node, part, ways)).collect::<Option<_>>()?;
                let cost = all.iter().fold((0, 1), |(t, d), ((a, b), _)| (t + a, d + b));
                Some((cost, By::All(means, all.into_iter().map(|(_, by)| by).collect())))
            }
            Means::Except(base, but) => {
                if self.holds(node, but) {
                    return None;
                }
                let ((t, d), by) = self.best_of(node, base, ways)?;
                Some(((t, d + 1), By::Except(means, Box::new(by), but)))
            }
        }
    }

    /// How many ways there are for this part, if `ways` says what can be had otherwise.
    fn count(&self, node: &Node, means: &Means, ways: &Ways<'_>) -> usize {
        let is = |node: &Node| ways.contains_key(node);
        match means {
            Means::Direct => {
                self.names(node).len() + self.those(node).iter().filter(|(_, to)| is(to)).count()
            }
            Means::Same(other) => usize::from(is(&node.same(other))),
            Means::From(other, set) => self.parents(node, other, set).iter().filter(|(_, to)| is(to)).count(),
            Means::Or(parts) => parts.iter().map(|part| self.count(node, part, ways)).sum(),
            Means::And(parts) => {
                parts.iter().map(|part| self.count(node, part, ways)).fold(1, usize::saturating_mul)
            }
            Means::Except(base, _) => self.count(node, base, ways),
        }
    }

    /// Whether there is another reason than the one that `ways` has: at one of its nodes there is a second way that does not come back to where it began.
    fn another(&self, node: &Node, ways: &Ways<'a>, search: &Search<'a>, before: &mut Vec<Node>) -> bool {
        before.push(node.clone());
        let without = self.ways(search, &before.iter().collect());
        let all = usize::from(self.is_itself(node)) + self.count(node, &self.relation(node).means, &without);
        let found =
            all > 1 || ways[node].1.nodes().into_iter().any(|next| self.another(next, ways, search, before));
        before.pop();
        found
    }

    /// The steps that lead to this, the first ones first.
    fn tell(&self, node: &Node, ways: &Ways<'a>, told: &mut BTreeSet<Node>, out: &mut Vec<String>) {
        if !told.insert(node.clone()) {
            return;
        }
        let (by, of) = (&ways[node].1, self.relation(node));
        self.tell_by(node, by, ways, told, out);
        let (what, place) = (&node.name.relation, self.place(of));
        let has = format!("{} has `{what}` on {}", self.user, node.object);
        match by {
            By::Named(_) | By::Itself => {}
            By::Those(tuple, _) => out.push(format!("so {has}, as one of {}", tuple.user)),
            By::Same(other) => {
                out.push(format!("so {has}: {place} gives it to whoever has `{}`", other.name.relation))
            }
            By::From(tuple, other) => out.push(format!(
                "so {has}: {place} gives it to whoever has `{}` on its `{}`",
                other.name.relation, tuple.relation.relation
            )),
            By::All(means, _) | By::Except(means, ..) => {
                out.push(format!("so {has}: {place} gives it by `{}`", of.written(means, false)));
            }
        }
    }

    fn place(&self, of: &Relation) -> String {
        format!("the definition ({}:{})", self.file, of.line)
    }

    fn tell_by(
        &self,
        node: &Node,
        by: &By<'a>,
        ways: &Ways<'a>,
        told: &mut BTreeSet<Node>,
        out: &mut Vec<String>,
    ) {
        match by {
            By::Itself => out.push(format!(
                "{} is itself everybody with `{}` on {}",
                self.user, node.name.relation, node.object
            )),
            By::Named(tuple) => out.push(said(tuple)),
            By::Those(tuple, to) => {
                self.tell(to, ways, told, out);
                out.push(said(tuple));
            }
            By::Same(to) => self.tell(to, ways, told, out),
            By::From(tuple, to) => {
                self.tell(to, ways, told, out);
                out.push(format!(
                    "{} is a `{}` of {} ({})",
                    tuple.user, tuple.relation.relation, node.object, tuple.place
                ));
            }
            By::All(_, all) => all.iter().for_each(|by| self.tell_by(node, by, ways, told, out)),
            By::Except(_, by, but) => {
                self.tell_by(node, by, ways, told, out);
                let text = self.relation(node).written(but, false);
                out.push(format!("{} does not have `{text}` on {}", self.user, node.object));
            }
        }
    }

    // -------------------------------------------------------------------------------------------- Why not

    /// The definition of what is missing, and then what it lacks. `lead` says that it is missing.
    fn lacks(
        &self,
        node: &Node,
        lead: &str,
        ways: &Ways<'a>,
        depth: usize,
        told: &mut BTreeSet<Node>,
        out: &mut Vec<String>,
    ) {
        let (of, begin) = (self.relation(node), "  ".repeat(depth));
        if !told.insert(node.clone()) {
            out.push(format!("{begin}{lead}, as said above"));
        } else if depth > 0 && of.means == Means::Direct && self.those(node).is_empty() {
            out.push(format!(
                "{begin}{lead}: no tuple says so (defined as `{}`, {}:{})",
                of.text(),
                self.file,
                of.line
            ));
        } else {
            out.push(format!("{begin}{lead} (defined as `{}`, {}:{}):", of.text(), self.file, of.line));
            self.lacks_part(node, &of.means, ways, depth + 1, told, out);
        }
    }

    fn lacks_part(
        &self,
        node: &Node,
        means: &'a Means,
        ways: &Ways<'a>,
        depth: usize,
        told: &mut BTreeSet<Node>,
        out: &mut Vec<String>,
    ) {
        if out.len() > MOST_LINES {
            return;
        }
        let (begin, user, of) = ("  ".repeat(depth), self.user, self.relation(node));
        let mut alike =
            |all: Vec<(&'a Tuple, Node)>, out: &mut Vec<String>, line: &dyn Fn(&Tuple) -> String| {
                for (tuple, to) in all.iter().take(MOST_ALIKE) {
                    if self.model.relations.contains_key(&to.name) {
                        self.lacks(to, &line(tuple), ways, depth, told, out);
                    } else {
                        out.push(format!("{begin}{}", line(tuple)));
                    }
                }
                if all.len() > MOST_ALIKE {
                    out.push(format!("{begin}… and {} more of this kind", all.len() - MOST_ALIKE));
                }
            };
        match means {
            Means::Direct => {
                let what = format!("`{}` on {}", node.name.relation, node.object);
                let named = |allowed: &Allowed| match allowed {
                    Allowed::One(kind) => user.kind() == kind && user.those().is_none() && !user.is_all(),
                    Allowed::All(kind) => user.kind() == kind && user.is_all(),
                    Allowed::Those(name) => user.those().is_some_and(|(_, of)| of == *name),
                };
                let all = |allowed: &Allowed| matches!(allowed, Allowed::All(kind) if user.kind() == kind && user.those().is_none());
                out.push(if of.allowed.iter().any(named) {
                    format!("{begin}no tuple gives {user} {what}")
                } else if of.allowed.iter().any(all) {
                    format!("{begin}no tuple gives {}:* {what}", user.kind())
                } else {
                    let text = of.written(means, false);
                    format!("{begin}no tuple may give {user} {what}: {text} does not allow it")
                });
                let line = |tuple: &Tuple| {
                    let what = tuple.user.those().map_or(String::new(), |(_, of)| of.relation);
                    format!("{}, but {user} does not have that `{what}`", said(tuple))
                };
                alike(self.those(node), out, &line);
            }
            Means::Same(other) => {
                let lead = format!("{user} does not have `{other}` on {}", node.object);
                self.lacks(&node.same(other), &lead, ways, depth, told, out);
            }
            Means::From(other, set) => {
                let all = self.parents(node, other, set);
                if all.is_empty() {
                    out.push(format!(
                        "{begin}{} has no `{set}` from which `{other}` could come",
                        node.object
                    ));
                }
                let line = |tuple: &Tuple| {
                    let parent = &tuple.user;
                    let what = if self.model.get(parent.kind(), other).is_some() {
                        format!("{user} does not have `{other}` there")
                    } else {
                        format!("`{}` has no relation `{other}`", parent.kind())
                    };
                    format!("{parent} is a `{set}` of {} ({}), but {what}", node.object, tuple.place)
                };
                alike(all, out, &line);
            }
            Means::Or(parts) => {
                parts.iter().for_each(|part| self.lacks_part(node, part, ways, depth, told, out));
            }
            Means::And(parts) => {
                out.push(format!("{begin}all of this is needed: `{}`", of.written(means, false)));
                for part in parts {
                    if self.holds(node, part) {
                        out.push(format!("{begin}  `{}` is fulfilled", of.written(part, false)));
                    } else {
                        self.lacks_part(node, part, ways, depth + 1, told, out);
                    }
                }
            }
            Means::Except(base, but) => {
                let taken = self.best_of(node, but, ways);
                let text = of.written(but, false);
                if self.holds(node, base) {
                    out.push(format!(
                        "{begin}`{}` is fulfilled, but `{text}` takes it away:",
                        of.written(base, false)
                    ));
                } else {
                    self.lacks_part(node, base, ways, depth, told, out);
                    if taken.is_some() {
                        out.push(format!("{begin}and `{text}` would take it away all the same:"));
                    }
                }
                if let Some((_, by)) = taken {
                    let mut steps = Vec::new();
                    self.tell_by(node, &by, ways, &mut BTreeSet::new(), &mut steps);
                    out.extend(steps.into_iter().map(|step| format!("{begin}  {step}")));
                }
            }
        }
    }
}

impl Node {
    /// Another relation to the same object.
    fn same(&self, relation: &str) -> Node {
        Node { name: Name::new(&self.name.kind, relation), object: self.object.clone() }
    }
}

impl By<'_> {
    /// What it rests on.
    fn nodes(&self) -> Vec<&Node> {
        match self {
            By::Itself | By::Named(_) => vec![],
            By::Those(_, node) | By::Same(node) | By::From(_, node) => vec![node],
            By::All(_, all) => all.iter().flat_map(By::nodes).collect(),
            By::Except(_, by, _) => by.nodes(),
        }
    }
}

/// What a tuple says.
fn said(tuple: &Tuple) -> String {
    let what = format!("`{}` on {} ({})", tuple.relation.relation, tuple.object, tuple.place);
    match tuple.user.those() {
        Some((object, of)) => format!("everybody with `{}` on {object} has {what}", of.relation),
        None if tuple.user.is_all() => format!("everybody of the type `{}` has {what}", tuple.user.kind()),
        None => format!("{} has {what}", tuple.user),
    }
}
