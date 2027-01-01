//! Random models and tuples: the answers of the rules in StreamLog against a second evaluator, which follows OpenFGA's documents word by word and shares nothing with the program but the
//! text of the model. `FGA_MODELS` says how many models are tried.

use std::collections::{BTreeMap, BTreeSet};
use std::fmt;
use std::sync::Arc;
use streamlog_fga::ask::Rules;
use streamlog_fga::model::Model;
use streamlog_fga::store::{Tuples, Who};

// ------------------------------------------------------------------------------------------------ The second evaluator

#[derive(Clone, Debug)]
enum Def {
    This,
    Computed(&'static str),
    From(&'static str, &'static str),
    Or(Vec<Def>),
    And(Vec<Def>),
    ButNot(Box<Def>, Box<Def>),
}

#[derive(Clone, Debug)]
struct Rel {
    /// What may stand in a tuple: `user`, `user:*`, `group#a`.
    direct: Vec<String>,
    def: Def,
}

type Key = (&'static str, &'static str);
/// user, relation, object
type Fact = (String, &'static str, String);

#[derive(Clone, Debug, Default)]
struct World {
    relations: BTreeMap<Key, Rel>,
    tuples: BTreeSet<Fact>,
}

const TYPES: [&str; 5] = ["user", "bot", "group", "folder", "doc"];
const NAMES: [&str; 4] = ["a", "b", "c", "d"];

fn kind(object: &str) -> &'static str {
    let kind = object.split(':').next().unwrap();
    TYPES.into_iter().find(|t| *t == kind).unwrap()
}

/// What is listed for a relation to an object: who has it and is named, and who is named as an exception.
type Listed = (BTreeSet<String>, BTreeSet<String>);

impl World {
    /// "Check": whether `user` has the relation. What comes back to where it was is no.
    fn check(
        &self,
        user: &str,
        relation: &'static str,
        object: &str,
        path: &mut Vec<(String, String)>,
    ) -> bool {
        // A set of users has the relation by which it is one.
        if user == format!("{object}#{relation}") {
            return true;
        }
        let at = (object.to_string(), relation.to_string());
        if path.contains(&at) {
            return false;
        }
        path.push(at);
        let answer = self.fits(user, relation, object, &self.relations[&(kind(object), relation)].def, path);
        path.pop();
        answer
    }

    fn fits(
        &self,
        user: &str,
        relation: &'static str,
        object: &str,
        def: &Def,
        path: &mut Vec<(String, String)>,
    ) -> bool {
        match def {
            Def::This => {
                self.tuples.iter().filter(|(_, r, o)| *r == relation && o == object).any(|(u, _, _)| {
                    // The user herself, everybody of her type, or a set that she belongs to.
                    if u == user || (!user.contains('#') && *u == format!("{}:*", kind(user))) {
                        return true;
                    }
                    match u.split_once('#') {
                        Some((of, r)) => self.check(user, name(r), of, path),
                        None => false,
                    }
                })
            }
            Def::Computed(other) => self.check(user, other, object, path),
            Def::From(other, set) => self.parents(object, set).iter().any(|parent| {
                self.relations.contains_key(&(kind(parent), other)) && self.check(user, other, parent, path)
            }),
            Def::Or(all) => all.iter().any(|def| self.fits(user, relation, object, def, path)),
            Def::And(all) => all.iter().all(|def| self.fits(user, relation, object, def, path)),
            Def::ButNot(base, but) => {
                self.fits(user, relation, object, base, path) && !self.fits(user, relation, object, but, path)
            }
        }
    }

    /// Whether there is a way that goes over so many tuples at most, for models with nothing but `or`.
    fn within(&self, user: &str, relation: &'static str, object: &str, tuples: usize) -> bool {
        fn fits(
            world: &World,
            user: &str,
            relation: &'static str,
            object: &str,
            def: &Def,
            tuples: usize,
        ) -> bool {
            match def {
                Def::Computed(other) => world.within(user, other, object, tuples),
                Def::Or(all) => all.iter().any(|def| fits(world, user, relation, object, def, tuples)),
                _ if tuples == 0 => false,
                Def::This => {
                    let mut all = world.tuples.iter().filter(|(_, r, o)| *r == relation && o == object);
                    all.any(|(u, _, _)| match u.split_once('#') {
                        Some((of, r)) => world.within(user, name(r), of, tuples - 1),
                        None => u == user || (!user.contains('#') && *u == format!("{}:*", kind(user))),
                    })
                }
                Def::From(other, set) => world.parents(object, set).iter().any(|parent| {
                    world.relations.contains_key(&(kind(parent), other))
                        && world.within(user, other, parent, tuples - 1)
                }),
                Def::And(_) | Def::ButNot(..) => unreachable!("only `or`"),
            }
        }
        user == format!("{object}#{relation}")
            || fits(self, user, relation, object, &self.relations[&(kind(object), relation)].def, tuples)
    }

    fn parents(&self, object: &str, set: &str) -> Vec<String> {
        self.tuples.iter().filter(|(_, r, o)| *r == set && o == object).map(|(u, _, _)| u.clone()).collect()
    }

    /// "ListUsers": the named users of this type, or the sets by this relation.
    fn list(
        &self,
        relation: &'static str,
        object: &str,
        filter: (&str, Option<&str>),
        path: &mut Vec<(String, String)>,
    ) -> Listed {
        let mut out = Listed::default();
        if Some(relation) == filter.1 && kind(object) == filter.0 {
            out.0.insert(format!("{object}#{relation}"));
        }
        let at = (object.to_string(), relation.to_string());
        if path.contains(&at) {
            return out;
        }
        path.push(at);
        let (has, not) =
            self.list_def(relation, object, &self.relations[&(kind(object), relation)].def, filter, path);
        out.0.extend(has);
        out.1.extend(not);
        path.pop();
        out
    }

    fn list_def(
        &self,
        relation: &'static str,
        object: &str,
        def: &Def,
        filter: (&str, Option<&str>),
        path: &mut Vec<(String, String)>,
    ) -> Listed {
        let grants = |def: &Def, user: &str| {
            self.fits(user, relation, object, def, &mut vec![(object.into(), relation.into())])
        };
        let mut out = Listed::default();
        let mut add = |(has, not): Listed| {
            out.0.extend(has);
            out.1.extend(not);
        };
        match def {
            Def::This => {
                for (u, _, _) in self.tuples.iter().filter(|(_, r, o)| *r == relation && o == object) {
                    match u.split_once('#') {
                        Some((of, r)) => add(self.list(name(r), of, filter, path)),
                        None if filter.1.is_none() && kind(u) == filter.0 => {
                            add(([u.clone()].into(), [].into()))
                        }
                        None => {}
                    }
                }
            }
            Def::Computed(other) => add(self.list(other, object, filter, path)),
            Def::From(other, set) => {
                for parent in self.parents(object, set) {
                    if self.relations.contains_key(&(kind(&parent), *other)) {
                        add(self.list(other, &parent, filter, path));
                    }
                }
            }
            Def::Or(all) => {
                all.iter().for_each(|def| add(self.list_def(relation, object, def, filter, path)))
            }
            Def::And(all) => {
                let listed: Vec<Listed> =
                    all.iter().map(|def| self.list_def(relation, object, def, filter, path)).collect();
                // Named in one of them, and granted by all.
                for user in listed.iter().flat_map(|(has, _)| has) {
                    if all.iter().all(|def| grants(def, user)) {
                        add(([user.clone()].into(), [].into()));
                    }
                }
                listed.into_iter().for_each(|(_, not)| add(([].into(), not)));
            }
            Def::ButNot(base, but) => {
                let (has, not) = self.list_def(relation, object, base, filter, path);
                let (taken, spared) = self.list_def(relation, object, but, filter, path);
                for user in has.iter().chain(&spared).filter(|user| grants(base, user) && !grants(but, user))
                {
                    add(([user.clone()].into(), [].into()));
                }
                add(([].into(), not));
                let named = taken.into_iter().filter(|user| !user.ends_with(":*") && grants(base, user));
                add(([].into(), named.collect()));
            }
        }
        out
    }
}

fn name(relation: &str) -> &'static str {
    NAMES.into_iter().chain(["p"]).find(|n| *n == relation).unwrap()
}

// ------------------------------------------------------------------------------------------------ The text of a model

struct Shown<'a>(&'a Def, &'a [String], bool);

impl fmt::Display for Shown<'_> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        let join = |f: &mut fmt::Formatter<'_>, all: &[&Def], word: &str| {
            let text =
                all.iter().map(|def| Shown(def, self.1, true).to_string()).collect::<Vec<_>>().join(word);
            if self.2 { write!(f, "({text})") } else { f.write_str(&text) }
        };
        match self.0 {
            Def::This => write!(f, "[{}]", self.1.join(", ")),
            Def::Computed(other) => f.write_str(other),
            Def::From(other, set) => write!(f, "{other} from {set}"),
            Def::Or(all) => join(f, &all.iter().collect::<Vec<_>>(), " or "),
            Def::And(all) => join(f, &all.iter().collect::<Vec<_>>(), " and "),
            Def::ButNot(base, but) => join(f, &[base, but], " but not "),
        }
    }
}

impl World {
    fn text(&self) -> String {
        let mut text = String::from("model\n  schema 1.1\n");
        for kind in TYPES {
            text += &format!("type {kind}\n");
            let all: Vec<_> = self.relations.iter().filter(|((k, _), _)| *k == kind).collect();
            if !all.is_empty() {
                text += "  relations\n";
            }
            for ((_, name), rel) in all {
                text += &format!("    define {name}: {}\n", Shown(&rel.def, &rel.direct, false));
            }
        }
        text
    }
}

// ------------------------------------------------------------------------------------------------ Chance

struct Chance(u64);

/// Which operators a model uses.
#[derive(Clone, Copy, Debug, PartialEq)]
enum Style {
    Or,
    AndOr,
    All,
}

impl Chance {
    fn below(&mut self, n: usize) -> usize {
        self.0 ^= self.0 << 13;
        self.0 ^= self.0 >> 7;
        self.0 ^= self.0 << 17;
        (self.0 >> 20) as usize % n
    }

    fn one<T: Clone>(&mut self, all: &[T]) -> T {
        all[self.below(all.len())].clone()
    }

    /// `of` is the number of the relation: mostly it is defined by those before it, since others are often refused.
    fn def(&mut self, of: usize, style: Style, this: bool, depth: usize) -> Def {
        if depth > 0 && self.below(3) > 0 {
            let first = self.def(of, style, this, depth - 1);
            let second = Box::new(self.def(of, style, false, depth - 1));
            return match self.below(5) {
                2 if style != Style::Or => Def::And(vec![first, *second]),
                3 | 4 if style == Style::All => Def::ButNot(Box::new(first), second),
                _ if self.below(2) == 0 => Def::Or(vec![first, *second]),
                _ => Def::Or(vec![first, *second, self.def(of, style, false, depth - 1)]),
            };
        }
        match self.below(3) {
            _ if this => Def::This,
            0 if of > 0 => Def::Computed(NAMES[self.below(of)]),
            1 if self.below(8) == 0 => Def::Computed(self.one(&NAMES)),
            _ => Def::From(self.one(&NAMES), "p"),
        }
    }

    fn world(&mut self) -> World {
        let mut world = World::default();
        let style = self.one(&[Style::Or, Style::AndOr, Style::All, Style::All]);
        for kind in ["group", "folder", "doc"] {
            let parents = self.one(&[&["folder"][..], &["folder", "group"], &["doc", "folder"], &["doc"]]);
            let direct = parents.iter().map(|p| p.to_string()).collect();
            world.relations.insert((kind, "p"), Rel { direct, def: Def::This });
            for (i, name) in NAMES.into_iter().enumerate() {
                if self.below(12) == 0 {
                    continue;
                }
                let (this, depth) = (self.below(4) > 0, self.below(3));
                let def = self.def(i, style, this, depth);
                let mut direct: Vec<String> = Vec::new();
                if Shown(&def, &["~".into()], false).to_string().contains('~') {
                    let sets = format!("{}#{}", self.one(&["group", "folder", "doc"]), self.one(&NAMES));
                    for (text, one_in) in [("user", 1), ("user:*", 3), ("bot", 4), (&sets[..], 2)] {
                        if self.below(one_in) == 0 {
                            direct.push(text.into());
                        }
                    }
                }
                world.relations.insert((kind, name), Rel { direct, def });
            }
        }
        world
    }

    fn tuples(&mut self, world: &mut World) {
        let open: Vec<(Key, String)> =
            world.relations.iter().flat_map(|(k, rel)| rel.direct.iter().map(|d| (*k, d.clone()))).collect();
        for _ in 0..4 + self.below(40) {
            let ((kind, relation), direct) = self.one(&open);
            let user = match direct.split_once('#') {
                Some((of, r)) => format!("{of}:{}#{r}", self.below(3)),
                None if direct.ends_with('*') => direct,
                None => format!("{direct}:{}", self.below(3)),
            };
            world.tuples.insert((user, relation, format!("{kind}:{}", self.below(3))));
        }
    }
}

// ------------------------------------------------------------------------------------------------ The comparison

fn tuples(model: &Model, facts: &BTreeSet<Fact>) -> Tuples {
    let mut tuples = Tuples::default();
    for (i, (user, relation, object)) in facts.iter().enumerate() {
        tuples.add(model.tuple(user, relation, object, format!("t:{i}")).unwrap());
    }
    tuples
}

/// The tuples that the steps of a reason name.
fn named(facts: &BTreeSet<Fact>, steps: &[String]) -> BTreeSet<Fact> {
    let is = |i: usize| steps.iter().any(|step| step.contains(&format!("(t:{i})")));
    facts.iter().enumerate().filter(|(i, _)| is(*i)).map(|(_, fact)| fact.clone()).collect()
}

fn has_but_not(def: &Def) -> bool {
    match def {
        Def::ButNot(..) => true,
        Def::Or(all) | Def::And(all) => all.iter().any(has_but_not),
        _ => false,
    }
}

#[derive(Debug, Default)]
struct Seen {
    models: usize,
    refused: BTreeMap<String, usize>,
    yes: usize,
    no: usize,
    what: usize,
    who: usize,
    named: usize,
    only: usize,
    shortest: usize,
    gaps: usize,
}

fn compare(world: &World, seen: &mut Seen, chance: &mut Chance) {
    let text = world.text();
    let model = match Model::parse(&text, 1) {
        Ok(model) => Arc::new(model),
        Err(wrong) => {
            let why = [
                "nobody can",
                "by itself",
                "its own absence",
                "no relation",
                "has a relation",
                "not defined",
            ];
            let why = why
                .into_iter()
                .find(|why| wrong.why.contains(why))
                .unwrap_or_else(|| panic!("{wrong:?}\n{text}"));
            *seen.refused.entry(why.into()).or_default() += 1;
            return;
        }
    };
    seen.models += 1;
    let rules = Rules::new(model.clone(), "m").unwrap_or_else(|e| panic!("{e}\n{text}"));
    let monotone = !world.relations.values().any(|rel| has_but_not(&rel.def));
    let chain = monotone && !text.contains(" and ");
    for _ in 0..3 {
        let mut world = world.clone();
        chance.tuples(&mut world);
        let facts = tuples(&model, &world.tuples);
        let shown = || {
            let line =
                |(i, (user, relation, object)): (usize, &Fact)| format!("t:{i} {user} {relation} {object}\n");
            text.clone() + &world.tuples.iter().enumerate().map(line).collect::<String>()
        };
        let relations: Vec<Key> = world.relations.keys().copied().collect();
        let mut users: Vec<String> =
            ["user:0", "user:1", "user:2", "user:9", "user:*", "bot:0", "doc:1"].map(String::from).into();
        for _ in 0..3 {
            let (kind, relation) = chance.one(&relations);
            users.push(format!("{kind}:{}#{relation}", chance.below(3)));
        }
        for (kind, relation) in &relations {
            for user in &users {
                let who = Who::parse(user).unwrap();
                let mut all = BTreeSet::new();
                for object in (0..3).map(|i| format!("{kind}:{i}")) {
                    let expected = world.check(user, relation, &object, &mut vec![]);
                    let got = rules.check(&facts, &who, relation, &object).unwrap();
                    assert_eq!(got, expected, "{user} {relation} {object}\n{}", shown());
                    let why = rules
                        .why(&facts, &who, relation, &object)
                        .unwrap_or_else(|e| panic!("{e}\n{}", shown()));
                    assert_eq!(why.yes, expected);
                    *(if expected { &mut seen.yes } else { &mut seen.no }) += 1;
                    if !expected && chain {
                        gaps(&world, &model, &why.steps, (user, relation, &object), seen, &shown);
                    }
                    if expected {
                        reasons(
                            &world,
                            &why.steps,
                            (user, relation, &object),
                            (monotone, chain),
                            seen,
                            &shown,
                        );
                        all.insert(object);
                    }
                }
                let got = rules.what(&facts, &who, relation, kind).unwrap();
                assert_eq!(got, all, "{user} {relation} {kind}\n{}", shown());
                seen.what += 1;
            }
            let (of, by) = chance.one(&relations);
            for filter in [("user", None), ("bot", None), ("doc", None), (of, Some(by))] {
                let object = format!("{kind}:{}", chance.below(3));
                let (expected, _) = world.list(relation, &object, filter, &mut vec![]);
                let got = rules.who(&facts, &object, relation, filter.0, filter.1).unwrap();
                assert_eq!(got, expected, "who {relation} {object} {filter:?}\n{}", shown());
                seen.who += 1;
                seen.named += got.len();
            }
        }
    }
}

/// What a reason says is enough; where it says that it is the only one, nothing of it can be missing; and no fewer tuples would do.
fn reasons(
    world: &World,
    steps: &[String],
    (user, relation, object): (&str, &'static str, &str),
    (monotone, chain): (bool, bool),
    seen: &mut Seen,
    shown: &dyn Fn() -> String,
) {
    let used = named(&world.tuples, steps);
    let with = |tuples: BTreeSet<Fact>| {
        World { relations: world.relations.clone(), tuples }.check(user, relation, object, &mut vec![])
    };
    let say = || format!("{user} {relation} {object}\n{steps:#?}\n{}", shown());
    let only = steps.last().unwrap() == "there is no other reason";
    if monotone {
        assert!(with(used.clone()), "not enough: {}", say());
        let needed = used.iter().all(|fact| {
            let mut rest = world.tuples.clone();
            rest.remove(fact);
            !with(rest)
        });
        assert!(!only || needed, "not the only one: {}", say());
        seen.only += usize::from(only);
    }
    let length = steps.iter().filter(|step| step.contains("(t:")).count();
    if chain && (1..6).contains(&length) {
        assert!(world.within(user, relation, object, length), "longer than it says: {}", say());
        assert!(!world.within(user, relation, object, length - 1), "not a shortest one: {}", say());
        seen.shortest += 1;
    }
}

/// Where nothing but `or` is used, each tuple that is missing by the reason for a no would be enough for a yes.
fn gaps(
    world: &World,
    model: &Model,
    steps: &[String],
    (user, relation, object): (&str, &'static str, &str),
    seen: &mut Seen,
    shown: &dyn Fn() -> String,
) {
    for step in steps {
        // The user, or everybody of the type.
        let Some(rest) = step.trim_start().strip_prefix("no tuple gives ") else { continue };
        let (whom, rest) = rest.split_once(" `").unwrap();
        let (missing, at) = rest.split_once("` on ").unwrap();
        model.tuple(whom, missing, at, String::new()).unwrap_or_else(|e| panic!("{step}: {e}"));
        let mut more = world.clone();
        more.tuples.insert((whom.into(), name(missing), at.into()));
        let enough = more.check(user, relation, object, &mut vec![]);
        assert!(enough, "{step} would not do for {user} {relation} {object}\n{steps:#?}\n{}", shown());
        seen.gaps += 1;
    }
}

#[test]
fn random_models_mean_the_same_to_both() {
    let models = std::env::var("FGA_MODELS").ok().and_then(|n| n.parse().ok()).unwrap_or(15);
    let seed = std::env::var("FGA_SEED").ok().and_then(|n| n.parse().ok()).unwrap_or(20_270_101);
    let (mut chance, mut seen) = (Chance(seed), Seen::default());
    while seen.models < models {
        let world = chance.world();
        compare(&world, &mut seen, &mut chance);
    }
    println!("{seen:?}");
    assert!(
        seen.yes > models * 20
            && seen.no > models * 20
            && seen.named > models
            && seen.only > 0
            && seen.shortest > 0
            && seen.gaps > 0,
        "{seen:?}"
    );
}
