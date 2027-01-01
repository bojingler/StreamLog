//! The translation of a model into rules of StreamLog.
//!
//! Each relation becomes a predicate `can_<type>_<relation>(T, O, K)`: by the tuples `T`, the user `K` has the relation to the object `O`. `or` becomes several clauses, `and` a
//! conjunction, `but not` a negated call, `from` and sets of users a recursion over the tuples. `frame.kl1` has what is the same for every model. `streamlog-fga rules` prints all of it.
//!
//! For the question who has a relation, a second predicate `named_…` keeps to the users that the tuples name: "everybody" stays `user:*`, and is not counted out. A user who is an
//! exception from an exception is named, too, and for that there is a third one, `spared_…`, where a model needs it.

use crate::model::{Allowed, Means, Model, Name, Relation};
use std::collections::{BTreeMap, BTreeSet, VecDeque};
use std::fmt::Write;

#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
enum Way {
    /// Has it.
    Can,
    /// Has it and is named.
    Named,
    /// Is named as one who has it not.
    Spared,
}

impl Way {
    fn text(self) -> &'static str {
        match self {
            Way::Can => "can",
            Way::Named => "named",
            Way::Spared => "spared",
        }
    }
}

struct Writer<'m> {
    model: &'m Model,
    /// The predicates of the relations.
    names: BTreeMap<(Way, &'m Name), String>,
    /// Those of the parts of definitions, by the place of the part in the memory.
    parts: BTreeMap<(Way, usize), String>,
    used: BTreeSet<String>,
    todo: VecDeque<(Way, &'m Relation)>,
    /// The relations with a `but not` in what they rest on.
    exceptions: BTreeSet<&'m Name>,
    out: String,
}

/// The program for this model.
pub fn program(model: &Model) -> String {
    let mut writer = Writer {
        model,
        names: BTreeMap::new(),
        parts: BTreeMap::new(),
        used: BTreeSet::new(),
        todo: VecDeque::new(),
        exceptions: exceptions(model),
        out: String::new(),
    };
    for way in [Way::Can, Way::Named] {
        for relation in model.relations.values() {
            writer.name(way, &relation.name);
        }
    }
    while let Some((way, relation)) = writer.todo.pop_front() {
        writer.relation(way, relation);
    }
    let mut text = format!("{}\n% The model.\n{}", include_str!("frame.kl1"), tables(model));
    for (pred, way) in [("may_be", Way::Can), ("is_named", Way::Named)] {
        let _ = writeln!(text, ":- proc {pred}(+string, +set(fact)).");
        for name in model.relations.keys() {
            let of = &writer.names[&(way, name)];
            let _ = writeln!(
                text,
                "{pred}(\"{name}\", T) :- S = tabled all(holding(\"{name}\", O, K) : {of}(T, O, K)), answer ! S, ready(0)."
            );
        }
        // Nobody asks for a relation that the model does not have; the checker wants to see that this is thought of.
        let _ = writeln!(text, "{pred}(_, _) :- answer ! {{}}, ready(0).");
    }
    text += ":- pred holds(+set(fact), -string, -string, -string).\n";
    for name in model.relations.keys() {
        let _ = writeln!(text, "holds(T, \"{name}\", O, K) :- {}(T, O, K).", writer.names[&(Way::Can, name)]);
    }
    text + &writer.out
}

fn exceptions(model: &Model) -> BTreeSet<&Name> {
    let has = |relation: &Relation| {
        let mut found = false;
        relation.means.each(&mut |means| found |= matches!(means, Means::Except(..)));
        found
    };
    let mut all: BTreeSet<&Name> = model.relations.values().filter(|r| has(r)).map(|r| &r.name).collect();
    loop {
        let rests =
            |r: &&Relation| !all.contains(&r.name) && model.parts(r).iter().any(|(n, _)| all.contains(n));
        let more: Vec<&Name> = model.relations.values().filter(rests).map(|r| &r.name).collect();
        if more.is_empty() {
            return all;
        }
        all.extend(more);
    }
}

/// What the model says, as far as it matters for finding the tuples.
fn tables(model: &Model) -> String {
    let (mut same, mut from, mut brackets, mut others) =
        (BTreeSet::new(), BTreeSet::new(), BTreeSet::new(), BTreeSet::new());
    for relation in model.relations.values() {
        let name = &relation.name;
        relation.means.each(&mut |means| match means {
            Means::Direct => {
                brackets.insert(format!("(\"{name}\")"));
            }
            Means::Same(other) => {
                same.insert(format!("(\"{name}\", \"{}#{other}\")", name.kind));
            }
            Means::From(other, tupleset) => {
                for kind in model.parents(&name.kind, other, tupleset) {
                    from.insert(format!(
                        "(\"{name}\", \"{}#{tupleset}\", \"{kind}\", \"{kind}#{other}\")",
                        name.kind
                    ));
                }
            }
            _ => {}
        });
        for allowed in &relation.allowed {
            if let Allowed::Those(other) = allowed {
                others.insert(format!("(\"{name}\", \"{other}\")"));
            }
        }
    }
    let table = |name: &str, columns: usize, rows: BTreeSet<String>| {
        let rows: Vec<String> = rows.into_iter().collect();
        format!(":- table {name}({}) = {{{}}}.\n", vec!["-string"; columns].join(", "), rows.join(", "))
    };
    table("brackets", 1, brackets)
        + &table("same", 2, same)
        + &table("others", 2, others)
        + &table("from", 4, from)
}

impl<'m> Writer<'m> {
    /// A name for a predicate that no other one has: types and relations may have signs that StreamLog's names do not have.
    fn fresh(&mut self, text: &str) -> String {
        let plain: String = text.chars().map(|c| if c.is_ascii_alphanumeric() { c } else { '_' }).collect();
        let mut name = plain.clone();
        let mut n = 1;
        while !self.used.insert(name.clone()) {
            n += 1;
            name = format!("{plain}_{n}");
        }
        name
    }

    /// The predicate of this relation, which is written in its turn.
    fn name(&mut self, way: Way, of: &Name) -> String {
        let relation = &self.model.relations[of];
        if let Some(name) = self.names.get(&(way, &relation.name)) {
            return name.clone();
        }
        let name = self.fresh(&format!("{}_{}_{}", way.text(), of.kind, of.relation));
        self.names.insert((way, &relation.name), name.clone());
        self.todo.push_back((way, relation));
        name
    }

    fn write(&mut self, comment: &str, pred: &str, bodies: &[String]) {
        let _ = write!(self.out, "\n% {comment}\n:- pred {pred}(+set(fact), -string, -string).\n");
        for body in bodies {
            let _ = writeln!(self.out, "{pred}(T, O, K) :- {body}.");
        }
    }

    fn relation(&mut self, way: Way, of: &'m Relation) {
        let pred = self.names[&(way, &of.name)].clone();
        let mut bodies = self.bodies(way, of, &of.means);
        if way != Way::Spared {
            bodies.push(format!("member(itself(\"{}\", O, K), T)", of.name));
        }
        self.write(&format!("{}: {}", of.name, of.text()), &pred, &bodies);
    }

    /// Whether anybody can be spared there.
    fn spares(&self, of: &Relation, means: &Means) -> bool {
        let has = |kind: &str, relation: &str| self.exceptions.contains(&Name::new(kind, relation));
        match means {
            Means::Direct => {
                of.allowed.iter().any(|a| matches!(a, Allowed::Those(n) if self.exceptions.contains(n)))
            }
            Means::Same(other) => has(&of.name.kind, other),
            Means::From(other, tupleset) => {
                self.model.parents(&of.name.kind, other, tupleset).iter().any(|kind| has(kind, other))
            }
            Means::Or(parts) | Means::And(parts) => parts.iter().any(|part| self.spares(of, part)),
            Means::Except(..) => true,
        }
    }

    /// The predicate for a part of a definition.
    fn part(&mut self, way: Way, of: &'m Relation, means: &'m Means) -> String {
        if let Means::Same(other) = means {
            return self.name(way, &Name::new(&of.name.kind, other)) + "(T, O, K)";
        }
        let key = (way, std::ptr::from_ref(means) as usize);
        if let Some(pred) = self.parts.get(&key) {
            return pred.clone() + "(T, O, K)";
        }
        let bodies = self.bodies(way, of, means);
        let pred = self.fresh(&format!("{}_{}_{}_part", way.text(), of.name.kind, of.name.relation));
        self.parts.insert(key, pred.clone());
        self.write(&format!("in {}: {}", of.name, of.written(means, false)), &pred, &bodies);
        pred + "(T, O, K)"
    }

    /// The bodies of the clauses for this definition.
    fn bodies(&mut self, way: Way, of: &'m Relation, means: &'m Means) -> Vec<String> {
        // What comes from another relation, if it can give anything.
        let gives = |writer: &Writer<'_>, name: &Name| way != Way::Spared || writer.exceptions.contains(name);
        let mut out = Vec::new();
        match means {
            Means::Direct => {
                let name = &of.name;
                if way != Way::Spared {
                    out.push(format!("member(at(\"{name}\", O, K), T)"));
                }
                if way == Way::Can && of.allowed.iter().any(|a| matches!(a, Allowed::All(_))) {
                    out.push(format!("member(at(\"{name}\", O, W), T), member(one(K, W), T)"));
                }
                for allowed in &of.allowed {
                    match allowed {
                        Allowed::Those(other) if gives(self, other) => {
                            let pred = self.name(way, other);
                            out.push(format!(
                                "member(by(\"{name}\", O, \"{other}\", G), T), {pred}(T, G, K)"
                            ));
                        }
                        _ => {}
                    }
                }
            }
            Means::Same(other) => {
                let other = Name::new(&of.name.kind, other);
                if gives(self, &other) {
                    out.push(self.name(way, &other) + "(T, O, K)");
                }
            }
            Means::From(other, tupleset) => {
                for kind in self.model.parents(&of.name.kind, other, tupleset) {
                    let other = Name::new(kind, other);
                    if gives(self, &other) {
                        let pred = self.name(way, &other);
                        out.push(format!(
                            "member(up(\"{}#{tupleset}\", O, \"{kind}\", P), T), {pred}(T, P, K)",
                            of.name.kind
                        ));
                    }
                }
            }
            Means::Or(parts) => out = parts.iter().flat_map(|part| self.bodies(way, of, part)).collect(),
            Means::And(parts) => match way {
                Way::Can => {
                    let all: Vec<String> = parts.iter().map(|part| self.part(way, of, part)).collect();
                    out.push(all.join(", "));
                }
                // Named by one of them, and `user:*` in the others counts for that user, too.
                Way::Named => {
                    for i in 0..parts.len() {
                        let mut all = vec![self.part(way, of, &parts[i])];
                        for (j, part) in parts.iter().enumerate() {
                            if i != j {
                                all.push(self.part(Way::Can, of, part));
                            }
                        }
                        out.push(all.join(", "));
                    }
                }
                Way::Spared => out = parts.iter().flat_map(|part| self.bodies(way, of, part)).collect(),
            },
            Means::Except(base, but) => {
                let has = self.part(Way::Can, of, but);
                match way {
                    Way::Can => out.push(format!("{}, not {has}", self.part(way, of, base))),
                    Way::Named => {
                        out.push(format!("{}, not {has}", self.part(way, of, base)));
                        if self.spares(of, but) {
                            let spared = self.part(Way::Spared, of, but);
                            out.push(format!("{spared}, {}, not {has}", self.part(Way::Can, of, base)));
                        }
                    }
                    Way::Spared => {
                        out = self.bodies(way, of, base);
                        let named = self.part(Way::Named, of, but);
                        out.push(format!("{named}, member(one(K, _), T), {}", self.part(Way::Can, of, base)));
                    }
                }
            }
        }
        out
    }
}
