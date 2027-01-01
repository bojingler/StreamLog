//! Questions to a store: may this user, who can, what can this user. The rules run in StreamLog and ask for the tuples they need; here these are looked up.

use crate::model::{Means, Model, Name};
use crate::reasons::{Node, Reasons, Why};
use crate::rules;
use crate::store::{Tuples, Who, kind_of};
use std::collections::{BTreeMap, BTreeSet};
use std::sync::{Arc, Mutex, MutexGuard, PoisonError};
use std::time::{Duration, Instant};
use streamlog_host::{Event, Options, Program, Run, Syntax, Value, View};

/// The rules of a model, compiled. Several threads may ask at the same time.
pub struct Rules {
    pub model: Arc<Model>,
    /// The file in which the model stands, for the reasons.
    file: String,
    /// For each relation with `X from Y` in it the tuplesets `Y`; and for each `X` the tuplesets by which it goes on to other objects.
    above: BTreeMap<String, BTreeSet<String>>,
    below: BTreeMap<String, BTreeSet<String>>,
    program: Program,
    /// Runs that wait for a question. One that failed does not come back.
    idle: Mutex<Vec<Run>>,
}

/// An answer takes some milliseconds. After this time something is wrong.
const PATIENCE: Duration = Duration::from_secs(30);

/// Who is asked about, as far as it matters for looking up tuples.
enum About<'a> {
    /// One user, who may also be named as everybody of that type.
    User(&'a Who),
    /// All of this type, or all sets by this relation.
    Kind(&'a str, Option<&'a str>),
}

fn locked<T>(mutex: &Mutex<T>) -> MutexGuard<'_, T> {
    mutex.lock().unwrap_or_else(PoisonError::into_inner)
}

/// `holding(relation, object, user)`
type Holding = (String, String, String);

impl Rules {
    pub fn new(model: Arc<Model>, file: &str) -> Result<Rules, String> {
        let text = rules::program(&model);
        let program = Program::from_text(&text, Syntax::Kl1).map_err(|e| {
            format!("the rules made from the model are wrong, which is a fault of this program: {e}")
        })?;
        program.prepare(&options()).map_err(|e| e.to_string())?;
        let (mut above, mut below) = (BTreeMap::new(), BTreeMap::new());
        for relation in model.relations.values() {
            relation.means.each(&mut |means| {
                let Means::From(other, set) = means else { return };
                let sets: &mut BTreeSet<String> = above.entry(relation.name.to_string()).or_default();
                sets.insert(set.clone());
                for kind in model.parents(&relation.name.kind, other, set) {
                    let sets: &mut BTreeSet<String> = below.entry(format!("{kind}#{other}")).or_default();
                    sets.insert(Name::new(&relation.name.kind, set).to_string());
                }
            });
        }
        Ok(Rules { model, file: file.into(), above, below, program, idle: Mutex::default() })
    }

    /// The type of the object, if this is a proper question.
    pub fn proper(&self, user: Option<&Who>, relation: &str, kind: &str) -> Result<Name, String> {
        if !self.model.kinds.iter().any(|k| k == kind) {
            return Err(format!("the model has no type `{kind}`"));
        }
        let name = Name::new(kind, relation);
        if !self.model.relations.contains_key(&name) {
            return Err(format!("the model has no relation `{name}`"));
        }
        if let Some(user) = user {
            if !self.model.kinds.iter().any(|k| k == user.kind()) {
                return Err(format!("the model has no type `{}`", user.kind()));
            }
            if let Some((_, of)) = user.those() {
                if !self.model.relations.contains_key(&of) {
                    return Err(format!("the model has no relation `{of}`"));
                }
            }
        }
        Ok(name)
    }

    /// Whether the user has the relation to the object.
    pub fn check(&self, tuples: &Tuples, user: &Who, relation: &str, object: &str) -> Result<bool, String> {
        let name = self.proper(Some(user), relation, kind_of(object)?)?;
        let aim = self.value("may", vec![name.to_string().into()])?;
        let found = self.ask("object", aim, &name, object, tuples, &About::User(user))?;
        Ok(found.iter().any(|(_, o, k)| o == object && k == user.text()))
    }

    /// The objects of this type to which the user has the relation.
    pub fn what(
        &self,
        tuples: &Tuples,
        user: &Who,
        relation: &str,
        kind: &str,
    ) -> Result<BTreeSet<String>, String> {
        let name = self.proper(Some(user), relation, kind)?;
        let aim = self.value("may", vec![name.to_string().into()])?;
        let found = self.ask("user", aim, &name, "", tuples, &About::User(user))?;
        Ok(found.into_iter().filter(|(_, _, k)| k == user.text()).map(|(_, object, _)| object).collect())
    }

    /// The users of this type, or the sets of them by this relation, that have the relation to the object; `user:*` stands for everybody and is not counted out.
    pub fn who(
        &self,
        tuples: &Tuples,
        object: &str,
        relation: &str,
        kind: &str,
        by: Option<&str>,
    ) -> Result<BTreeSet<String>, String> {
        let name = self.proper(None, relation, kind_of(object)?)?;
        if !self.model.kinds.iter().any(|k| k == kind) {
            return Err(format!("the model has no type `{kind}`"));
        }
        if by.is_some_and(|by| self.model.get(kind, by).is_none()) {
            return Err(format!("the model has no relation `{kind}#{}`", by.unwrap_or("")));
        }
        let aim = self.value("named", vec![name.to_string().into()])?;
        let found = self.ask("object", aim, &name, object, tuples, &About::Kind(kind, by))?;
        Ok(found.into_iter().filter(|(_, o, _)| o == object).map(|(_, _, user)| user).collect())
    }

    /// Everything that the user has among what the relation to the object rests on: relation and object.
    pub fn whole(
        &self,
        tuples: &Tuples,
        user: &Who,
        relation: &str,
        object: &str,
    ) -> Result<BTreeSet<Node>, String> {
        let name = self.proper(Some(user), relation, kind_of(object)?)?;
        let aim = self.value("whole", vec![])?;
        let found = self.ask("object", aim, &name, object, tuples, &About::User(user))?;
        let node = |(name, object, _): Holding| {
            let (kind, relation) = name.split_once('#')?;
            Some(Node { name: Name::new(kind, relation), object })
        };
        Ok(found.into_iter().filter(|(_, _, k)| k == user.text()).filter_map(node).collect())
    }

    fn value(&self, name: &str, parts: Vec<Value>) -> Result<Value, String> {
        self.program.construct(name, parts).map_err(|e| e.to_string())
    }

    fn fact<const N: usize>(&self, name: &str, parts: [&str; N]) -> Result<Value, String> {
        self.value(name, parts.into_iter().map(Value::from).collect())
    }

    fn place(&self, how: &str, relation: &str, object: &str) -> Result<Value, String> {
        self.value("place", vec![self.value(how, vec![])?, relation.into(), object.into()])
    }

    /// Puts a question, looks up what the rules ask for, and takes the answer.
    fn ask(
        &self,
        from: &str,
        aim: Value,
        name: &Name,
        object: &str,
        tuples: &Tuples,
        about: &About<'_>,
    ) -> Result<Vec<Holding>, String> {
        let until = Instant::now() + PATIENCE;
        // The places where the search begins, and what is known before it.
        let (mut places, mut first) = (Vec::new(), Vec::new());
        if from == "object" {
            places.push(self.place("users", &name.to_string(), object)?);
        }
        if let About::User(user) = about {
            if from == "user" {
                // What names the user; and a set of users has the relation by which it is one.
                let all = user.all().filter(|all| all != user.text());
                let everybody = all.iter().flat_map(|all| tuples.of(all));
                for tuple in tuples.of(user.text()).chain(everybody).filter(|t| t.user.those().is_none()) {
                    let relation = tuple.relation.to_string();
                    first.push(self.fact("at", [&relation, &tuple.object, user.text()])?);
                    places.push(self.place("sets", &relation, &tuple.object)?);
                }
                if let Some((object, of)) = user.those() {
                    places.push(self.place("sets", &of.to_string(), object)?);
                }
            }
            if let Some((object, of)) = user.those() {
                first.push(self.fact("itself", [&of.to_string(), object, user.text()])?);
            }
        }
        if let About::Kind(kind, Some(by)) = about {
            first.push(self.fact("sought", [&format!("{kind}#{by}")])?);
        }
        let mut question = vec![aim, set(places), set(first)];
        if from == "user" {
            question.insert(1, BTreeSet::from([name.to_string()]).into());
        }
        let mut next = Some(("ask", self.value(from, question)?));
        let mut answer = None;
        let idle = locked(&self.idle).pop();
        let run = match idle {
            Some(run) => {
                // It has told already that it waits.
                let (channel, value) = next.take().expect("the question");
                run.offer(channel, value).map_err(|e| e.to_string())?;
                run
            }
            None => self.program.start(options()).map_err(|e| e.to_string())?,
        };
        loop {
            match run.next(until.saturating_duration_since(Instant::now())) {
                Some(Event::Waiting) => {
                    if let Some(answer) = answer {
                        locked(&self.idle).push(run);
                        return Ok(answer);
                    }
                    let (channel, value) = next.take().ok_or("the rules wait, and nothing was asked for")?;
                    run.offer(channel, value).map_err(|e| e.to_string())?;
                }
                Some(Event::Output(channel, value)) if channel == "look" => {
                    let View::Set(places) = value.view() else { return Err(format!("no set: {value}")) };
                    let mut facts = Vec::new();
                    for place in places {
                        self.look_up(&place, tuples, about, &mut facts)?;
                    }
                    next = Some(("found", set(facts)));
                }
                Some(Event::Output(channel, value)) if channel == "answer" => {
                    let View::Set(all) = value.view() else { return Err(format!("no set: {value}")) };
                    let all: Result<Vec<Holding>, String> = all.map(|holding| three(&holding)).collect();
                    answer = Some(all?);
                }
                Some(Event::Note(_)) => {}
                None => return Err("the rules take too long".into()),
                Some(other) => return Err(format!("the rules came to an end: {other:?}")),
            }
        }
    }

    /// The tuples at this place, as facts for the rules.
    fn look_up(
        &self,
        place: &Value,
        tuples: &Tuples,
        about: &About<'_>,
        facts: &mut Vec<Value>,
    ) -> Result<(), String> {
        let (how, relation, object) = three(place)?;
        let (_, short) = relation.split_once('#').ok_or("a relation without its type")?;
        match &how[..] {
            "users" => {
                match about {
                    About::User(user) => {
                        let all = user.all();
                        let is = |name: &str| tuples.get(name, short, &object).is_some();
                        if user.those().is_none() && (is(user.text()) || all.as_deref().is_some_and(is)) {
                            facts.push(self.fact("at", [&relation, &object, user.text()])?);
                        }
                    }
                    About::Kind(kind, None) => {
                        for tuple in tuples.ones(short, &object).filter(|t| t.user.kind() == *kind) {
                            let user = &tuple.user;
                            facts.push(self.fact("at", [&relation, &object, user.text()])?);
                            if let Some(all) = user.all().filter(|all| all != user.text()) {
                                facts.push(self.fact("one", [user.text(), &all])?);
                            }
                        }
                    }
                    About::Kind(_, Some(_)) => {}
                }
                for tuple in tuples.those(short, &object) {
                    let (of, by) = tuple.user.those().expect("it is a set");
                    facts.push(self.fact("by", [&relation, &object, &by.to_string(), of])?);
                }
            }
            "above" => {
                let kind = kind_of(&object)?;
                for set in self.above.get(&relation).into_iter().flatten() {
                    let name = Name::new(kind, set).to_string();
                    for tuple in tuples.ones(set, &object) {
                        let parent = &tuple.user;
                        facts.push(self.fact("up", [&name, &object, parent.kind(), parent.text()])?);
                    }
                }
            }
            "selves" => facts.push(self.fact("itself", [&relation, &object, &format!("{object}#{short}")])?),
            "sets" => {
                for tuple in tuples.of(&format!("{object}#{short}")) {
                    facts.push(
                        self.fact("by", [&tuple.relation.to_string(), &tuple.object, &relation, &object])?,
                    );
                }
            }
            "below" => {
                let Some(sets) = self.below.get(&relation) else { return Ok(()) };
                for tuple in tuples.of(&object) {
                    let set = tuple.relation.to_string();
                    if sets.contains(&set) {
                        facts.push(self.fact("up", [&set, &tuple.object, tuple.user.kind(), &object])?);
                    }
                }
            }
            _ => return Err(format!("the rules ask for something unknown: {place}")),
        }
        Ok(())
    }

    /// Why the user has the relation to the object, or what is missing.
    pub fn why(&self, tuples: &Tuples, user: &Who, relation: &str, object: &str) -> Result<Why, String> {
        let has = self.whole(tuples, user, relation, object)?;
        let goal = Node { name: Name::new(kind_of(object)?, relation), object: object.into() };
        Reasons { model: &self.model, file: &self.file, tuples, user, has: &has }.why(&goal)
    }
}

/// Small relations, a question at a time: one thread is enough.
fn options() -> Options {
    Options::new().workers(1)
}

fn set(facts: Vec<Value>) -> Value {
    facts.into_iter().collect::<BTreeSet<Value>>().into()
}

/// A constructor with three parts, of which the first may be a constant.
fn three(value: &Value) -> Result<Holding, String> {
    let wrong = || format!("a value that is not known here: {value}");
    let View::Constructor(_, parts) = value.view() else { return Err(wrong()) };
    let parts: Vec<Value> = parts.collect();
    let text = |part: &Value| match part.view() {
        View::Text(text) => text.to_string(),
        _ => part.to_string(),
    };
    match &parts[..] {
        [a, b, c] => Ok((text(a), text(b), text(c))),
        _ => Err(wrong()),
    }
}
