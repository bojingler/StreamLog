//! A store: a model, its tuples, and tests for both, as OpenFGA's command line reads them from
//! [`*.fga.yaml`](https://openfga.dev/docs/modeling/testing).

use crate::model::{Allowed, Model, Name, Wrong, wrong};
use crate::yaml::{self, Member, Node, Value};
use std::collections::{BTreeMap, HashMap};
use std::fmt;
use std::path::{Component, Path, PathBuf};
use std::sync::Arc;
use streamlog_apps_common::json::Json;

/// Who is named in a tuple or a question: `user:anne`, `user:*`, `group:eng#member`.
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct Who(String);

/// A name as OpenFGA has it: without blanks and `#`. The type ends at the first colon.
fn object(text: &str) -> Option<(&str, &str)> {
    let (kind, id) = text.split_once(':')?;
    let fine = |part: &str| {
        !part.is_empty() && !part.chars().any(|c| c.is_whitespace() || c.is_control() || c == '#')
    };
    (fine(kind) && fine(id)).then_some((kind, id))
}

impl Who {
    pub fn parse(text: &str) -> Result<Who, String> {
        let (of, relation) = text.split_once('#').map_or((text, None), |(of, r)| (of, Some(r)));
        let (_, id) = object(of).ok_or_else(|| {
            format!("`{text}` names nobody: expected `type:id`, `type:*` or `type:id#relation`")
        })?;
        let wrong = relation.is_some_and(|r| {
            id == "*" || r.is_empty() || r.contains([':', '#']) || r.contains(char::is_whitespace)
        });
        if wrong {
            Err(format!("`{text}` names nobody: that is no relation after `#`"))
        } else {
            Ok(Who(text.into()))
        }
    }

    pub fn text(&self) -> &str {
        &self.0
    }

    pub fn kind(&self) -> &str {
        self.0.split(':').next().unwrap_or("")
    }

    /// The object and its relation, of `group:eng#member`.
    pub fn those(&self) -> Option<(&str, Name)> {
        let (object, relation) = self.0.split_once('#')?;
        Some((object, Name::new(self.kind(), relation)))
    }

    pub fn is_all(&self) -> bool {
        self.0.split_once(':').is_some_and(|(_, id)| id == "*")
    }

    /// Everybody of this one's type, `user:*`, as which a tuple may name them, too. That holds for no `group:eng#member`.
    pub fn all(&self) -> Option<String> {
        (!self.0.contains('#')).then(|| format!("{}:*", self.kind()))
    }
}

impl fmt::Display for Who {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(&self.0)
    }
}

/// An object that a question or a tuple names, and its type.
pub fn kind_of(text: &str) -> Result<&str, String> {
    match object(text) {
        Some((kind, id)) if id != "*" => Ok(kind),
        _ => Err(format!("`{text}` is no object: expected `type:id`")),
    }
}

/// `user` has `relation` to `object`.
#[derive(Clone, Debug, PartialEq)]
pub struct Tuple {
    pub user: Who,
    pub relation: Name,
    pub object: String,
    /// The file and the line that says so.
    pub place: String,
}

impl Model {
    /// The tuple, if the model takes it.
    pub fn tuple(&self, user: &str, relation: &str, object: &str, place: String) -> Result<Tuple, String> {
        let user = Who::parse(user)?;
        let kind = kind_of(object)?;
        let relation = Name::new(kind, relation);
        let Some(defined) = self.relations.get(&relation) else {
            return Err(format!("the model has no relation `{relation}`"));
        };
        let fits = |allowed: &Allowed| match allowed {
            Allowed::One(kind) => user.kind() == kind && !user.is_all() && user.those().is_none(),
            Allowed::All(kind) => user.kind() == kind && user.is_all(),
            Allowed::Those(name) => user.those().is_some_and(|(_, of)| of == *name),
        };
        if !defined.allowed.iter().any(fits) {
            let allowed = if defined.allowed.is_empty() {
                "nobody directly".into()
            } else {
                let all: Vec<String> = defined.allowed.iter().map(Allowed::to_string).collect();
                all.join(", ")
            };
            return Err(format!("the model does not let `{user}` be `{relation}`: it allows {allowed}"));
        }
        Ok(Tuple { user, relation, object: object.into(), place })
    }
}

// ------------------------------------------------------------------------------------------------ The tuples, to be looked up

/// What the tuples say about one relation of one object.
#[derive(Clone, Default)]
struct Entry {
    ones: BTreeMap<String, u32>,
    /// `group:eng#member`
    those: BTreeMap<String, u32>,
}

/// The tuples, found by their object or by their user.
#[derive(Clone, Default)]
pub struct Tuples {
    all: Vec<Arc<Tuple>>,
    objects: HashMap<String, BTreeMap<String, Entry>>,
    users: HashMap<String, Vec<u32>>,
}

impl Tuples {
    /// Adds a tuple; one that is there already stays as it is.
    pub fn add(&mut self, tuple: Tuple) {
        let no = u32::try_from(self.all.len()).expect("fewer than 2^32 tuples");
        let entry = self.objects.entry(tuple.object.clone()).or_default();
        let entry = entry.entry(tuple.relation.relation.clone()).or_default();
        let users = if tuple.user.those().is_some() { &mut entry.those } else { &mut entry.ones };
        let user = tuple.user.text().to_string();
        if users.contains_key(&user) {
            return;
        }
        users.insert(user.clone(), no);
        self.users.entry(user).or_default().push(no);
        self.all.push(Arc::new(tuple));
    }

    pub fn len(&self) -> usize {
        self.all.len()
    }

    pub fn is_empty(&self) -> bool {
        self.all.is_empty()
    }

    fn entry(&self, relation: &str, object: &str) -> Option<&Entry> {
        self.objects.get(object)?.get(relation)
    }

    /// The tuple that says just this.
    pub fn get(&self, user: &str, relation: &str, object: &str) -> Option<&Tuple> {
        let entry = self.entry(relation, object)?;
        entry.ones.get(user).or_else(|| entry.those.get(user)).map(|no| &*self.all[*no as usize])
    }

    /// Those that name `type:id` or `type:*` for this relation to this object.
    pub fn ones(&self, relation: &str, object: &str) -> impl Iterator<Item = &Tuple> {
        let entry = self.entry(relation, object);
        entry.into_iter().flat_map(|entry| entry.ones.values()).map(|no| &*self.all[*no as usize])
    }

    /// Those that name `type:id#relation`.
    pub fn those(&self, relation: &str, object: &str) -> impl Iterator<Item = &Tuple> {
        let entry = self.entry(relation, object);
        entry.into_iter().flat_map(|entry| entry.those.values()).map(|no| &*self.all[*no as usize])
    }

    /// Those that name this user, written just so.
    pub fn of(&self, user: &str) -> impl Iterator<Item = &Tuple> {
        self.users.get(user).into_iter().flatten().map(|no| &*self.all[*no as usize])
    }
}

// ------------------------------------------------------------------------------------------------ The files

/// What a test expects, and where that stands.
#[derive(Clone, Debug)]
pub struct Expected<T> {
    pub relation: String,
    pub value: T,
    pub place: String,
}

#[derive(Clone, Debug)]
pub struct Check {
    pub users: Vec<String>,
    pub objects: Vec<String>,
    pub expected: Vec<Expected<bool>>,
}

#[derive(Clone, Debug)]
pub struct ListObjects {
    pub user: String,
    pub kind: String,
    pub expected: Vec<Expected<Vec<String>>>,
}

#[derive(Clone, Debug)]
pub struct ListUsers {
    pub object: String,
    /// The type, and the relation if sets of users are asked for.
    pub filter: (String, Option<String>),
    pub expected: Vec<Expected<Vec<String>>>,
}

#[derive(Clone, Debug)]
pub struct Test {
    pub name: String,
    /// Those that only this test has.
    pub tuples: Vec<Tuple>,
    pub checks: Vec<Check>,
    pub objects: Vec<ListObjects>,
    pub users: Vec<ListUsers>,
}

pub struct Store {
    pub name: String,
    pub model: Arc<Model>,
    /// The name of the file with the model.
    pub model_file: String,
    pub tuples: Tuples,
    pub tests: Vec<Test>,
}

/// Reads a store and the files that it names.
struct Files {
    /// As it was given, for messages.
    path: PathBuf,
    /// Files outside of the folder of the store are read, too.
    outside: bool,
}

/// A file, its name for messages and what is in it.
type File = (String, String);

fn at<T>(file: &str, result: Result<T, Wrong>) -> Result<T, String> {
    result.map_err(|Wrong { line, why }| format!("{file}:{line}: {why}"))
}

/// The name of the file alone, for reasons.
fn short(file: &str) -> &str {
    file.rsplit(['/', '\\']).next().unwrap_or(file)
}

fn read(path: &Path) -> Result<String, String> {
    std::fs::read_to_string(path).map_err(|e| format!("{}: {e}", path.display()))
}

impl Store {
    /// Reads the file, which may also be a model alone (`*.fga`). Files that it names have to lie in its folder or below, unless `outside` says otherwise.
    pub fn load(path: &Path, outside: bool) -> Result<Store, String> {
        let (name, text) = (path.display().to_string(), read(path)?);
        if path.extension().is_some_and(|end| end == "fga") {
            let model = Arc::new(at(&name, Model::parse(&text, 1))?);
            return Ok(Store {
                name: String::new(),
                model,
                model_file: short(&name).into(),
                tuples: Tuples::default(),
                tests: vec![],
            });
        }
        let files = Files { path: path.into(), outside };
        let root = at(&name, yaml::parse(&text))?;
        files.store(&name, &root)
    }
}

const STORE: [&str; 7] = ["name", "model", "model_file", "tuples", "tuple_file", "tuple_files", "tests"];
const TEST: [&str; 8] =
    ["name", "description", "tuples", "tuple_file", "tuple_files", "check", "list_objects", "list_users"];

/// The members of a mapping, of which each has to be known.
fn members<'a>(node: &'a Node, what: &str, known: &[&str]) -> Result<Members<'a>, Wrong> {
    let members = node.map(what)?;
    match members.iter().find(|member| !known.contains(&&member.key[..])) {
        Some(member) => wrong(member.line, format!("`{}` is not known in {what}", member.key)),
        None => Ok(Members { line: node.line, members }),
    }
}

struct Members<'a> {
    line: usize,
    members: &'a [Member],
}

impl<'a> Members<'a> {
    /// This member, if it is there and says something.
    fn get(&self, key: &str) -> Option<&'a Node> {
        self.members.iter().find(|m| m.key == key).map(|m| &m.value).filter(|n| n.value != Value::Nothing)
    }

    fn text(&self, key: &str) -> Result<Option<&'a str>, Wrong> {
        self.get(key).map(|node| node.text(key)).transpose()
    }

    fn needed(&self, key: &str) -> Result<&'a Node, Wrong> {
        self.get(key).map_or_else(|| wrong(self.line, format!("`{key}` is missing")), Ok)
    }

    fn list(&self, key: &str) -> Result<&'a [Node], Wrong> {
        self.get(key).map_or(Ok(&[]), |node| node.list(key))
    }

    /// `user`, or several `users`.
    fn one_or_more(&self, key: &str) -> Result<Vec<String>, Wrong> {
        let many = format!("{key}s");
        match (self.get(key), self.get(&many)) {
            (Some(one), None) => Ok(vec![one.text(key)?.to_string()]),
            (None, Some(all)) => texts(all, &many),
            (None, None) => wrong(self.line, format!("`{key}` is missing")),
            (Some(_), Some(all)) => wrong(all.line, format!("`{key}` and `{many}` exclude each other")),
        }
    }
}

fn texts(node: &Node, what: &str) -> Result<Vec<String>, Wrong> {
    node.list(what)?.iter().map(|item| Ok(item.text(what)?.to_string())).collect()
}

impl Files {
    /// The file that the store names.
    fn open(&self, line: usize, name: &str) -> Result<File, Wrong> {
        let inside = Path::new(name).components().try_fold(0_usize, |depth, part| match part {
            Component::Normal(_) => Some(depth + 1),
            Component::CurDir => Some(depth),
            Component::ParentDir => depth.checked_sub(1),
            _ => None,
        });
        if inside.is_none() && !self.outside {
            return wrong(
                line,
                format!(
                    "`{name}` lies outside of the folder of this file (--allow-external-files lets it be read)"
                ),
            );
        }
        let path = self.path.parent().unwrap_or(Path::new("")).join(name);
        let text = read(&path).map_err(|why| Wrong { line, why })?;
        Ok((path.display().to_string(), text))
    }

    fn store(&self, file: &str, root: &Node) -> Result<Store, String> {
        let root = at(file, members(root, "the store", &STORE))?;
        let (model, model_file) = match (root.get("model"), root.get("model_file")) {
            (Some(node), None) => match &node.value {
                Value::Block(text) => (at(file, Model::parse(text, node.line))?, file.to_string()),
                _ => return at(file, wrong(node.line, "`model` has to be a block of text after `|`")),
            },
            (None, Some(node)) => {
                let name = at(file, node.text("model_file"))?;
                if !name.ends_with(".fga") {
                    let why =
                        "only models in the modeling language (`*.fga`) can be read: no modules and no JSON";
                    return at(file, wrong(node.line, why));
                }
                let (name, text) = at(file, self.open(node.line, name))?;
                (at(&name, Model::parse(&text, 1))?, name)
            }
            (None, None) => return at(file, wrong(root.line, "`model` or `model_file` is missing")),
            (Some(_), Some(node)) => {
                return at(file, wrong(node.line, "`model` and `model_file` exclude each other"));
            }
        };
        let mut tuples = Tuples::default();
        self.tuples(file, &root, &model)?.into_iter().for_each(|tuple| tuples.add(tuple));
        let mut tests = Vec::new();
        for (i, node) in at(file, root.list("tests"))?.iter().enumerate() {
            tests.push(self.test(file, node, i, &model)?);
        }
        let name = at(file, root.text("name"))?.unwrap_or("").to_string();
        Ok(Store { name, model: Arc::new(model), model_file: short(&model_file).into(), tuples, tests })
    }

    /// The tuples of a store or of a test: those that stand there, and those of the files that it names.
    fn tuples(&self, file: &str, of: &Members<'_>, model: &Model) -> Result<Vec<Tuple>, String> {
        let mut out = Vec::new();
        for node in at(file, of.list("tuples"))? {
            out.push(at(file, tuple(file, node, model))?);
        }
        let mut names: Vec<(usize, &str)> = Vec::new();
        if let Some(node) = of.get("tuple_file") {
            names.push((node.line, at(file, node.text("tuple_file"))?));
        }
        for node in at(file, of.list("tuple_files"))? {
            names.push((node.line, at(file, node.text("tuple_files"))?));
        }
        for (line, name) in names {
            let (path, text) = at(file, self.open(line, name))?;
            match name.rsplit_once('.').map_or("", |(_, end)| end) {
                "yaml" | "yml" => {
                    let root = at(&path, yaml::parse(&text))?;
                    for node in at(&path, root.list("the file"))? {
                        out.push(at(&path, tuple(&path, node, model))?);
                    }
                }
                "json" => out.extend(json_tuples(&path, &text, model)?),
                "csv" => out.extend(at(&path, csv_tuples(&path, &text, model))?),
                _ => {
                    return at(
                        file,
                        wrong(line, format!("`{name}`: tuples are read from .yaml, .json and .csv")),
                    );
                }
            }
        }
        Ok(out)
    }

    fn test(&self, file: &str, node: &Node, i: usize, model: &Model) -> Result<Test, String> {
        let of = at(file, members(node, "a test", &TEST))?;
        let name = at(file, of.text("name"))?.map_or_else(|| format!("test {}", i + 1), str::to_string);
        let (mut checks, mut objects, mut users) = (Vec::new(), Vec::new(), Vec::new());
        // `context` is for conditions, and a model with conditions is refused.
        for node in at(file, of.list("check"))? {
            let known = ["user", "users", "object", "objects", "context", "assertions"];
            let of = at(file, members(node, "a check", &known))?;
            checks.push(Check {
                users: at(file, of.one_or_more("user"))?,
                objects: at(file, of.one_or_more("object"))?,
                expected: at(file, expected(file, &of, |node| node.truth("assertions")))?,
            });
        }
        for node in at(file, of.list("list_objects"))? {
            let of = at(file, members(node, "`list_objects`", &["user", "type", "context", "assertions"]))?;
            objects.push(ListObjects {
                user: at(file, of.needed("user").and_then(|n| n.text("user")))?.into(),
                kind: at(file, of.needed("type").and_then(|n| n.text("type")))?.into(),
                expected: at(file, expected(file, &of, |node| texts(node, "assertions")))?,
            });
        }
        for node in at(file, of.list("list_users"))? {
            let of =
                at(file, members(node, "`list_users`", &["object", "user_filter", "context", "assertions"]))?;
            let list = |node: &Node| match members(node, "the expected users", &["users"])?.get("users") {
                Some(all) => texts(all, "users"),
                None => Ok(vec![]),
            };
            users.push(ListUsers {
                object: at(file, of.needed("object").and_then(|n| n.text("object")))?.into(),
                filter: at(file, filter(&of))?,
                expected: at(file, expected(file, &of, list))?,
            });
        }
        Ok(Test { name, tuples: self.tuples(file, &of, model)?, checks, objects, users })
    }
}

fn filter(of: &Members<'_>) -> Result<(String, Option<String>), Wrong> {
    let node = of.needed("user_filter")?;
    let [one] = node.list("user_filter")? else {
        return wrong(node.line, "`user_filter` has to have one element, as OpenFGA wants it");
    };
    let one = members(one, "`user_filter`", &["type", "relation"])?;
    let kind = one.needed("type")?.text("type")?.to_string();
    Ok((kind, one.text("relation")?.map(str::to_string)))
}

fn expected<T>(
    file: &str,
    of: &Members<'_>,
    value: impl Fn(&Node) -> Result<T, Wrong>,
) -> Result<Vec<Expected<T>>, Wrong> {
    let one = |member: &Member| {
        let place = format!("{file}:{}", member.line);
        Ok(Expected { relation: member.key.clone(), value: value(&member.value)?, place })
    };
    of.needed("assertions")?.map("assertions")?.iter().map(one).collect()
}

fn tuple(file: &str, node: &Node, model: &Model) -> Result<Tuple, Wrong> {
    let of = members(node, "a tuple", &["user", "relation", "object", "condition"])?;
    if let Some(node) = of.get("condition") {
        return wrong(node.line, "a tuple with a condition: conditions are not supported");
    }
    let text = |key| of.needed(key).and_then(|node| node.text(key));
    let place = format!("{}:{}", short(file), node.line);
    model
        .tuple(text("user")?, text("relation")?, text("object")?, place)
        .map_err(|why| Wrong { line: node.line, why })
}

fn json_tuples(path: &str, text: &str, model: &Model) -> Result<Vec<Tuple>, String> {
    let Json::List(items) = Json::parse(text).map_err(|e| format!("{path}: {e}"))? else {
        return Err(format!("{path}: expected a list of tuples"));
    };
    let one = |(i, item): (usize, &Json)| {
        // JSON has no lines here, so the tuple is named by its number.
        let place = format!("{path}, tuple {}", i + 1);
        let Json::Object(all) = item else { return Err(format!("{place}: expected an object")) };
        for (key, value) in all {
            match &key[..] {
                "user" | "relation" | "object" => {}
                "condition" if *value == Json::Null => {}
                "condition" => return Err(format!("{place}: conditions are not supported")),
                _ => return Err(format!("{place}: `{key}` is not known in a tuple")),
            }
        }
        let text = |key| item.text_at(key).ok_or_else(|| format!("{place}: a text `{key}` is missing"));
        model
            .tuple(
                text("user")?,
                text("relation")?,
                text("object")?,
                format!("{}, tuple {}", short(path), i + 1),
            )
            .map_err(|why| format!("{place}: {why}"))
    };
    items.iter().enumerate().map(one).collect()
}

/// `user_type,user_id,user_relation,relation,object_type,object_id`, and two columns for conditions, which have to be empty.
fn csv_tuples(path: &str, text: &str, model: &Model) -> Result<Vec<Tuple>, Wrong> {
    let mut lines = text.strip_prefix('\u{feff}').unwrap_or(text).lines().enumerate();
    let Some((_, header)) = lines.next() else { return Ok(vec![]) };
    let header = cells(header, 1)?;
    let known = [
        "user_type",
        "user_id",
        "user_relation",
        "relation",
        "object_type",
        "object_id",
        "condition_name",
        "condition_context",
    ];
    if let Some(other) = header.iter().find(|name| !known.contains(&&name[..])) {
        return wrong(1, format!("`{other}` is no column of a file with tuples"));
    }
    let mut out = Vec::new();
    for (i, line) in lines.filter(|(_, line)| !line.trim().is_empty()) {
        let (no, cells) = (i + 1, cells(line, i + 1)?);
        if cells.len() != header.len() {
            return wrong(no, format!("{} cells for {} columns", cells.len(), header.len()));
        }
        let cell = |name: &str| header.iter().position(|h| h == name).map_or("", |at| &cells[at][..]);
        if !cell("condition_name").is_empty() || !cell("condition_context").is_empty() {
            return wrong(no, "a tuple with a condition: conditions are not supported");
        }
        let mut user = format!("{}:{}", cell("user_type"), cell("user_id"));
        if !cell("user_relation").is_empty() {
            user = format!("{user}#{}", cell("user_relation"));
        }
        let object = format!("{}:{}", cell("object_type"), cell("object_id"));
        let tuple = model.tuple(&user, cell("relation"), &object, format!("{}:{no}", short(path)));
        out.push(tuple.map_err(|why| Wrong { line: no, why })?);
    }
    Ok(out)
}

/// The cells of a line; one in quotes may have commas in it, and two quotation marks for one.
fn cells(line: &str, no: usize) -> Result<Vec<String>, Wrong> {
    let (mut out, mut rest) = (Vec::new(), line);
    loop {
        let (cell, after) = match rest.strip_prefix('"') {
            None => {
                let end = rest.find(',').unwrap_or(rest.len());
                (rest[..end].trim().to_string(), &rest[end..])
            }
            Some(mut inner) => {
                let mut cell = String::new();
                loop {
                    let Some(end) = inner.find('"') else {
                        return wrong(no, "a cell in quotes without its end on this line");
                    };
                    cell.push_str(&inner[..end]);
                    inner = &inner[end + 1..];
                    let Some(more) = inner.strip_prefix('"') else { break };
                    cell.push('"');
                    inner = more;
                }
                (cell, inner)
            }
        };
        out.push(cell);
        match after.strip_prefix(',') {
            Some(next) => rest = next,
            None if after.is_empty() => return Ok(out),
            None => return wrong(no, "expected a comma after the cell in quotes"),
        }
    }
}
