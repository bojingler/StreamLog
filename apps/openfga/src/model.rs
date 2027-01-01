//! OpenFGA's [modeling language](https://openfga.dev/docs/configuration-language): a reader, and the rules by which OpenFGA accepts or refuses a model.
//! Both are written after its documents, [its grammar](https://github.com/openfga/language) and the checks of its server.
//!
//! What this reader does not know it refuses, with the line: conditions and modules above all.

use std::collections::{BTreeMap, BTreeSet};
use std::fmt;

/// What is wrong, and in which line.
#[derive(Clone, Debug, PartialEq)]
pub struct Wrong {
    pub line: usize,
    pub why: String,
}

pub fn wrong<T>(line: usize, why: impl Into<String>) -> Result<T, Wrong> {
    Err(Wrong { line, why: why.into() })
}

/// A relation of a type: `document#viewer`.
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct Name {
    pub kind: String,
    pub relation: String,
}

impl Name {
    pub fn new(kind: &str, relation: &str) -> Name {
        Name { kind: kind.into(), relation: relation.into() }
    }
}

impl fmt::Display for Name {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "{}#{}", self.kind, self.relation)
    }
}

/// Whom a tuple may name directly.
#[derive(Clone, Debug, PartialEq)]
pub enum Allowed {
    /// `user`
    One(String),
    /// `user:*`
    All(String),
    /// `group#member`
    Those(Name),
}

/// Who has a relation.
#[derive(Clone, Debug, PartialEq)]
pub enum Means {
    /// Whom a tuple names: the brackets.
    Direct,
    /// Who has another relation to the same object.
    Same(String),
    /// Who has the relation to an object that this one names by the tupleset: `viewer from parent`.
    From(String, String),
    Or(Vec<Means>),
    And(Vec<Means>),
    /// The first but not the second.
    Except(Box<Means>, Box<Means>),
}

#[derive(Clone, Debug)]
pub struct Relation {
    pub name: Name,
    pub line: usize,
    pub allowed: Vec<Allowed>,
    pub means: Means,
}

/// A model that OpenFGA would take, and whose `but not` has one meaning for everybody.
#[derive(Clone, Debug)]
pub struct Model {
    /// The types in their order.
    pub kinds: Vec<String>,
    /// By type and name.
    pub relations: BTreeMap<Name, Relation>,
}

impl fmt::Display for Allowed {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Allowed::One(kind) => f.write_str(kind),
            Allowed::All(kind) => write!(f, "{kind}:*"),
            Allowed::Those(name) => write!(f, "{name}"),
        }
    }
}

impl Relation {
    /// The definition, written as in the model.
    pub fn text(&self) -> String {
        self.written(&self.means, false)
    }

    pub fn written(&self, means: &Means, inner: bool) -> String {
        let all = |parts: &[Means], word: &str| {
            parts.iter().map(|part| self.written(part, true)).collect::<Vec<_>>().join(word)
        };
        let text = match means {
            Means::Direct => {
                let allowed: Vec<String> = self.allowed.iter().map(Allowed::to_string).collect();
                return format!("[{}]", allowed.join(", "));
            }
            Means::Same(relation) => return relation.clone(),
            Means::From(relation, tupleset) => return format!("{relation} from {tupleset}"),
            Means::Or(parts) => all(parts, " or "),
            Means::And(parts) => all(parts, " and "),
            Means::Except(base, but) => {
                format!("{} but not {}", self.written(base, true), self.written(but, true))
            }
        };
        if inner { format!("({text})") } else { text }
    }
}

// ------------------------------------------------------------------------------------------------ The words

#[derive(Clone, Debug, PartialEq)]
enum Token<'a> {
    Word(&'a str),
    /// `:`, `#`, `*`, `,`, `[`, `]`, `(`, `)`, and whatever does not belong to the language
    Sign(char),
    /// The end of a line, and of the text.
    End,
}

/// The line without its comment, which begins with a `#` at the beginning of the line or after a blank.
fn without_comment(line: &str) -> &str {
    if line.trim_start().starts_with('#') {
        return "";
    }
    line.find(" #").map_or(line, |at| &line[..at])
}

/// A name: what an identifier of the language may be.
fn in_a_word(c: char) -> bool {
    c.is_ascii_alphanumeric() || matches!(c, '_' | '-' | '/' | '.')
}

fn tokens(text: &str, first: usize) -> Result<Vec<(usize, Token<'_>)>, Wrong> {
    let mut out = Vec::new();
    let mut brackets = 0;
    for (i, line) in text.lines().enumerate() {
        let no = first + i;
        let mut rest = without_comment(line).trim();
        if rest.is_empty() {
            continue;
        }
        while let Some(c) = rest.chars().next() {
            let length = match c {
                ':' | '#' | '*' | ',' | '[' | ']' | '(' | ')' => {
                    out.push((no, Token::Sign(c)));
                    match c {
                        '[' => brackets += 1,
                        ']' => brackets -= 1,
                        _ => {}
                    }
                    1
                }
                c if in_a_word(c) => {
                    let end = rest.find(|c| !in_a_word(c)).unwrap_or(rest.len());
                    out.push((no, Token::Word(&rest[..end])));
                    end
                }
                // No sign of the language: the reader refuses it where it comes to it.
                c => {
                    out.push((no, Token::Sign(c)));
                    c.len_utf8()
                }
            };
            rest = rest[length..].trim_start();
        }
        // The brackets may go over several lines, and nothing else may.
        if brackets <= 0 {
            out.push((no, Token::End));
        }
    }
    let last = first + text.lines().count();
    out.push((last.max(first + 1) - 1, Token::End));
    Ok(out)
}

// ------------------------------------------------------------------------------------------------ The reader

struct Reader<'a> {
    tokens: Vec<(usize, Token<'a>)>,
    at: usize,
}

/// Words that no relation and no type can have as its name.
const KEYWORDS: [&str; 10] =
    ["define", "relations", "or", "and", "but", "from", "with", "condition", "self", "this"];
/// Parentheses may lie in each other so deep.
const DEEPEST: usize = 32;

impl<'a> Reader<'a> {
    fn line(&self) -> usize {
        self.tokens[self.at.min(self.tokens.len() - 1)].0
    }

    fn peek(&self) -> Token<'a> {
        self.tokens.get(self.at).map_or(Token::End, |(_, token)| token.clone())
    }

    fn next(&mut self) -> Token<'a> {
        let token = self.peek();
        self.at += 1;
        token
    }

    fn done(&self) -> bool {
        self.tokens[self.at.min(self.tokens.len())..].iter().all(|(_, token)| *token == Token::End)
    }

    fn sign(&mut self, sign: char) -> bool {
        let there = self.peek() == Token::Sign(sign);
        self.at += usize::from(there);
        there
    }

    fn word(&mut self, word: &str) -> bool {
        let there = self.peek() == Token::Word(word);
        self.at += usize::from(there);
        there
    }

    fn unexpected<T>(&self, expected: &str) -> Result<T, Wrong> {
        // A word of the next line is no news: the one that is missing belongs to the line before.
        let found = match self.peek() {
            Token::Word(word) => format!("`{word}`"),
            Token::Sign(sign) => format!("`{sign}`"),
            Token::End => "the end of the line".into(),
        };
        wrong(self.line(), format!("expected {expected}, found {found}"))
    }

    fn need(&mut self, sign: char) -> Result<(), Wrong> {
        if self.sign(sign) { Ok(()) } else { self.unexpected(&format!("`{sign}`")) }
    }

    fn end(&mut self) -> Result<(), Wrong> {
        if self.peek() == Token::End {
            self.at += 1;
            Ok(())
        } else {
            self.unexpected("the end of the line")
        }
    }

    fn name(&mut self, what: &str) -> Result<String, Wrong> {
        match self.peek() {
            Token::Word(word) if KEYWORDS.contains(&word) => {
                wrong(self.line(), format!("`{word}` is a word of the language and no name of {what}"))
            }
            Token::Word(word) => {
                self.at += 1;
                Ok(word.to_string())
            }
            _ => self.unexpected(&format!("the name of {what}")),
        }
    }

    fn model(&mut self) -> Result<(Vec<String>, Vec<Relation>), Wrong> {
        if self.peek() == Token::Word("module") {
            return wrong(self.line(), "modules are not supported: this reads models that stand in one file");
        }
        if !self.word("model") {
            return self.unexpected("`model`");
        }
        self.end()?;
        if !self.word("schema") {
            return self.unexpected("`schema`");
        }
        match self.next() {
            Token::Word("1.1" | "1.2") => self.end()?,
            _ => {
                self.at -= 1;
                return wrong(self.line(), "only the schemas 1.1 and 1.2 are known");
            }
        }
        let (mut kinds, mut relations) = (Vec::new(), Vec::new());
        while !self.done() {
            match self.peek() {
                Token::Word("type") => self.at += 1,
                Token::Word("extend") => {
                    return wrong(self.line(), "`extend` belongs to modules, which are not supported");
                }
                Token::Word("condition") => {
                    return wrong(self.line(), "conditions are not supported");
                }
                _ => return self.unexpected("`type`"),
            }
            let line = self.line();
            let kind = self.name("a type")?;
            self.end()?;
            if kinds.contains(&kind) {
                return wrong(line, format!("the type `{kind}` is there twice"));
            }
            kinds.push(kind.clone());
            if !self.word("relations") {
                continue;
            }
            self.end()?;
            if self.peek() != Token::Word("define") {
                return self.unexpected("`define`");
            }
            while self.word("define") {
                relations.push(self.relation(&kind)?);
            }
        }
        Ok((kinds, relations))
    }

    fn relation(&mut self, kind: &str) -> Result<Relation, Wrong> {
        let line = self.line();
        let name = Name { kind: kind.into(), relation: self.name("a relation")? };
        self.need(':')?;
        let mut allowed = Vec::new();
        let means = self.means(&mut allowed, true, 0)?;
        self.end()?;
        Ok(Relation { name, line, allowed, means })
    }

    /// A definition, or what stands in parentheses. The brackets come first if they come at all: `may` says whether this is the place.
    fn means(&mut self, allowed: &mut Vec<Allowed>, may: bool, depth: usize) -> Result<Means, Wrong> {
        let first = self.operand(allowed, may, depth)?;
        let word = match self.peek() {
            Token::Word(word @ ("or" | "and" | "but")) => word,
            _ => return Ok(first),
        };
        let mut parts = vec![first];
        while let Token::Word(next @ ("or" | "and" | "but")) = self.peek() {
            if next != word || (word == "but" && parts.len() > 1) {
                let say = |word| if word == "but" { "but not" } else { word };
                return wrong(
                    self.line(),
                    format!(
                        "`{}` after `{}` needs parentheses that say what goes together",
                        say(next),
                        say(word)
                    ),
                );
            }
            self.at += 1;
            if word == "but" && !self.word("not") {
                return self.unexpected("`not`");
            }
            parts.push(self.operand(allowed, false, depth)?);
        }
        Ok(match word {
            "or" => Means::Or(parts),
            "and" => Means::And(parts),
            _ => {
                let but = parts.pop().expect("there are two");
                Means::Except(Box::new(parts.pop().expect("there are two")), Box::new(but))
            }
        })
    }

    fn operand(&mut self, allowed: &mut Vec<Allowed>, may: bool, depth: usize) -> Result<Means, Wrong> {
        if depth > DEEPEST {
            return wrong(self.line(), format!("more than {DEEPEST} parentheses in each other"));
        }
        match self.peek() {
            Token::Sign('(') => {
                self.at += 1;
                let means = self.means(allowed, may, depth + 1)?;
                self.need(')')?;
                Ok(means)
            }
            Token::Sign('[') => {
                if !may {
                    return wrong(self.line(), "the brackets have to come first in a definition");
                }
                self.at += 1;
                loop {
                    allowed.push(self.allowed()?);
                    if self.sign(']') {
                        return Ok(Means::Direct);
                    }
                    if !self.sign(',') {
                        return self.unexpected("`,` or `]`");
                    }
                }
            }
            _ => {
                let relation = self.name("a relation")?;
                if !self.word("from") {
                    return Ok(Means::Same(relation));
                }
                Ok(Means::From(relation, self.name("a relation")?))
            }
        }
    }

    fn allowed(&mut self) -> Result<Allowed, Wrong> {
        let kind = self.name("a type")?;
        let allowed = if self.sign('#') {
            Allowed::Those(Name { kind, relation: self.name("a relation")? })
        } else if self.sign(':') {
            self.need('*')?;
            Allowed::All(kind)
        } else {
            Allowed::One(kind)
        };
        if self.peek() == Token::Word("with") {
            return wrong(self.line(), format!("`{allowed} with …`: conditions are not supported"));
        }
        Ok(allowed)
    }
}

// ------------------------------------------------------------------------------------------------ What a model has to keep

impl Model {
    /// Reads the text, whose first line has this number.
    pub fn parse(text: &str, first: usize) -> Result<Model, Wrong> {
        let mut reader = Reader { tokens: tokens(text, first)?, at: 0 };
        let (kinds, all) = reader.model()?;
        let mut relations = BTreeMap::new();
        for relation in all {
            let (name, line) = (relation.name.clone(), relation.line);
            if relations.insert(name.clone(), relation).is_some() {
                return wrong(line, format!("`{}` is defined twice in `{}`", name.relation, name.kind));
            }
        }
        let model = Model { kinds, relations };
        for relation in model.relations.values() {
            model.names(relation)?;
        }
        model.entrypoints()?;
        model.circles()?;
        model.strata()?;
        Ok(model)
    }

    pub fn get(&self, kind: &str, relation: &str) -> Option<&Relation> {
        self.relations.get(&Name::new(kind, relation))
    }

    /// The types of which the relation `tupleset` of this type names objects, as far as they have the relation `relation`.
    pub fn parents(&self, kind: &str, relation: &str, tupleset: &str) -> Vec<&str> {
        let allowed = self.get(kind, tupleset).map_or(&[][..], |t| &t.allowed);
        let parent = |allowed: &'_ Allowed| match allowed {
            Allowed::One(kind) => self.get(kind, relation).map(|r| &r.name.kind[..]),
            _ => None,
        };
        let mut kinds: Vec<&str> = Vec::new();
        for kind in allowed.iter().filter_map(parent) {
            if !kinds.contains(&kind) {
                kinds.push(kind);
            }
        }
        kinds
    }

    /// Every name means something.
    fn names(&self, relation: &Relation) -> Result<(), Wrong> {
        let (kind, line) = (&relation.name.kind, relation.line);
        for allowed in &relation.allowed {
            let there = match allowed {
                Allowed::One(kind) | Allowed::All(kind) => self.kinds.contains(kind),
                Allowed::Those(name) => self.relations.contains_key(name),
            };
            if !there {
                return wrong(line, format!("`{allowed}` is not defined in the model"));
            }
        }
        let mut result = Ok(());
        relation.means.each(&mut |means| {
            let found = match means {
                Means::Same(other) if *other == relation.name.relation => {
                    wrong(line, format!("`{other}` is defined by itself"))
                }
                Means::Same(other) if self.get(kind, other).is_none() => {
                    wrong(line, format!("`{kind}` has no relation `{other}`"))
                }
                Means::From(other, tupleset) => match self.get(kind, tupleset) {
                    None => wrong(line, format!("`{kind}` has no relation `{tupleset}`")),
                    Some(t) if t.means != Means::Direct => wrong(
                        line,
                        format!("`{tupleset}` comes after `from`, so it may have nothing but brackets in its definition"),
                    ),
                    Some(t) if t.allowed.iter().any(|a| !matches!(a, Allowed::One(_))) => wrong(
                        line,
                        format!("`{tupleset}` comes after `from`, so its brackets may have only types, without `:*` and `#`"),
                    ),
                    Some(_) if self.parents(kind, other, tupleset).is_empty() => {
                        wrong(line, format!("no type that `{tupleset}` names has a relation `{other}`"))
                    }
                    Some(_) => Ok(()),
                },
                _ => Ok(()),
            };
            if result.is_ok() {
                result = found;
            }
        });
        result
    }

    /// A relation that nobody could ever have is refused, as OpenFGA does it. For `but not` both sides count there.
    fn entrypoints(&self) -> Result<(), Wrong> {
        let mut open: BTreeSet<&Name> = BTreeSet::new();
        fn can(model: &Model, of: &Relation, means: &Means, open: &BTreeSet<&Name>) -> bool {
            let has = |kind: &str, relation: &str| open.contains(&Name::new(kind, relation));
            match means {
                Means::Direct => of.allowed.iter().any(|allowed| match allowed {
                    Allowed::Those(name) => open.contains(name),
                    _ => true,
                }),
                Means::Same(other) => has(&of.name.kind, other),
                Means::From(other, tupleset) => {
                    model.parents(&of.name.kind, other, tupleset).iter().any(|kind| has(kind, other))
                }
                Means::Or(parts) => parts.iter().any(|part| can(model, of, part, open)),
                Means::And(parts) => parts.iter().all(|part| can(model, of, part, open)),
                Means::Except(base, but) => can(model, of, base, open) && can(model, of, but, open),
            }
        }
        loop {
            let more: Vec<&Name> = self
                .relations
                .values()
                .filter(|r| !open.contains(&r.name) && can(self, r, &r.means, &open))
                .map(|r| &r.name)
                .collect();
            if more.is_empty() {
                break;
            }
            open.extend(more);
        }
        match self.relations.values().filter(|r| !open.contains(&r.name)).min_by_key(|r| r.line) {
            None => Ok(()),
            Some(r) => wrong(
                r.line,
                format!(
                    "nobody can ever have `{}`: its definition leads only back to itself, or to relations that nobody can have",
                    r.name
                ),
            ),
        }
    }

    /// Relations of one object that are defined by each other are refused, as OpenFGA does it.
    fn circles(&self) -> Result<(), Wrong> {
        for start in self.relations.values() {
            let (mut seen, mut todo) = (BTreeSet::new(), vec![start]);
            while let Some(relation) = todo.pop() {
                let mut back = false;
                relation.means.each(&mut |means| {
                    if let Means::Same(other) = means {
                        back |= *other == start.name.relation;
                        if seen.insert(other.clone()) {
                            todo.extend(self.get(&start.name.kind, other));
                        }
                    }
                });
                if back {
                    return wrong(
                        start.line,
                        format!(
                            "`{}` is defined by itself, through `{}`",
                            start.name, relation.name.relation
                        ),
                    );
                }
            }
        }
        Ok(())
    }

    /// What the relation is made of, and whether that is taken away by `but not`.
    pub fn parts(&self, relation: &Relation) -> Vec<(Name, bool)> {
        fn all(model: &Model, of: &Relation, means: &Means, taken: bool, out: &mut Vec<(Name, bool)>) {
            match means {
                Means::Direct => out.extend(of.allowed.iter().filter_map(|allowed| match allowed {
                    Allowed::Those(name) => Some((name.clone(), taken)),
                    _ => None,
                })),
                Means::Same(other) => out.push((Name::new(&of.name.kind, other), taken)),
                Means::From(other, tupleset) => {
                    let parents = model.parents(&of.name.kind, other, tupleset);
                    out.extend(parents.iter().map(|kind| (Name::new(kind, other), taken)));
                }
                Means::Or(parts) | Means::And(parts) => {
                    parts.iter().for_each(|part| all(model, of, part, taken, out));
                }
                Means::Except(base, but) => {
                    all(model, of, base, taken, out);
                    all(model, of, but, true, out);
                }
            }
        }
        let mut out = Vec::new();
        all(self, relation, &relation.means, false, &mut out);
        out
    }

    /// No relation may depend on its own absence: "you may if you may not" has no meaning that follows from the tuples alone. OpenFGA takes such a model, looks at the tuples at
    /// each question, and answers no where it comes back to where it was; it has announced that it will refuse these models, too.
    fn strata(&self) -> Result<(), Wrong> {
        for relation in self.relations.values() {
            for (taken, _) in self.parts(relation).into_iter().filter(|(_, taken)| *taken) {
                // Does what is taken away lead back?
                let (mut from, mut todo) = (BTreeMap::new(), vec![taken.clone()]);
                from.insert(taken.clone(), None);
                while let Some(name) = todo.pop() {
                    if name == relation.name {
                        let (mut way, mut at) = (vec![name.to_string()], &name);
                        while let Some(Some(before)) = from.get(at) {
                            way.push(format!("{before}"));
                            at = before;
                        }
                        way.reverse();
                        return wrong(
                            relation.line,
                            format!(
                                "`{}` depends on its own absence: what its `but not` takes away leads back to it ({}). Such a model is refused here: if the tuples go in a circle, the answer depends on where one begins to look",
                                relation.name,
                                way.join(" → ")
                            ),
                        );
                    }
                    for (next, _) in self.parts(&self.relations[&name]) {
                        if !from.contains_key(&next) {
                            from.insert(next.clone(), Some(name.clone()));
                            todo.push(next);
                        }
                    }
                }
            }
        }
        Ok(())
    }
}

impl Means {
    /// This and everything in it.
    pub fn each<'a>(&'a self, act: &mut impl FnMut(&'a Means)) {
        act(self);
        match self {
            Means::Or(parts) | Means::And(parts) => parts.iter().for_each(|part| part.each(act)),
            Means::Except(base, but) => {
                base.each(act);
                but.each(act);
            }
            _ => {}
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn of(relations: &str) -> Result<Model, Wrong> {
        let more = "type group\n  relations\n    define member: [user, group#member]\n";
        let text = format!("model\n  schema 1.1\ntype user\n{more}type doc\n  relations\n{relations}\n");
        Model::parse(&text, 1)
    }

    #[test]
    fn what_is_read_is_written_again() {
        for text in [
            "[user]",
            "[user, user:*, group#member]",
            "a",
            "b from p",
            "[user] or a or b from p",
            "a and b",
            "a but not b",
            "([user] or a) but not b",
            "(a and b) or (b from p but not a)",
            "((a or b) and a) but not (b and a)",
        ] {
            let all = format!(
                "    define x: {text}\n    define a: [user] # one\n  # two\n\n  define  b :[ user ,\n  group#member\n]\n    define p: [doc]"
            );
            let model = of(&all).unwrap_or_else(|e| panic!("{text}: {e:?}"));
            assert_eq!(model.get("doc", "x").unwrap().text(), text);
            assert_eq!(model.get("doc", "b").unwrap().text(), "[user, group#member]");
        }
    }

    /// Each with a word of its message, and the line counted from the first relation of `doc`.
    #[test]
    fn what_openfga_refuses_or_this_does_not_know() {
        for (line, word, text) in [
            (1, "twice", "define a: [user]\ndefine a: [user]"),
            (0, "parentheses", "define a: [user] or b and b\ndefine b: [user]"),
            (0, "parentheses", "define a: [user] but not b but not b\ndefine b: [user]"),
            (0, "come first", "define a: b or [user]\ndefine b: [user]"),
            (0, "`]`", "define a: [user"),
            (0, "`)`", "define a: ([user]"),
            (0, "a relation", "define a:"),
            (0, "a type", "define a: []"),
            (0, "the end of the line", "define a: [user] b"),
            (0, "expected `not`", "define a: [user] but b\ndefine b: [user]"),
            (0, "no name", "define or: [user]"),
            (0, "found `|`", "define a: [user] | b"),
            (0, "conditions", "define a: [user with weekday]"),
            (1, "conditions", "define a: [user]\ncondition weekday(day: string) {\n  day != \"Sunday\"\n}"),
            (1, "modules", "define a: [user]\nextend type group"),
            (0, "not defined", "define a: [person]"),
            (0, "not defined", "define a: [group#owner]"),
            (0, "no relation `b`", "define a: [user] or b"),
            (0, "no relation `p`", "define a: [user] or a from p"),
            (0, "has a relation `x`", "define a: [user] or x from p\ndefine p: [group]"),
            (0, "nothing but brackets", "define a: [user] or a from p\ndefine p: [doc] or a"),
            (0, "only types", "define a: [user] or a from p\ndefine p: [doc, doc#a]"),
            (0, "only types", "define a: [user] or a from p\ndefine p: [doc:*]"),
            (0, "by itself", "define a: [user] or a"),
            (0, "by itself, through `b`", "define a: [user] or b\ndefine b: [user] and a"),
            (0, "nobody can", "define a: [doc#a]"),
            (0, "nobody can", "define a: a from p\ndefine p: [doc]"),
            (0, "nobody can", "define a: [user] and b\ndefine b: [doc#b]"),
            (
                0,
                "its own absence",
                "define a: [user] but not b\ndefine b: [user] or a from p\ndefine p: [doc]",
            ),
            (0, "its own absence", "define a: [user] but not b\ndefine b: [user, doc#a]"),
            (
                0,
                "doc#b → doc#c → doc#a",
                "define a: [user] but not b\ndefine b: [user] or c\ndefine c: [user, doc#a]",
            ),
        ] {
            let found = of(text).expect_err(text);
            assert!(found.why.contains(word), "{text}: {found:?}");
            assert_eq!(found.line, 9 + line, "{text}: {found:?}");
        }
        for text in [
            "",
            "type user",
            "model\nschema 1.0",
            "module a\ntype user",
            "model\nschema 1.1\ntype user\ntype user",
        ] {
            assert!(Model::parse(text, 1).is_err(), "{text}");
        }
    }

    #[test]
    fn a_relation_may_lead_back_to_itself_over_other_objects() {
        for text in [
            "define a: [user] or a from p\ndefine p: [doc]",
            "define a: [user, doc#a] but not b\ndefine b: [user]",
            "define a: ([user] or a from p) and b\ndefine p: [doc]\ndefine b: [user, doc#a]",
        ] {
            of(text).unwrap_or_else(|e| panic!("{text}: {e:?}"));
        }
    }
}
