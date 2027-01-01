//! Programs in the neutral form read back, so that our checker can judge programs that our front ends would never write.

use std::cell::{Cell, RefCell};
use std::collections::{BTreeMap, BTreeSet};
use std::sync::Arc;
use streamlog_core::*;

#[derive(Clone, Debug)]
pub enum Json {
    Null,
    Bool(bool),
    Num(i64),
    Str(String),
    List(Vec<Json>),
    Map(BTreeMap<String, Json>),
}

type R<T> = Result<T, String>;

struct Text8<'a>(&'a [u8], usize);

impl Text8<'_> {
    fn skip(&mut self) {
        while self.0.get(self.1).is_some_and(u8::is_ascii_whitespace) {
            self.1 += 1;
        }
    }
    fn eat(&mut self, c: u8) -> bool {
        self.skip();
        let found = self.0.get(self.1) == Some(&c);
        self.1 += usize::from(found);
        found
    }
    fn need(&mut self, c: u8) -> R<()> {
        if self.eat(c) { Ok(()) } else { Err(format!("`{}` expected at byte {}", c as char, self.1)) }
    }
    fn text(&mut self) -> R<String> {
        self.need(b'"')?;
        let mut out = Vec::new();
        loop {
            let c = *self.0.get(self.1).ok_or("the text ends within a string")?;
            self.1 += 1;
            match c {
                b'"' => return String::from_utf8(out).map_err(|e| e.to_string()),
                b'\\' => {
                    let c = *self.0.get(self.1).ok_or("the text ends within a string")?;
                    self.1 += 1;
                    let c = match c {
                        b'n' => '\n',
                        b't' => '\t',
                        b'r' => '\r',
                        b'u' => {
                            let hex =
                                self.0.get(self.1..self.1 + 4).and_then(|h| std::str::from_utf8(h).ok());
                            self.1 += 4;
                            let n = u32::from_str_radix(hex.ok_or("a short escape")?, 16)
                                .map_err(|e| e.to_string())?;
                            char::from_u32(n).ok_or("half of a pair")?
                        }
                        c => c as char,
                    };
                    out.extend(c.to_string().bytes());
                }
                c => out.push(c),
            }
        }
    }
    fn value(&mut self) -> R<Json> {
        self.skip();
        match self.0.get(self.1).copied() {
            Some(b'"') => Ok(Json::Str(self.text()?)),
            Some(b'[') => {
                self.1 += 1;
                let mut out = Vec::new();
                while !self.eat(b']') {
                    if !out.is_empty() {
                        self.need(b',')?;
                    }
                    out.push(self.value()?);
                }
                Ok(Json::List(out))
            }
            Some(b'{') => {
                self.1 += 1;
                let mut out = BTreeMap::new();
                while !self.eat(b'}') {
                    if !out.is_empty() {
                        self.need(b',')?;
                    }
                    self.skip();
                    let key = self.text()?;
                    self.need(b':')?;
                    out.insert(key, self.value()?);
                }
                Ok(Json::Map(out))
            }
            _ => {
                let start = self.1;
                while self.0.get(self.1).is_some_and(|c| c.is_ascii_alphanumeric() || *c == b'-') {
                    self.1 += 1;
                }
                match std::str::from_utf8(&self.0[start..self.1]).unwrap_or_default() {
                    "null" => Ok(Json::Null),
                    "true" => Ok(Json::Bool(true)),
                    "false" => Ok(Json::Bool(false)),
                    n => n.parse().map(Json::Num).map_err(|e| format!("`{n}` at byte {start}: {e}")),
                }
            }
        }
    }
}

impl Json {
    fn get(&self, key: &str) -> R<&Json> {
        match self {
            Json::Map(m) => m.get(key).ok_or_else(|| format!("no `{key}`")),
            _ => Err(format!("no object with `{key}`")),
        }
    }
    fn str(&self, key: &str) -> R<&str> {
        match self.get(key)? {
            Json::Str(s) => Ok(s),
            _ => Err(format!("`{key}` is no text")),
        }
    }
    fn flag(&self, key: &str) -> R<bool> {
        match self.get(key)? {
            Json::Bool(b) => Ok(*b),
            _ => Err(format!("`{key}` is not true or false")),
        }
    }
    fn each<T>(&self, key: &str, f: impl FnMut(&Json) -> R<T>) -> R<Vec<T>> {
        match self.get(key)? {
            Json::List(items) => items.iter().map(f).collect(),
            _ => Err(format!("`{key}` is no list")),
        }
    }
    fn itself(&self) -> R<&str> {
        match self {
            Json::Str(s) => Ok(s),
            _ => Err("a text expected".into()),
        }
    }
}

/// What the names of a program stand for: its constructors with their places, the channels of `Ext`, and what is bound where.
/// Each binder gets a number of its own, so that one that reuses a name hides the other, as in the specification.
struct Names {
    places: BTreeMap<String, u32>,
    ext: Vec<String>,
    scope: RefCell<Vec<(String, u32)>>,
    next: Cell<u32>,
}

/// A name without the number that the writer of the neutral form added.
fn base(s: &str) -> &str {
    match s.rsplit_once('#') {
        Some((base, n)) if n.parse::<u32>().is_ok() => base,
        _ => s,
    }
}

impl Names {
    /// What is done under a binder; the same name twice in one list stays the same variable.
    fn under<T>(&self, bound: &[&str], f: impl FnOnce(&[u32]) -> R<T>) -> R<T> {
        let before = self.scope.borrow().len();
        let mut ids: Vec<u32> = Vec::new();
        for (i, s) in bound.iter().enumerate() {
            let id = bound[..i].iter().position(|x| x == s).map(|k| ids[k]).unwrap_or_else(|| {
                self.next.set(self.next.get() + 1);
                self.next.get()
            });
            ids.push(id);
            self.scope.borrow_mut().push(((*s).to_string(), id));
        }
        let out = f(&ids);
        self.scope.borrow_mut().truncate(before);
        out
    }

    fn find(&self, s: &str) -> Option<u32> {
        self.scope.borrow().iter().rev().find(|(n, _)| n == s).map(|(_, id)| *id)
    }

    fn var(&self, s: &str) -> Var {
        Var::new(base(s), self.find(s).unwrap_or(900_000))
    }
}

fn ty(j: &Json) -> R<Ty> {
    Ok(match j.str("type")? {
        "int" => Ty::Int,
        "rat" => Ty::Rat,
        "string" => Ty::Str,
        "data" => Ty::Data(Symbol::new(j.str("name")?), j.each("args", ty)?),
        "param" => Ty::Param(Symbol::new(j.str("name")?), j.flag("name_free")?),
        "fut" => Ty::Fut(Box::new(ty(j.get("of")?)?)),
        "set" => Ty::Set(Box::new(ty(j.get("of")?)?)),
        ends @ ("ch" | "snd" | "rcv") => {
            let ends = match ends {
                "ch" => Ends::Both,
                "snd" => Ends::Send,
                _ => Ends::Recv,
            };
            Msg { value: ty(j.get("payload")?)?, caps: j.each("promises", ty)? }.chan(ends)
        }
        other => return Err(format!("the type `{other}`")),
    })
}

fn number(s: &str) -> R<Number> {
    let whole = |s: &str| Integer::parse(s).ok_or_else(|| format!("the number `{s}`"));
    match s.split_once('/') {
        Some((n, d)) => Number::make(&whole(n)?, &whole(d)?).ok_or_else(|| format!("the number `{s}`")),
        None => whole(s).map(Number::Int),
    }
}

impl Names {
    fn name(&self, s: &str) -> Name {
        match self.find(s) {
            Some(id) => Name::Bound(Symbol::new(base(s)), id),
            None if self.ext.iter().any(|e| e == s) => Name::Ext(Symbol::new(s)),
            None => Name::Bound(Symbol::new(base(s)), 900_000),
        }
    }

    fn term(&self, j: &Json) -> R<Term> {
        Ok(match j.str("term")? {
            "var" => Term::Var(self.var(j.str("name")?)),
            "int" => Term::Int(Integer::parse(j.str("value")?).ok_or("a number")?),
            "rat" => match number(j.str("value")?)? {
                Number::Rat(r) => Term::Rat(Arc::new(r)),
                Number::Int(n) => Term::Asc(Box::new((Term::Int(n), Ty::Rat))),
            },
            "string" => Term::Str(j.str("value")?.into()),
            "con" => {
                let name = j.str("name")?;
                let idx = self.places.get(name).copied().unwrap_or(0);
                Term::Ctor(Ctor { name: Symbol::new(name), idx }, j.each("args", |t| self.term(t))?.into())
            }
            "name" => Term::Name(self.name(j.str("name")?)),
            "end" => {
                let pole = if j.str("pole")? == "send" { Pole::Send } else { Pole::Recv };
                Term::End(self.name(j.str("name")?), pole)
            }
            "set" => Term::Set(j.each("elements", |t| self.term(t))?.into()),
            "tuple" => Term::Tup(j.each("args", |t| self.term(t))?.into()),
            "ascription" => Term::Asc(Box::new((self.term(j.get("of")?)?, ty(j.get("as")?)?))),
            other => return Err(format!("the term `{other}`")),
        })
    }

    fn query(&self, j: &Json) -> R<Query> {
        Ok(Query { pred: Symbol::new(j.str("predicate")?), args: j.each("args", |t| self.term(t))? })
    }

    fn goal(&self, steps: &[Json]) -> R<Goal> {
        let Some((step, rest)) = steps.split_first() else { return Ok(Goal::True) };
        let rest = || self.goal(rest).map(Box::new);
        Ok(match step.str("goal")? {
            "unify" => Goal::Unify(self.term(step.get("left")?)?, self.term(step.get("right")?)?, rest()?),
            "call" => Goal::Call(self.query(step.get("query")?)?, rest()?),
            "not" => Goal::Not(self.query(step.get("query")?)?, rest()?),
            "exists" => {
                let (x, t) = (step.str("variable")?, ty(step.get("type")?)?);
                self.under(&[x], |id| Ok(Goal::Exists(Var::new(base(x), id[0]), t, rest()?)))?
            }
            "aggregate" => {
                let kind = AggKind::from_word(step.str("aggregate")?).ok_or("an aggregate")?;
                let dest = self.term(step.get("destination")?)?;
                let Json::List(zs) = step.get("tuple")? else { return Err("a tuple is a list".into()) };
                let names = zs.iter().map(|z| z.str("variable")).collect::<R<Vec<_>>>()?;
                let types = zs.iter().map(|z| ty(z.get("type")?)).collect::<R<Vec<_>>>()?;
                let agg = self.under(&names, |ids| {
                    let vars = names.iter().zip(ids).map(|(x, id)| Var::new(base(x), *id));
                    Ok(Aggregate {
                        kind,
                        dest,
                        tuple: vars.zip(types).collect(),
                        atom: self.query(step.get("query")?)?,
                    })
                })?;
                Goal::Agg(Box::new(agg), rest()?)
            }
            other => return Err(format!("the goal `{other}`")),
        })
    }

    fn cap(&self, j: &Json) -> R<Cap> {
        Ok(match j.str("capability")? {
            "future" => Cap::Fut(self.name(j.str("name")?)),
            _ => Cap::Var(self.var(j.str("name")?)),
        })
    }

    fn actuals(&self, j: &Json) -> R<Vec<Actual>> {
        j.each("args", |a| {
            if a.get("capability").is_ok() {
                self.cap(a).map(Actual::Cap)
            } else {
                self.term(a).map(Actual::Term)
            }
        })
    }

    fn action(&self, j: &Json) -> R<Action> {
        let t = |key: &str| self.term(j.get(key)?);
        let p = || j.str("procedure").map(Symbol::new);
        Ok(match j.str("action")? {
            "send" => Action::Send(t("channel")?, t("value")?, j.each("capabilities", |c| self.cap(c))?),
            "unify" => Action::Unify(t("left")?, t("right")?),
            "resolve" => Action::Bind(self.cap(j.get("promise")?)?, t("value")?),
            "call" => Action::Call(p()?, self.actuals(j)?),
            "spawn" => Action::Spawn(p()?, self.actuals(j)?),
            "group" => Action::Group(self.cap(j.get("outcome")?)?, p()?, self.actuals(j)?),
            "once" => Action::Once(self.query(j.get("query")?)?),
            "all" => {
                let kind = match j.str("form")? {
                    "all" => AllKind::Dfs,
                    "tabled all" => AllKind::Tabled,
                    _ => AllKind::Gpu,
                };
                Action::All(kind, t("destination")?, t("template")?, self.query(j.get("query")?)?)
            }
            other => return Err(format!("the action `{other}`")),
        })
    }

    fn process(&self, j: &Json) -> R<Proc> {
        let p = |key: &str| self.process(j.get(key)?).map(Box::new);
        Ok(match j.str("process")? {
            "0" => Proc::Nil,
            "act" => {
                let act = j.get("act")?;
                match act.str("action")? {
                    "receive" => {
                        let (k, names) = (self.term(act.get("channel")?)?, binders(act)?);
                        self.under(&names, |ids| {
                            let (x, us) = received(&names, ids);
                            Ok(Proc::Act(Action::Recv(k, x, us), p("then")?))
                        })?
                    }
                    "wait" => {
                        let (k, x) = (self.term(act.get("future")?)?, act.str("variable")?);
                        self.under(&[x], |id| {
                            Ok(Proc::Act(Action::Wait(k, Var::new(base(x), id[0])), p("then")?))
                        })?
                    }
                    _ => Proc::Act(self.action(act)?, p("then")?),
                }
            }
            "if" => Proc::If(self.query(j.get("query")?)?, p("then")?, p("else")?),
            "par" => Proc::Par(p("left")?, p("right")?),
            "on" => {
                let (k, names, other) = (self.term(j.get("channel")?)?, binders(j)?, p("else")?);
                self.under(&names, |ids| {
                    let (x, us) = received(&names, ids);
                    Ok(Proc::On(k, x, us, p("then")?, other))
                })?
            }
            "new channel" => {
                let msg = Msg { value: ty(j.get("payload")?)?, caps: j.each("promises", ty)? };
                let Json::Num(capacity) = j.get("capacity")? else { return Err("the capacity".into()) };
                let capacity = u32::try_from(*capacity).map_err(|e| e.to_string())?;
                let c = j.str("name")?;
                self.under(&[c], |id| {
                    Ok(Proc::NewChan(Name::Bound(Symbol::new(base(c)), id[0]), msg, capacity, p("in")?))
                })?
            }
            "new future" => {
                let (f, t) = (j.str("name")?, ty(j.get("type")?)?);
                self.under(&[f], |id| {
                    Ok(Proc::NewFut(Name::Bound(Symbol::new(base(f)), id[0]), t, p("in")?))
                })?
            }
            "exists" => {
                let (x, t) = (j.str("variable")?, ty(j.get("type")?)?);
                self.under(&[x], |id| Ok(Proc::Exists(Var::new(base(x), id[0]), t, p("in")?)))?
            }
            other => return Err(format!("the process `{other}`")),
        })
    }
}

/// The variable and the promise variables that a receive binds.
fn binders(j: &Json) -> R<Vec<&str>> {
    let Json::List(us) = j.get("promises")? else { return Err("the promises are a list".into()) };
    std::iter::once(j.str("variable")).chain(us.iter().map(Json::itself)).collect()
}

fn received(names: &[&str], ids: &[u32]) -> (Var, Vec<Var>) {
    let mut vars = names.iter().zip(ids).map(|(x, id)| Var::new(base(x), *id));
    (vars.next().expect("the variable of a receive"), vars.collect())
}

/// The program that the text stands for, or why it is none that our data structures can hold.
pub fn program(text: &str) -> R<Program> {
    of_json(&Text8(text.as_bytes(), 0).value()?)
}

fn of_json(j: &Json) -> R<Program> {
    let mut p = Program::empty();
    for d in j.each("data", |d| {
        Ok(DataDecl {
            name: Symbol::new(d.str("name")?),
            params: d.each("parameters", |a| Ok((Symbol::new(a.str("name")?), a.flag("name_free")?)))?,
            alts: d
                .each("alternatives", |c| Ok((Symbol::new(c.str("constructor")?), c.each("args", ty)?)))?,
        })
    })? {
        p.datas.push(d);
    }
    let places =
        p.datas.iter().flat_map(|d| d.alts.iter().zip(0..).map(|((c, _), i)| (c.to_string(), i))).collect();
    p.ext = j.each("ext", |c| Ok((Symbol::new(c.str("name")?), ty(c.get("type")?)?)))?;
    let ext = p.ext.iter().map(|(c, _)| c.to_string()).collect();
    let names = Names { places, ext, scope: RefCell::default(), next: Cell::new(0) };
    let params = |d: &Json| {
        d.each("signature", |s| {
            Ok((if s.str("mode")? == "+" { Mode::In } else { Mode::Out }, ty(s.get("type")?)?))
        })
    };
    let parameters = |c: &Json| c.each("parameters", |x| x.itself().map(str::to_string));
    let vars =
        |names: &[&str], ids: &[u32]| names.iter().zip(ids).map(|(x, id)| Var::new(base(x), *id)).collect();
    // A name declared twice is refused by the front end, which has both declarations before it.
    let mut declared = BTreeSet::new();
    let mut once = |n: &Symbol| {
        if declared.insert(n.clone()) { Ok(()) } else { Err(format!("`{n}` is declared twice")) }
    };
    for (n, sig, clauses) in j.each("predicates", |d| {
        let clauses = d.each("clauses", |c| {
            let ps = parameters(c)?;
            let ps: Vec<&str> = ps.iter().map(String::as_str).collect();
            let Json::List(steps) = c.get("body")? else { return Err("a goal is a list".into()) };
            names.under(&ps, |ids| Ok(PureClause { params: vars(&ps, ids), body: names.goal(steps)? }))
        })?;
        Ok((Symbol::new(d.str("name")?), params(d)?, clauses))
    })? {
        once(&n)?;
        p.decl_order.push(n.clone());
        p.preds.insert(n.clone(), PredSig { kind: PredKind::Pred, params: sig });
        p.clauses.insert(n, clauses);
    }
    for (n, sig, rows) in j.each("tables", |d| {
        let rows = d.each("rows", |r| match r {
            Json::List(cells) => cells.iter().map(|t| names.term(t)).collect::<R<Vec<_>>>(),
            _ => Err("a row is a list".into()),
        })?;
        Ok((Symbol::new(d.str("name")?), params(d)?, rows))
    })? {
        once(&n)?;
        if rows.iter().any(|r| r.len() != sig.len()) {
            return Err(format!("a row of `{n}` has another length than its signature"));
        }
        p.decl_order.push(n.clone());
        p.preds.insert(n.clone(), PredSig { kind: PredKind::Table, params: sig });
        p.tables.insert(n, Arc::new(Table::of_rows(rows)));
    }
    for (n, sig, clauses) in j.each("procedures", |d| {
        let sig = d.each("signature", |s| match s.get("promise") {
            Ok(t) => ty(t).map(ParamTy::Prom),
            Err(_) => Ok(ParamTy::Val(
                if s.str("mode")? == "+" { Mode::In } else { Mode::Out },
                ty(s.get("type")?)?,
            )),
        })?;
        let clauses = d.each("clauses", |c| {
            let ps = parameters(c)?;
            let ps: Vec<&str> = ps.iter().map(String::as_str).collect();
            names.under(&ps, |ids| {
                Ok(ProcClause { params: vars(&ps, ids), body: names.process(c.get("body")?)? })
            })
        })?;
        Ok((Symbol::new(d.str("name")?), sig, clauses))
    })? {
        once(&n)?;
        p.decl_order.push(n.clone());
        p.procs.insert(n.clone(), ProcSig { params: sig });
        p.proc_clauses.insert(n, clauses);
    }
    p.main = names.process(j.get("main")?)?;
    p.next_id = 1_000_000;
    Ok(p)
}

/// A program with what the environment gives it, and for a program of somebody else the unit of the specification that it is about, and what is expected of it.
pub struct Case {
    pub unit: String,
    pub program: Program,
    pub inputs: Vec<(Symbol, Term)>,
    pub expect: Expect,
}

/// What is expected of a program.
pub enum Expect {
    /// Nothing is said, or that it is accepted.
    Accept,
    Reject,
    /// These traces and no others.
    Traces(BTreeSet<Vec<String>>),
    Some {
        possible: BTreeSet<Vec<String>>,
        impossible: BTreeSet<Vec<String>>,
    },
}

impl std::fmt::Display for Expect {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            Expect::Accept => f.write_str("accept"),
            Expect::Reject => f.write_str("reject"),
            Expect::Traces(t) => write!(f, "exactly {t:?}"),
            Expect::Some { possible, impossible } => {
                write!(f, "possible {possible:?}, impossible {impossible:?}")
            }
        }
    }
}

fn trace_set(j: &Json, key: &str) -> R<BTreeSet<Vec<String>>> {
    let labels = |t: &Json| match t {
        Json::List(labels) => labels.iter().map(|l| l.itself().map(str::to_string)).collect(),
        _ => Err("a trace is a list of labels".into()),
    };
    if j.get(key).is_err() { Ok(BTreeSet::new()) } else { Ok(j.each(key, labels)?.into_iter().collect()) }
}

/// A case: `program`, and if they are there `inputs`, `unit` and `expect`.
pub fn case(text: &str) -> R<Case> {
    let j = &Text8(text.as_bytes(), 0).value()?;
    let body = j.get("program")?;
    let program = of_json(body)?;
    let places = program
        .datas
        .iter()
        .flat_map(|d| d.alts.iter().zip(0..).map(|((c, _), i)| (c.to_string(), i)))
        .collect();
    let names = Names { places, ext: Vec::new(), scope: RefCell::default(), next: Cell::new(0) };
    let inputs = match j.get("inputs") {
        Ok(_) => j.each("inputs", |i| Ok((Symbol::new(i.str("channel")?), names.term(i.get("value")?)?)))?,
        Err(_) => Vec::new(),
    };
    let expect = match j.get("expect") {
        Err(_) => Expect::Accept,
        Ok(Json::Str(s)) if s == "accept" => Expect::Accept,
        Ok(Json::Str(s)) if s == "reject" => Expect::Reject,
        Ok(e) if e.get("traces").is_ok() => Expect::Traces(trace_set(e, "traces")?),
        Ok(e) if e.get("possible").is_ok() || e.get("impossible").is_ok() => {
            Expect::Some { possible: trace_set(e, "possible")?, impossible: trace_set(e, "impossible")? }
        }
        Ok(_) => return Err("`expect` is none of the forms of the task".into()),
    };
    Ok(Case { unit: j.str("unit").unwrap_or_default().to_string(), program, inputs, expect })
}
