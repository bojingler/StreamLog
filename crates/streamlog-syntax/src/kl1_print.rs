//! Printing a core program in the KL1-flavoured syntax. Every binder is written out
//! (`exists X : τ`), so the output reads back to the same program whatever the inference
//! of implicit variables would have chosen.

use crate::kl1::is_variable;
use std::borrow::Cow;
use std::collections::BTreeMap;
use std::collections::BTreeSet;
use std::fmt::Write;
use streamlog_core::notation::{self, Cmp};
use streamlog_core::{
    ANONYMOUS, Action, Actual, AllKind, Cap, Goal, Include, Mode, Name, ParamTy, PredKind, Proc, Program,
    Query, Symbol, Term, Ty, Var, WrittenBody, WrittenClause,
};

/// A printer for one clause. Variables and bound names are capitalised; a second binder
/// with the same spelling gets its identifier appended.
struct Printer {
    seen: BTreeMap<String, Vec<u32>>,
    /// The conditions written with notation in the program ([`Program::conds`]).
    conds: Vec<Goal>,
    /// Whether lists are printed in list notation.
    lists: bool,
}

fn capitalised(base: &Symbol) -> String {
    let s = base.as_str();
    let mut chars = s.chars();
    match chars.next() {
        Some(c) if c == '_' || c.is_uppercase() => s.to_string(),
        Some(c) if c.to_uppercase().next() != Some(c) => c.to_uppercase().chain(chars).collect(),
        // A first letter without an upper-case form.
        _ => format!("V_{s}"),
    }
}

fn ty(t: &Ty) -> String {
    match t {
        Ty::Int => "int".into(),
        Ty::Rat => "rat".into(),
        Ty::Str => "string".into(),
        Ty::Data(d, args) if args.is_empty() => d.to_string(),
        Ty::Data(d, args) => format!("{d}({})", args.iter().map(ty).collect::<Vec<_>>().join(", ")),
        Ty::Param(a, nf) => streamlog_core::param_to_string(a, *nf),
        Ty::Meta(_) => "?".into(),
        Ty::Ch(e, msg) => format!("{}({})", e.word(), msg_ty(&msg[0], &msg[1..])),
        Ty::Fut(t) => format!("fut({})", ty(t)),
        Ty::Set(t) => format!("set({})", ty(t)),
    }
}

/// A message type `τ` or `τ ; prom(σ₁), …` (v0.13).
fn msg_ty(value: &Ty, caps: &[Ty]) -> String {
    if caps.is_empty() {
        return ty(value);
    }
    let caps: Vec<String> = caps.iter().map(|t| format!("prom({})", ty(t))).collect();
    format!("{} ; {}", ty(value), caps.join(", "))
}

impl Printer {
    fn new(prog: &Program, lists: bool) -> Printer {
        Printer { seen: BTreeMap::new(), conds: prog.conds.clone(), lists }
    }

    fn spelled(&mut self, base: &Symbol, id: u32) -> String {
        // The anonymous variable: `_` as written, a name of its own in an expansion.
        let spelling = if base.as_str() == ANONYMOUS {
            if self.lists {
                return ANONYMOUS.to_string();
            }
            format!("_{id}")
        } else if let Some(generated) = base.as_str().strip_prefix('#') {
            // A parameter the front end generated for a pattern (docs/language/syntax.md, *Patterns*).
            capitalised(&Symbol::new(generated))
        } else {
            capitalised(base)
        };
        let ids = self.seen.entry(spelling.clone()).or_default();
        if !ids.contains(&id) {
            ids.push(id);
        }
        if ids[0] == id { spelling } else { format!("{spelling}_{id}") }
    }

    fn name(&mut self, n: &Name) -> String {
        match n {
            Name::Ext(b) => b.to_string(),
            Name::Bound(b, id) => self.spelled(b, *id),
            Name::Alloc(b, task, id) => format!("{}@{task}#{id}", capitalised(b)),
        }
    }

    fn term(&mut self, t: &Term) -> String {
        // Operator notation and lists, as in the source (`streamlog_core::notation`).
        if let Some((op, _, args)) = notation::expr(t) {
            let operand = |p: &mut Printer, a: &Term, right: bool| {
                let text = p.term(a);
                if notation::needs_parens(op, a, right) { format!("({text})") } else { text }
            };
            return match args {
                [a] => format!("{}{}", op.infix(), operand(self, a, false)),
                [a, b] => {
                    let (a, b) = (operand(self, a, false), operand(self, b, true));
                    format!("{a}{}{b}", op.infix())
                }
                _ => unreachable!("an operator has one or two operands"),
            };
        }
        if let Some((elems, tail)) = notation::list_view(t).filter(|_| self.lists) {
            let elems = elems.iter().map(|e| self.term(e)).collect::<Vec<_>>().join(", ");
            return match tail {
                Some(tail) => format!("[{elems} | {}]", self.term(tail)),
                None => format!("[{elems}]"),
            };
        }
        match t {
            Term::Var(x) => self.spelled(&x.base, x.id),
            Term::Int(n) => n.to_string(),
            Term::Rat(q) => q.to_string(),
            Term::Asc(b) => format!("({} : {})", self.term(&b.0), ty(&b.1)),
            Term::Str(s) => streamlog_core::quoted(s),
            Term::Ctor(c, args) if args.is_empty() => c.name.to_string(),
            Term::Ctor(c, args) => format!("{}({})", c.name, self.terms(&args[..])),
            Term::Name(n) => self.name(n),
            Term::End(n, p) => format!("{}{}", self.name(n), p.mark()),
            Term::Set(elems) => format!("{{{}}}", self.terms(elems)),
            Term::Tup(args) => format!("tup({})", self.terms(&args[..])),
        }
    }

    fn terms<'a>(&mut self, ts: impl IntoIterator<Item = &'a Term>) -> String {
        ts.into_iter().map(|t| self.term(t)).collect::<Vec<_>>().join(", ")
    }

    fn query(&mut self, q: &Query) -> String {
        if let (Some(c), [a, b]) = (Cmp::of(q.pred.as_str()), q.args.as_slice()) {
            return format!("{} {} {}", self.term(a), c.spelling(), self.term(b));
        }
        if let Some(k) = notation::cond_index(q) {
            return self.cond(k).0;
        }
        format!("{}({})", q.pred, self.terms(&q.args))
    }

    /// The atoms of condition `k`, separated by `, `, and how many there are.
    fn cond(&mut self, k: usize) -> (String, usize) {
        let Some(g) = self.conds.get(k).cloned() else {
            return (format!("{}({k})", notation::COND), 1);
        };
        (self.goal(&g), conj_atoms(&g))
    }

    /// The query of `once`: a sequence of several atoms is in parentheses.
    fn once_query(&mut self, q: &Query) -> String {
        match notation::cond_index(q) {
            Some(k) => match self.cond(k) {
                (text, 1) => text,
                (text, _) => format!("({text})"),
            },
            None => self.query(q),
        }
    }

    fn cap(&mut self, c: &Cap) -> String {
        match c {
            Cap::Fut(n) => format!("{}!", self.name(n)),
            Cap::Var(y) => self.spelled(&y.base, y.id),
        }
    }

    fn actuals(&mut self, es: &[Actual]) -> String {
        es.iter()
            .map(|e| match e {
                Actual::Term(t) => self.term(t),
                Actual::Cap(c) => self.cap(c),
            })
            .collect::<Vec<_>>()
            .join(", ")
    }

    fn action(&mut self, a: &Action) -> String {
        match a {
            Action::Send(k, t, ws) if ws.is_empty() => format!("{} ! {}", self.term(k), self.term(t)),
            Action::Send(k, t, ws) => {
                let ws: Vec<String> = ws.iter().map(|w| self.cap(w)).collect();
                format!("{} ! ({} ; {})", self.term(k), self.term(t), ws.join(", "))
            }
            Action::Recv(k, x, ys) => format!("{} ? {}", self.term(k), self.receive_binders(x, ys)),
            Action::Unify(a, b) => format!("{} = {}", self.term(a), self.term(b)),
            Action::Bind(w, t) => format!("{} := {}", self.cap(w), self.term(t)),
            Action::Wait(k, x) => format!("wait({}, {})", self.term(k), self.spelled(&x.base, x.id)),
            Action::Call(q, es) => format!("{q}({})", self.actuals(es)),
            Action::Spawn(q, es) => format!("spawn {q}({})", self.actuals(es)),
            Action::Group(w, q, es) => format!("group {} {q}({})", self.cap(w), self.actuals(es)),
            Action::Once(q) => format!("once {}", self.once_query(q)),
            Action::All(kind, d, t, q) => {
                let op = match kind {
                    AllKind::Dfs => "all",
                    AllKind::Tabled => "tabled all",
                    AllKind::Gpu => "@gpu all",
                };
                format!("{} = {op}({} : {})", self.term(d), self.term(t), self.query(q))
            }
        }
    }

    /// The binders of a receive: `X`, or `(X ; Y₁, …)` with capabilities (v0.13).
    fn receive_binders(&mut self, x: &Var, ys: &[Var]) -> String {
        let x = self.spelled(&x.base, x.id);
        if ys.is_empty() {
            return x;
        }
        let ys: Vec<String> = ys.iter().map(|y| self.spelled(&y.base, y.id)).collect();
        format!("({x} ; {})", ys.join(", "))
    }

    /// The goals of a sequence; `if` and `|` end it.
    fn goals(&mut self, p: &Proc, out: &mut Vec<String>) {
        match p {
            Proc::Nil => {}
            Proc::Act(a, rest) => {
                out.push(self.action(a));
                self.goals(rest, out);
            }
            Proc::If(q, p1, p2) => {
                out.push(format!("if {} then {} else {}", self.query(q), self.proc(p1), self.proc(p2)));
            }
            Proc::Par(p, q) => out.push(format!("( {} | {} )", self.proc(p), self.proc(q))),
            Proc::On(k, x, ys, p1, p2) => {
                let binders = self.receive_binders(x, ys);
                out.push(format!(
                    "on {} ? {binders} then {} else {}",
                    self.term(k),
                    self.proc(p1),
                    self.proc(p2)
                ));
            }
            Proc::NewChan(c, m, capacity, rest) => {
                out.push(format!("new {} : ch({}, {capacity})", self.name(c), msg_ty(&m.value, &m.caps)));
                self.goals(rest, out);
            }
            Proc::NewFut(f, t, rest) => {
                out.push(format!("new {} : fut({})", self.name(f), ty(t)));
                self.goals(rest, out);
            }
            Proc::Exists(x, _, rest) if self.hides(x) => self.goals(rest, out),
            Proc::Exists(x, t, rest) => {
                out.push(format!("exists {} : {}", self.spelled(&x.base, x.id), ty(t)));
                self.goals(rest, out);
            }
        }
    }

    /// A clause as its source wrote it: its patterns, and its body with the guard and the
    /// binders of the variables that neither the head nor the guard binds (docs/language/syntax.md,
    /// *Patterns* and *Clause sets*).
    fn written(&mut self, w: &WrittenClause) -> (Vec<String>, String) {
        let params: Vec<String> = w.head.iter().map(|t| self.term(t)).collect();
        let mut bound = BTreeSet::new();
        w.head.iter().for_each(|t| t.collect_vars(&mut bound));
        let guard = w.guard.as_ref().map(|g| {
            g.collect_vars(&mut bound);
            self.goal(g)
        });
        let mut parts = Vec::new();
        for (x, t) in &w.binders {
            if !bound.contains(x) && x.base.as_str() != ANONYMOUS {
                parts.push(format!("exists {} : {}", self.spelled(&x.base, x.id), ty(t)));
            }
        }
        let body = match &w.body {
            WrittenBody::Goal(g) => self.goal(g),
            WrittenBody::Proc(p) => self.proc(p),
        };
        if body != "true" || parts.is_empty() {
            parts.push(body);
        }
        let body = parts.join(", ");
        (
            params,
            match guard {
                Some(g) => format!("{g} | {body}"),
                None => body,
            },
        )
    }

    /// Whether the binder of `x` is left out: an anonymous variable in a program as written
    /// is bound where it stands.
    fn hides(&self, x: &streamlog_core::Var) -> bool {
        self.lists && x.base.as_str() == ANONYMOUS
    }

    fn proc(&mut self, p: &Proc) -> String {
        let mut out = Vec::new();
        self.goals(p, &mut out);
        if out.is_empty() { "true".into() } else { out.join(", ") }
    }

    fn goal(&mut self, g: &Goal) -> String {
        let mut out = Vec::new();
        let mut g = g;
        loop {
            match g {
                Goal::True => break,
                Goal::Unify(a, b, rest) => {
                    out.push(format!("{} = {}", self.term(a), self.term(b)));
                    g = rest;
                }
                Goal::Call(q, rest) => {
                    out.push(self.query(q));
                    g = rest;
                }
                Goal::Exists(x, _, rest) if self.hides(x) => g = rest,
                Goal::Exists(x, t, rest) => {
                    out.push(format!("exists {} : {}", self.spelled(&x.base, x.id), ty(t)));
                    g = rest;
                }
                Goal::Not(q, rest) => {
                    out.push(format!("not {}", self.query(q)));
                    g = rest;
                }
                Goal::Agg(a, rest) => {
                    // The tuple with its types, which the reader may also infer.
                    let tuple: Vec<String> = a
                        .tuple
                        .iter()
                        .map(|(z, t)| format!("{} : {}", self.spelled(&z.base, z.id), ty(t)))
                        .collect();
                    let sep = if tuple.is_empty() { "" } else { " " };
                    out.push(format!(
                        "{} = {}{{{}{sep}| {}}}",
                        self.term(&a.dest),
                        a.kind.word(),
                        tuple.join(", "),
                        self.query(&a.atom)
                    ));
                    g = rest;
                }
            }
        }
        if out.is_empty() { "true".into() } else { out.join(", ") }
    }
}

fn symbol(s: &Symbol, what: &str) -> Result<(), String> {
    if is_variable(s.as_str()) {
        Err(format!(
            "{what} `{s}` starts with an upper-case letter or `_`, which the KL1-flavoured syntax reads as a variable"
        ))
    } else {
        Ok(())
    }
}

fn clause(out: &mut String, head: &Symbol, params: Vec<String>, body: String) {
    if body == "true" {
        let _ = writeln!(out, "{head}({}).", params.join(", "));
    } else {
        let _ = writeln!(out, "{head}({}) :- {body}.", params.join(", "));
    }
}

/// Prints a whole program in the KL1-flavoured syntax. Fails if a global symbol is spelled
/// like a variable; such a program has no rendering in this syntax.
/// Runs on a stack that holds the deepest program the parsers accept
/// (`streamlog_core::deep`).
pub fn program_to_kl1(prog: &Program) -> Result<String, String> {
    streamlog_core::deep(|| print_kl1(prog.as_source(), true))
}

/// Prints the program of §1 that runs, in the KL1-flavoured syntax: the expansion of its
/// operator notation, with lists as `cons` and `nil` (`streamlog fmt --expand --kl1`).
pub fn expansion_to_kl1(prog: &Program) -> Result<String, String> {
    streamlog_core::deep(|| print_kl1(prog.as_written(), false))
}

/// How many atoms a goal has.
fn conj_atoms(g: &Goal) -> usize {
    let mut n = 0;
    let mut g = g;
    loop {
        match g {
            Goal::True => return n,
            Goal::Unify(_, _, rest) | Goal::Call(_, rest) | Goal::Not(_, rest) | Goal::Agg(_, rest) => {
                n += 1;
                g = rest;
            }
            Goal::Exists(_, _, rest) => g = rest,
        }
    }
}

fn print_kl1(prog: &Program, lists: bool) -> Result<String, String> {
    let mut out = String::new();
    // As written, a program read from several files is its root file: its include lines,
    // and what it declares itself (docs/language/syntax.md, *Included files*).
    let own = |sym: &Symbol| !lists || !prog.sources.included.contains_key(sym);
    // The names that other files declare are not printed, but the root may use them: each
    // must be one this syntax can spell.
    for d in prog.datas.iter().filter(|d| !d.is_prelude() && !own(&d.name)) {
        symbol(&d.name, "the data type")?;
        for (name, _) in &d.alts {
            symbol(name, "the constructor")?;
        }
    }
    for (c, _) in prog.ext.iter().filter(|(c, _)| !own(c)) {
        symbol(c, "the environment channel")?;
    }
    for sym in prog.decl_order.iter().filter(|s| !own(s)) {
        symbol(sym, if prog.procs.contains_key(sym) { "the procedure" } else { "the predicate" })?;
    }
    // As written, with the root file's comments, each before its item (C27).
    let comments = |place: &str| if lists { prog.sources.comments_at(place) } else { String::new() };
    out.push_str(&comments("header"));
    if lists {
        for (i, include) in prog.sources.includes.iter().enumerate() {
            out.push_str(&comments(&format!("include {}", i + 1)));
            let _ = match include {
                Include::File(path) => writeln!(out, ":- include({path:?})."),
                Include::Module(module) => writeln!(out, ":- include({module})."),
            };
        }
    }
    for d in prog.datas.iter().filter(|d| !d.is_prelude() && own(&d.name)) {
        symbol(&d.name, "the data type")?;
        let mut alts = Vec::new();
        for (name, tys) in &d.alts {
            symbol(name, "the constructor")?;
            alts.push(if tys.is_empty() {
                name.to_string()
            } else {
                format!("{name}({})", tys.iter().map(ty).collect::<Vec<_>>().join(", "))
            });
        }
        let params = if d.params.is_empty() {
            String::new()
        } else {
            let ps: Vec<String> =
                d.params.iter().map(|(a, nf)| streamlog_core::param_to_string(a, *nf)).collect();
            format!("({})", ps.join(", "))
        };
        out.push_str(&comments(&format!("data {}", d.name)));
        let _ = writeln!(out, ":- data {}{params} = {}.", d.name, alts.join(" | "));
    }
    for (c, payload) in prog.ext.iter().filter(|(c, _)| own(c)) {
        symbol(c, "the environment channel")?;
        out.push_str(&comments(&format!("ext {c}")));
        let _ = writeln!(out, ":- ext {c} : ch({}).", ty(payload));
    }
    let mode = |m: &Mode| if *m == Mode::In { "+" } else { "-" };
    for sym in prog.decl_order.iter().filter(|s| own(s)) {
        out.push_str(&comments(&format!("signature of {sym}")));
        if let Some(sig) = prog.preds.get(sym) {
            symbol(sym, "the predicate")?;
            let params: Vec<String> =
                sig.params.iter().map(|(m, t)| format!("{}{}", mode(m), ty(t))).collect();
            if sig.kind == PredKind::Table {
                let file = prog.table_files.get(sym);
                let rows = match file {
                    Some(f) => Cow::from(&f.written),
                    None => prog.tables.get(sym).map_or(Cow::default(), |rows| rows.to_written()),
                };
                let mut p = Printer::new(prog, lists);
                let rows: Vec<String> = rows.iter().map(|r| format!("({})", p.terms(r))).collect();
                let rows = if file.is_some() && rows.is_empty() {
                    String::new()
                } else {
                    format!(" = {{{}}}", rows.join(", "))
                };
                let source = file.map(|f| f.source_text()).unwrap_or_default();
                let _ = writeln!(out, ":- table {sym}({}){rows}{source}.", params.join(", "));
            } else {
                let _ = writeln!(out, ":- pred {sym}({}).", params.join(", "));
            }
            let written = prog.written_clauses.get(sym).filter(|_| lists);
            for (i, c) in prog.clauses.get(sym).into_iter().flatten().enumerate() {
                out.push_str(&comments(&format!("clause {} of {sym}", i + 1)));
                let mut p = Printer::new(prog, lists);
                if let Some(Some(w)) = written.and_then(|ws| ws.get(i)) {
                    let (params, body) = p.written(w);
                    clause(&mut out, sym, params, body);
                    continue;
                }
                let params: Vec<String> = c.params.iter().map(|y| p.spelled(&y.base, y.id)).collect();
                let body = p.goal(&c.body);
                clause(&mut out, sym, params, body);
            }
        } else if let Some(sig) = prog.procs.get(sym) {
            symbol(sym, "the procedure")?;
            let params: Vec<String> = sig
                .params
                .iter()
                .map(|pt| match pt {
                    ParamTy::Val(m, t) => format!("{}{}", mode(m), ty(t)),
                    ParamTy::Prom(t) => format!("prom({})", ty(t)),
                })
                .collect();
            let _ = writeln!(out, ":- proc {sym}({}).", params.join(", "));
            if let Some(ws) = prog.written_clauses.get(sym).filter(|_| lists) {
                for (i, w) in ws.iter().flatten().enumerate() {
                    out.push_str(&comments(&format!("clause {} of {sym}", i + 1)));
                    let mut p = Printer::new(prog, lists);
                    let (params, body) = p.written(w);
                    clause(&mut out, sym, params, body);
                }
                continue;
            }
            for (i, c) in prog.proc_clauses.get(sym).into_iter().flatten().enumerate() {
                out.push_str(&comments(&format!("clause {} of {sym}", i + 1)));
                let mut p = Printer::new(prog, lists);
                let params: Vec<String> = c.params.iter().map(|y| p.spelled(&y.base, y.id)).collect();
                let body = p.proc(&c.body);
                clause(&mut out, sym, params, body);
            }
        }
    }
    let mut p = Printer::new(prog, lists);
    out.push_str(&comments("main"));
    let _ = writeln!(out, "main :- {}.", p.proc(&prog.main));
    out.push_str(&comments("end"));
    Ok(out)
}
