//! Printing in the formal concrete syntax (docs/language/syntax.md), in Unicode or ASCII spelling.

use crate::ids::{Name, Symbol, Var};
use crate::notation::{self, Cmp};
use crate::proc::{Action, Actual, Aggregate, AllKind, Cap, Goal, Proc, Query};
use crate::program::{Include, PredKind, Program, WrittenBody, WrittenClause};
use crate::sets;
use crate::term::{Mode, Msg, ParamTy, Term, Ty};
use std::borrow::Cow;
use std::collections::{BTreeMap, BTreeSet};
use std::fmt::{self, Write};

/// Spelling of the formal syntax.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Style {
    /// `ν`, `∃`, `⟨ ⟩`, `−`, `×` as in the specification.
    Unicode,
    /// `new`, `exists`, `< >`, `-`, `*`.
    Ascii,
}

/// A printer for one scope unit (a clause, a process, a task). Variables and bound names
/// print under their source spelling; a second binder with the same spelling gets its
/// identifier appended, so that the output parses back to an α-equivalent term.
pub struct Printer {
    pub style: Style,
    seen: BTreeMap<Symbol, Vec<u32>>,
    /// Whether lists are printed in list notation, `[a, b | t]`, as in a program. A value that
    /// is shown, in a trace or anywhere else, has the form `cons(a,…)` (§1.2).
    pub lists: bool,
    /// Whether the anonymous variable prints as `_` where lists are not in list notation: for
    /// the atoms of a query shown beside values.
    pub anonymous: bool,
    /// The conditions written with notation in the program being printed
    /// ([`Program::conds`]).
    pub conds: Vec<Goal>,
    /// Whether every variable and bound name is printed as `v1`, `v2`, … in the order in
    /// which the printer meets it: two programs that differ only in the names of their
    /// variables print the same.
    pub canonical: bool,
}

impl Printer {
    pub fn new(style: Style) -> Printer {
        Printer {
            style,
            seen: BTreeMap::new(),
            lists: false,
            anonymous: false,
            conds: Vec::new(),
            canonical: false,
        }
    }

    /// A printer for the clauses of a program: the program's conditions, and lists in list
    /// notation if `lists`.
    pub fn for_program(style: Style, prog: &Program, lists: bool) -> Printer {
        Printer { lists, conds: prog.conds.clone(), ..Printer::new(style) }
    }

    fn for_clauses(style: Style, prog: &Program, lists: bool, canonical: bool) -> Printer {
        Printer { canonical, ..Printer::for_program(style, prog, lists) }
    }

    fn spelled(&mut self, base: &Symbol, id: u32) -> String {
        if self.canonical {
            // Every variable under one key, numbered in the order first met.
            let ids = self.seen.entry(Symbol::new("")).or_default();
            let n = ids.iter().position(|i| *i == id).unwrap_or_else(|| {
                ids.push(id);
                ids.len() - 1
            });
            return format!("v{}", n + 1);
        }
        // The anonymous variable (docs/language/syntax.md): `_` in a program as written, where each
        // occurrence is a variable of its own and its binder is not written; elsewhere a
        // name of its own, so that the binder and the occurrences can be told apart.
        let anonymous;
        let base = if base.as_str() == ANONYMOUS {
            if self.lists || self.anonymous {
                return ANONYMOUS.to_string();
            }
            anonymous = Symbol::new(&format!("_{id}"));
            &anonymous
        } else if let Some(generated) = base.as_str().strip_prefix('#') {
            // A parameter the front end generated for a pattern (docs/language/syntax.md, *Patterns*).
            anonymous = Symbol::new(generated);
            &anonymous
        } else {
            base
        };
        let ids = self.seen.entry(base.clone()).or_default();
        if !ids.contains(&id) {
            ids.push(id);
        }
        if ids[0] == id { base.to_string() } else { format!("{base}_{id}") }
    }

    pub fn var(&mut self, x: &Var) -> String {
        self.spelled(&x.base, x.id)
    }

    pub fn name(&mut self, n: &Name) -> String {
        match n {
            Name::Ext(b) => b.to_string(),
            Name::Bound(b, id) => self.spelled(b, *id),
            Name::Alloc(b, task, id) => format!("{b}@{task}#{id}"),
        }
    }

    /// A type parameter. In the ASCII style the mark `⋄` is written `''`; the name is an
    /// identifier and is kept, as every identifier is (`''α` is `⋄α`).
    pub fn param(&self, a: &Symbol, nf: bool) -> String {
        match self.style {
            Style::Unicode => param_to_string(a, nf),
            Style::Ascii if nf => format!("''{a}"),
            Style::Ascii => param_to_string(a, false),
        }
    }

    pub fn ty(&self, t: &Ty) -> String {
        match t {
            Ty::Int => "int".into(),
            Ty::Rat => "rat".into(),
            Ty::Str => "string".into(),
            Ty::Data(d, args) if args.is_empty() => d.to_string(),
            Ty::Data(d, args) => {
                format!("{d}({})", args.iter().map(|t| self.ty(t)).collect::<Vec<_>>().join(", "))
            }
            Ty::Param(a, nf) => self.param(a, *nf),
            Ty::Ch(e, msg) => {
                let caps: Vec<String> = msg[1..].iter().map(|t| format!("prom({})", self.ty(t))).collect();
                let value = msg.first().map(|t| self.ty(t)).unwrap_or_default();
                if caps.is_empty() {
                    format!("{}({value})", e.word())
                } else {
                    format!("{}({value} ; {})", e.word(), caps.join(", "))
                }
            }
            Ty::Fut(t) => format!("fut({})", self.ty(t)),
            Ty::Set(t) => format!("set({})", self.ty(t)),
            // An unknown of inference shows as a hole in a diagnostic.
            Ty::Meta(_) => "?".into(),
        }
    }

    /// A message type `τ` or `τ ; prom(σ₁), …` (§1.2, v0.13).
    pub fn msg(&self, m: &Msg) -> String {
        if m.caps.is_empty() {
            self.ty(&m.value)
        } else {
            let caps: Vec<String> = m.caps.iter().map(|t| format!("prom({})", self.ty(t))).collect();
            format!("{} ; {}", self.ty(&m.value), caps.join(", "))
        }
    }

    fn mode(&self, m: Mode) -> &'static str {
        match (m, self.style) {
            (Mode::In, _) => "+",
            (Mode::Out, Style::Unicode) => "−",
            (Mode::Out, Style::Ascii) => "-",
        }
    }

    fn times(&self) -> &'static str {
        if self.style == Style::Unicode { " × " } else { " * " }
    }

    pub fn term(&mut self, t: &Term) -> String {
        self.joined(std::slice::from_ref(t), "")
    }

    pub fn terms(&mut self, ts: &[Term]) -> String {
        self.joined(ts, ",")
    }

    fn args(&mut self, ts: &[Term]) -> String {
        self.joined(ts, ", ")
    }

    /// The terms separated by `sep`, the arguments inside them by `,`. Written with a stack
    /// in the heap, because a term may be deeper than the thread's stack (see [`Term`]).
    fn joined(&mut self, ts: &[Term], sep: &'static str) -> String {
        enum Piece<'a> {
            Term(&'a Term),
            /// A term in parentheses.
            Group(&'a Term),
            Text(&'static str),
            Owned(String),
        }
        fn push_all<'a>(stack: &mut Vec<Piece<'a>>, ts: sets::Terms<'a>, sep: &'static str) {
            for (i, t) in ts.enumerate().rev() {
                stack.push(Piece::Term(t));
                if i > 0 {
                    stack.push(Piece::Text(sep));
                }
            }
        }
        let mut out = String::new();
        let mut stack = Vec::new();
        push_all(&mut stack, ts.into(), sep);
        while let Some(piece) = stack.pop() {
            let t = match piece {
                Piece::Text(s) => {
                    out.push_str(s);
                    continue;
                }
                Piece::Owned(s) => {
                    out.push_str(&s);
                    continue;
                }
                Piece::Term(t) => t,
                Piece::Group(t) => {
                    out.push('(');
                    stack.push(Piece::Text(")"));
                    stack.push(Piece::Term(t));
                    continue;
                }
            };
            // Operator notation in a program as written (`crate::notation`).
            if let Some((op, _, args)) = notation::expr(t) {
                let piece = |t, right| {
                    if notation::needs_parens(op, t, right) { Piece::Group(t) } else { Piece::Term(t) }
                };
                match args {
                    [a] => {
                        out.push_str(op.infix());
                        stack.push(piece(a, false));
                    }
                    [a, b] => {
                        stack.push(piece(b, true));
                        stack.push(Piece::Text(op.infix()));
                        stack.push(piece(a, false));
                    }
                    _ => unreachable!("an operator has one or two operands"),
                }
                continue;
            }
            if self.lists {
                if let Some((elems, tail)) = notation::list_view(t) {
                    out.push('[');
                    stack.push(Piece::Text("]"));
                    if let Some(tail) = tail {
                        stack.push(Piece::Term(tail));
                        stack.push(Piece::Text(" | "));
                    }
                    for (i, e) in elems.iter().enumerate().rev() {
                        stack.push(Piece::Term(e));
                        if i > 0 {
                            stack.push(Piece::Text(", "));
                        }
                    }
                    continue;
                }
            }
            let (open, close, inner) = match t {
                Term::Var(x) => {
                    let v = self.var(x);
                    out.push_str(&v);
                    continue;
                }
                Term::Int(n) => {
                    let _ = write!(out, "{n}");
                    continue;
                }
                Term::Rat(q) => {
                    let _ = write!(out, "{q}");
                    continue;
                }
                Term::Asc(b) => {
                    let ty = self.ty(&b.1);
                    out.push('(');
                    stack.push(Piece::Owned(format!(" : {ty})")));
                    stack.push(Piece::Term(&b.0));
                    continue;
                }
                Term::Str(s) => {
                    quote_into(s, &mut out);
                    continue;
                }
                Term::Name(n) => {
                    let v = self.name(n);
                    out.push_str(&v);
                    continue;
                }
                Term::End(n, p) => {
                    let v = self.name(n);
                    out.push_str(&v);
                    out.push_str(if self.style == Style::Unicode { p.mark() } else { p.ascii() });
                    continue;
                }
                Term::Ctor(c, args) => {
                    out.push_str(c.name.as_str());
                    if args.is_empty() {
                        continue;
                    }
                    ("(", ")", t.subterms())
                }
                Term::Set(_) => ("{", "}", t.subterms()),
                Term::Tup(_) => ("tup(", ")", t.subterms()),
            };
            out.push_str(open);
            stack.push(Piece::Text(close));
            push_all(&mut stack, inner, ",");
        }
        out
    }

    pub fn query(&mut self, q: &Query) -> String {
        if let (Some(c), [a, b]) = (Cmp::of(q.pred.as_str()), q.args.as_slice()) {
            return format!("{} {} {}", self.term(a), c.spelling(), self.term(b));
        }
        if let Some(k) = notation::cond_index(q) {
            return self.cond(k).0;
        }
        format!("{}({})", q.pred, self.args(&q.args))
    }

    /// The atoms of condition `k`, separated by ` . `, and how many there are.
    fn cond(&mut self, k: usize) -> (String, usize) {
        match self.conds.get(k).cloned() {
            Some(g) => self.atoms(&g),
            None => (format!("{}({k})", notation::COND), 1),
        }
    }

    /// The atoms of a goal, separated by ` . ` and without its final `0`, and how many there
    /// are: a condition as written.
    pub fn atoms(&mut self, g: &Goal) -> (String, usize) {
        let mut atoms = Vec::new();
        let mut g = g;
        loop {
            match g {
                Goal::True => break,
                Goal::Call(q, rest) => {
                    atoms.push(self.query(q));
                    g = rest;
                }
                Goal::Unify(a, b, rest) => {
                    atoms.push(format!("{} = {}", self.term(a), self.term(b)));
                    g = rest;
                }
                Goal::Exists(_, _, rest) => g = rest,
                Goal::Not(q, rest) => {
                    atoms.push(self.not(q));
                    g = rest;
                }
                Goal::Agg(a, rest) => {
                    atoms.push(self.aggregate(a));
                    g = rest;
                }
            }
        }
        let n = atoms.len();
        (atoms.join(" . "), n)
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

    pub fn cap(&mut self, c: &Cap) -> String {
        match c {
            Cap::Fut(n) => format!("{}!", self.name(n)),
            Cap::Var(y) => self.var(y),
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

    fn exists(&mut self, x: &Var, ty: &Ty) -> String {
        let kw = if self.style == Style::Unicode { "∃" } else { "exists " };
        format!("({kw}{}:{})", self.var(x), self.ty(ty))
    }

    pub fn goal(&mut self, g: &Goal) -> String {
        match g {
            Goal::True => "0".into(),
            Goal::Unify(a, b, g) => format!("({} = {}) . {}", self.term(a), self.term(b), self.goal(g)),
            Goal::Call(q, g) => format!("{} . {}", self.query(q), self.goal(g)),
            Goal::Exists(x, _, g) if self.hides(x) => self.goal(g),
            Goal::Exists(x, ty, g) => format!("{} {}", self.exists(x, ty), self.goal(g)),
            Goal::Not(q, g) => format!("{} . {}", self.not(q), self.goal(g)),
            Goal::Agg(a, g) => format!("({}) . {}", self.aggregate(a), self.goal(g)),
        }
    }

    /// `¬p(ū)`, or `not p(ū)` in ASCII.
    pub fn not(&mut self, q: &Query) -> String {
        let kw = if self.style == Style::Unicode { "¬" } else { "not " };
        format!("{kw}{}", self.query(q))
    }

    /// `t = agg{z̄:τ̄ | p(ū)}`, without the parentheses of a goal.
    pub fn aggregate(&mut self, a: &Aggregate) -> String {
        let tuple: Vec<String> =
            a.tuple.iter().map(|(z, ty)| format!("{}:{}", self.var(z), self.ty(ty))).collect();
        let sep = if tuple.is_empty() { "" } else { " " };
        format!(
            "{} = {}{{{}{sep}| {}}}",
            self.term(&a.dest),
            a.kind.word(),
            tuple.join(", "),
            self.query(&a.atom)
        )
    }

    pub fn action(&mut self, a: &Action) -> String {
        let (open, close) = if self.style == Style::Unicode { ("⟨", "⟩") } else { ("<", ">") };
        match a {
            Action::Send(k, t, ws) if ws.is_empty() => {
                format!("{}{open}{}{close}", self.term(k), self.term(t))
            }
            Action::Send(k, t, ws) => {
                let ws: Vec<String> = ws.iter().map(|w| self.cap(w)).collect();
                format!("{}{open}{} ; {}{close}", self.term(k), self.term(t), ws.join(", "))
            }
            Action::Recv(k, x, ys) if ys.is_empty() => format!("{}({})", self.term(k), self.var(x)),
            Action::Recv(k, x, ys) => {
                let ys: Vec<String> = ys.iter().map(|y| self.var(y)).collect();
                format!("{}({} ; {})", self.term(k), self.var(x), ys.join(", "))
            }
            Action::Unify(a, b) => format!("({} = {})", self.term(a), self.term(b)),
            Action::Bind(w, t) => format!("({} := {})", self.cap(w), self.term(t)),
            Action::Wait(k, x) => format!("wait {}({})", self.term(k), self.var(x)),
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
                format!("({} = {op}({} : {}))", self.term(d), self.term(t), self.query(q))
            }
        }
    }

    pub fn proc(&mut self, p: &Proc) -> String {
        match p {
            Proc::Nil => "0".into(),
            Proc::Act(a, p) => format!("{} . {}", self.action(a), self.proc(p)),
            Proc::If(q, p1, p2) => {
                format!("if {} then {} else {}", self.query(q), self.proc(p1), self.proc(p2))
            }
            Proc::Par(p, q) => format!("( {} | {} )", self.proc(p), self.proc(q)),
            Proc::On(k, x, ys, p1, p2) => {
                let binders = if ys.is_empty() {
                    self.var(x)
                } else {
                    let ys: Vec<String> = ys.iter().map(|y| self.var(y)).collect();
                    format!("{} ; {}", self.var(x), ys.join(", "))
                };
                format!("on {}({binders}) then {} else {}", self.term(k), self.proc(p1), self.proc(p2))
            }
            Proc::NewChan(c, msg, cap, p) => {
                let kw = if self.style == Style::Unicode { "ν" } else { "new " };
                format!("({kw}{}:{}, {cap}) {}", self.name(c), self.msg(msg), self.proc(p))
            }
            Proc::NewFut(f, ty, p) => {
                let kw = if self.style == Style::Unicode { "ν" } else { "new " };
                format!("({kw}{}:{}) {}", self.name(f), self.ty(ty), self.proc(p))
            }
            Proc::Exists(x, _, p) if self.hides(x) => self.proc(p),
            Proc::Exists(x, ty, p) => format!("{} {}", self.exists(x, ty), self.proc(p)),
        }
    }

    /// A clause as its source wrote it: its patterns, the binders of its variables that the
    /// head does not bind, its guard and its body (docs/language/syntax.md, *Patterns* and *Clause
    /// sets*).
    pub fn written(&mut self, sym: &Symbol, w: &WrittenClause) -> String {
        let head: Vec<String> = w.head.iter().map(|t| self.term(t)).collect();
        let mut bound = BTreeSet::new();
        w.head.iter().for_each(|t| t.collect_vars(&mut bound));
        let mut text = format!("{sym}({}) :- ", head.join(", "));
        for (x, ty) in &w.binders {
            if !bound.contains(x) && x.base.as_str() != ANONYMOUS {
                text.push_str(&self.exists(x, ty));
                text.push(' ');
            }
        }
        if let Some(g) = &w.guard {
            text.push_str(&self.atoms(g).0);
            text.push_str(" | ");
        }
        text.push_str(&match &w.body {
            WrittenBody::Goal(g) => self.goal(g),
            WrittenBody::Proc(p) => self.proc(p),
        });
        text
    }

    /// Whether the binder of `x` is left out: an anonymous variable in a program as written
    /// is bound where it stands.
    fn hides(&self, x: &Var) -> bool {
        self.lists && !self.canonical && x.base.as_str() == ANONYMOUS
    }
}

/// The name of every anonymous variable `_` (docs/language/syntax.md, *The anonymous variable*).
pub const ANONYMOUS: &str = "_";

/// A string as it is written in a program and in a value, in both syntaxes: between double
/// quotes, with `\\`, `\"`, `\n`, `\t` and `\r`, and with `\u{…}` for the other control characters,
/// the separators U+2028 and U+2029 and the mark U+FEFF. Every other character stands for
/// itself. The set is fixed (`docs/language/syntax.md`, *Lexical rules*), and the lexer reads all of it
/// back. (Until 0.4.14 this was Rust's `{:?}`, whose set grows with Unicode and which the lexer
/// did not read.)
pub fn quoted(s: &str) -> String {
    let mut out = String::with_capacity(s.len() + 2);
    quote_into(s, &mut out);
    out
}

fn quote_into(s: &str, out: &mut String) {
    out.push('"');
    for c in s.chars() {
        match c {
            '\\' => out.push_str("\\\\"),
            '"' => out.push_str("\\\""),
            '\n' => out.push_str("\\n"),
            '\t' => out.push_str("\\t"),
            '\r' => out.push_str("\\r"),
            c if c.is_control() || matches!(c, '\u{2028}' | '\u{2029}' | '\u{FEFF}') => {
                let _ = write!(out, "\\u{{{:x}}}", u32::from(c));
            }
            c => out.push(c),
        }
    }
    out.push('"');
}

/// A type parameter as written: `α` and `⋄α` for a Greek name, `'a` and `''a` otherwise
/// (docs/language/syntax.md).
pub fn param_to_string(a: &Symbol, nf: bool) -> String {
    let greek = a.as_str().chars().next().is_some_and(|c| ('α'..='ω').contains(&c));
    match (greek, nf) {
        (true, false) => a.to_string(),
        (true, true) => format!("⋄{a}"),
        (false, false) => format!("'{a}"),
        (false, true) => format!("''{a}"),
    }
}

/// Prints a whole program in the formal syntax, as its source wrote it: with its
/// ascriptions (§1.3), its operator notation, and lists in list notation.
///
/// Runs on a stack that holds the deepest program the parsers accept (`crate::deep`).
pub fn program_to_string(prog: &Program, style: Style) -> String {
    crate::deep(|| print_program(prog.as_source(), style, true, false))
}

/// Prints the program of §1 that runs, with its ascriptions: the expansion of its operator
/// notation, and lists as `cons` and `nil` (`streamlog fmt --expand`).
pub fn expansion_to_string(prog: &Program, style: Style) -> String {
    crate::deep(|| print_program(prog.as_written(), style, false, false))
}

/// The program of §1 that runs, as [`expansion_to_string`] prints it, with every variable
/// renamed `v1`, `v2`, … in each clause: two programs that are equal up to the names of their
/// variables give the same text.
pub fn canonical_to_string(prog: &Program) -> String {
    crate::deep(|| print_program(prog.as_written(), Style::Unicode, false, true))
}

fn print_program(prog: &Program, style: Style, lists: bool, canonical: bool) -> String {
    let mut out = String::new();
    let pr = Printer::new(style);
    // As written, a program read from several files is its root file: its include lines,
    // and what it declares itself (docs/language/syntax.md, *Included files*).
    let own = |sym: &Symbol| !lists || !prog.sources.included.contains_key(sym);
    // As written, with the root file's comments, each before its item (C27).
    let comments = |place: &str| if lists { prog.sources.comments_at(place) } else { String::new() };
    out.push_str(&comments("header"));
    if lists {
        for (i, include) in prog.sources.includes.iter().enumerate() {
            out.push_str(&comments(&format!("include {}", i + 1)));
            let _ = match include {
                Include::File(path) => writeln!(out, "include {path:?}"),
                Include::Module(module) => writeln!(out, "include {module}"),
            };
        }
    }
    // The prelude is part of every program and is not written (§1.9).
    for d in prog.datas.iter().filter(|d| !d.is_prelude() && own(&d.name)) {
        let alts: Vec<String> = d
            .alts
            .iter()
            .map(|(name, tys)| {
                if tys.is_empty() {
                    name.to_string()
                } else {
                    format!("{name}({})", tys.iter().map(|t| pr.ty(t)).collect::<Vec<_>>().join(", "))
                }
            })
            .collect();
        let params = if d.params.is_empty() {
            String::new()
        } else {
            let ps: Vec<String> = d.params.iter().map(|(a, nf)| pr.param(a, *nf)).collect();
            format!("({})", ps.join(", "))
        };
        out.push_str(&comments(&format!("data {}", d.name)));
        let _ = writeln!(out, "data {}{params} = {}", d.name, alts.join(" | "));
    }
    for (c, ty) in prog.ext.iter().filter(|(c, _)| own(c)) {
        out.push_str(&comments(&format!("ext {c}")));
        let _ = writeln!(out, "ext {c} : ch({})", pr.ty(ty));
    }
    for sym in prog.decl_order.iter().filter(|s| own(s)) {
        out.push_str(&comments(&format!("signature of {sym}")));
        if let Some(sig) = prog.preds.get(sym) {
            let params: Vec<String> =
                sig.params.iter().map(|(m, t)| format!("{}{}", pr.mode(*m), pr.ty(t))).collect();
            let kw = if sig.kind == PredKind::Table { "table" } else { "pred" };
            let _ = write!(out, "{kw} {sym} : {}", params.join(pr.times()));
            if sig.kind == PredKind::Table {
                // A table read from a file is printed as declared: its written rows and
                // its file, whose rows are read again when the program is loaded.
                let file = prog.table_files.get(sym);
                let rows = match file {
                    Some(f) => Cow::from(&f.written),
                    None => prog.tables.get(sym).map_or(Cow::default(), |rows| rows.to_written()),
                };
                if !rows.is_empty() {
                    let mut p = Printer::for_clauses(style, prog, lists, canonical);
                    let rows: Vec<String> = rows.iter().map(|r| format!("({})", p.terms(r))).collect();
                    let _ = write!(out, " rows {}", rows.join(", "));
                }
                if let Some(f) = file {
                    out.push_str(&f.source_text());
                }
            }
            out.push('\n');
            let written = prog.written_clauses.get(sym).filter(|_| lists);
            for (i, clause) in prog.clauses.get(sym).into_iter().flatten().enumerate() {
                out.push_str(&comments(&format!("clause {} of {sym}", i + 1)));
                let mut p = Printer::for_clauses(style, prog, lists, canonical);
                if let Some(Some(w)) = written.and_then(|ws| ws.get(i)) {
                    let _ = writeln!(out, "{}", p.written(sym, w));
                    continue;
                }
                let params: Vec<String> = clause.params.iter().map(|y| p.var(y)).collect();
                let _ = writeln!(out, "{sym}({}) :- {}", params.join(", "), p.goal(&clause.body));
            }
        } else if let Some(sig) = prog.procs.get(sym) {
            let params: Vec<String> = sig
                .params
                .iter()
                .map(|pt| match pt {
                    ParamTy::Val(m, t) => format!("{}{}", pr.mode(*m), pr.ty(t)),
                    ParamTy::Prom(t) => format!("prom({})", pr.ty(t)),
                })
                .collect();
            let _ = writeln!(out, "proc {sym} : {}", params.join(pr.times()));
            if let Some(ws) = prog.written_clauses.get(sym).filter(|_| lists) {
                for (i, w) in ws.iter().flatten().enumerate() {
                    out.push_str(&comments(&format!("clause {} of {sym}", i + 1)));
                    let mut p = Printer::for_clauses(style, prog, lists, canonical);
                    let _ = writeln!(out, "{}", p.written(sym, w));
                }
                continue;
            }
            for (i, clause) in prog.proc_clauses.get(sym).into_iter().flatten().enumerate() {
                out.push_str(&comments(&format!("clause {} of {sym}", i + 1)));
                let mut p = Printer::for_clauses(style, prog, lists, canonical);
                let params: Vec<String> = clause.params.iter().map(|y| p.var(y)).collect();
                let _ = writeln!(out, "{sym}({}) :- {}", params.join(", "), p.proc(&clause.body));
            }
        }
    }
    let mut p = Printer::for_clauses(style, prog, lists, canonical);
    out.push_str(&comments("main"));
    let _ = writeln!(out, "main = {}", p.proc(&prog.main));
    out.push_str(&comments("end"));
    out
}

/// The atoms of a condition as written, separated by ` . `: for diagnostics.
pub fn atoms_to_string(g: &Goal) -> String {
    let mut p = Printer::new(Style::Unicode);
    p.lists = true;
    p.atoms(g).0
}

/// A value as it appears in a visible label: `{b,c,d}`, `pair(42,done)`.
pub fn value_to_string(v: &Term) -> String {
    Printer::new(Style::Unicode).term(v)
}

impl fmt::Display for Term {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(&value_to_string(self))
    }
}

impl fmt::Display for Proc {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(&Printer::new(Style::Unicode).proc(self))
    }
}

impl fmt::Display for Goal {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(&Printer::new(Style::Unicode).goal(self))
    }
}

impl fmt::Display for Ty {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(&Printer::new(Style::Unicode).ty(self))
    }
}

impl fmt::Display for Name {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(&Printer::new(Style::Unicode).name(self))
    }
}

impl fmt::Display for Var {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "{}", self.base)
    }
}
