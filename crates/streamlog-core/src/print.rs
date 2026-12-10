//! Printing in the formal concrete syntax (docs/syntax.md), in Unicode or ASCII spelling.

use crate::ids::{Name, Symbol, Var};
use crate::proc::{Action, Actual, AllKind, Cap, Goal, Proc, Query};
use crate::program::{PredKind, Program};
use crate::term::{Mode, ParamTy, Term, Ty};
use std::collections::BTreeMap;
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
}

impl Printer {
    pub fn new(style: Style) -> Printer {
        Printer { style, seen: BTreeMap::new() }
    }

    fn spelled(&mut self, base: &Symbol, id: u32) -> String {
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
            Ty::Ch(t) => format!("ch({})", self.ty(t)),
            Ty::Fut(t) => format!("fut({})", self.ty(t)),
            Ty::Set(t) => format!("set({})", self.ty(t)),
            // An unknown of inference shows as a hole in a diagnostic.
            Ty::Meta(_) => "?".into(),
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
            Text(&'static str),
            Owned(String),
        }
        fn push_all<'a>(stack: &mut Vec<Piece<'a>>, ts: &'a [Term], sep: &'static str) {
            for (i, t) in ts.iter().enumerate().rev() {
                stack.push(Piece::Term(t));
                if i > 0 {
                    stack.push(Piece::Text(sep));
                }
            }
        }
        let mut out = String::new();
        let mut stack = Vec::new();
        push_all(&mut stack, ts, sep);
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
            };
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
                    let _ = write!(out, "{:?}", s.as_ref());
                    continue;
                }
                Term::Name(n) => {
                    let v = self.name(n);
                    out.push_str(&v);
                    continue;
                }
                Term::Ctor(c, args) => {
                    out.push_str(c.name.as_str());
                    if args.is_empty() {
                        continue;
                    }
                    ("(", ")", args.as_slice())
                }
                Term::Set(elems) => ("{", "}", &elems[..]),
                Term::Tup(args) => ("tup(", ")", args.as_slice()),
            };
            out.push_str(open);
            stack.push(Piece::Text(close));
            push_all(&mut stack, inner, ",");
        }
        out
    }

    pub fn query(&mut self, q: &Query) -> String {
        format!("{}({})", q.pred, self.args(&q.args))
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
            Goal::Exists(x, ty, g) => format!("{} {}", self.exists(x, ty), self.goal(g)),
        }
    }

    pub fn action(&mut self, a: &Action) -> String {
        let (open, close) = if self.style == Style::Unicode { ("⟨", "⟩") } else { ("<", ">") };
        match a {
            Action::Send(k, t) => format!("{}{open}{}{close}", self.term(k), self.term(t)),
            Action::Recv(k, x) => format!("{}({})", self.term(k), self.var(x)),
            Action::Unify(a, b) => format!("({} = {})", self.term(a), self.term(b)),
            Action::Bind(w, t) => format!("({} := {})", self.cap(w), self.term(t)),
            Action::Wait(k, x) => format!("wait {}({})", self.term(k), self.var(x)),
            Action::Call(q, es) => format!("{q}({})", self.actuals(es)),
            Action::Spawn(q, es) => format!("spawn {q}({})", self.actuals(es)),
            Action::Once(q) => format!("once {}", self.query(q)),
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
            Proc::NewChan(c, ty, cap, p) => {
                let kw = if self.style == Style::Unicode { "ν" } else { "new " };
                format!("({kw}{}:{}, {cap}) {}", self.name(c), self.ty(ty), self.proc(p))
            }
            Proc::NewFut(f, ty, p) => {
                let kw = if self.style == Style::Unicode { "ν" } else { "new " };
                format!("({kw}{}:{}) {}", self.name(f), self.ty(ty), self.proc(p))
            }
            Proc::Exists(x, ty, p) => format!("{} {}", self.exists(x, ty), self.proc(p)),
        }
    }
}

/// A type parameter as written: `α` and `⋄α` for a Greek name, `'a` and `''a` otherwise
/// (docs/syntax.md).
pub fn param_to_string(a: &Symbol, nf: bool) -> String {
    let greek = a.as_str().chars().next().is_some_and(|c| ('α'..='ω').contains(&c));
    match (greek, nf) {
        (true, false) => a.to_string(),
        (true, true) => format!("⋄{a}"),
        (false, false) => format!("'{a}"),
        (false, true) => format!("''{a}"),
    }
}

/// Prints a whole program in the formal syntax.
///
/// Runs on a stack that holds the deepest program the parsers accept (`crate::deep`).
pub fn program_to_string(prog: &Program, style: Style) -> String {
    crate::deep(|| print_program(prog, style))
}

fn print_program(prog: &Program, style: Style) -> String {
    // The program as written, with its ascriptions (§1.3).
    let prog = prog.as_written();
    let mut out = String::new();
    let pr = Printer::new(style);
    // The prelude is part of every program and is not written (§1.9).
    for d in prog.datas.iter().filter(|d| !d.is_prelude()) {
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
        let _ = writeln!(out, "data {}{params} = {}", d.name, alts.join(" | "));
    }
    for (c, ty) in &prog.ext {
        let _ = writeln!(out, "ext {c} : ch({})", pr.ty(ty));
    }
    for sym in &prog.decl_order {
        if let Some(sig) = prog.preds.get(sym) {
            let params: Vec<String> =
                sig.params.iter().map(|(m, t)| format!("{}{}", pr.mode(*m), pr.ty(t))).collect();
            let kw = if sig.kind == PredKind::Table { "table" } else { "pred" };
            let _ = write!(out, "{kw} {sym} : {}", params.join(pr.times()));
            if sig.kind == PredKind::Table {
                let rows = prog.tables.get(sym).cloned().unwrap_or_default();
                if !rows.is_empty() {
                    let mut p = Printer::new(style);
                    let rows: Vec<String> = rows.iter().map(|r| format!("({})", p.terms(r))).collect();
                    let _ = write!(out, " rows {}", rows.join(", "));
                }
            }
            out.push('\n');
            for clause in prog.clauses.get(sym).into_iter().flatten() {
                let mut p = Printer::new(style);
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
            for clause in prog.proc_clauses.get(sym).into_iter().flatten() {
                let mut p = Printer::new(style);
                let params: Vec<String> = clause.params.iter().map(|y| p.var(y)).collect();
                let _ = writeln!(out, "{sym}({}) :- {}", params.join(", "), p.proc(&clause.body));
            }
        }
    }
    let mut p = Printer::new(style);
    let _ = writeln!(out, "main = {}", p.proc(&prog.main));
    out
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
