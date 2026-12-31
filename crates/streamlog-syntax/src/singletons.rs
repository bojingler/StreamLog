//! The warning about a named variable that occurs only once in its clause (docs/language/syntax.md,
//! *The anonymous variable*). Such a variable is usually a slip: a misspelt variable, or, in
//! the formal syntax, a misspelt constant in a clause head, which reads as a variable and
//! matches everything. Names that start with `_` are exempt, and so is `_` itself.
//!
//! Occurrences are counted in the text as written, before patterns are translated and before
//! implicit variables get their binders. In the KL1-flavoured syntax variables are spelled
//! as such; in the formal syntax an identifier is a variable unless it names a constant, an
//! environment channel, a predicate, a table, a procedure, or a channel or future bound by
//! `ν` in the same clause.

use crate::ast::{SAct, SActual, SAtom, SCond, SItem, SProc, STerm};
use crate::lexer::{Diag, Pos};

/// The warning for the variable `name`, which occurs only once.
pub(crate) fn message(name: &str, pos: Pos) -> Diag {
    Diag::at(
        pos,
        format!(
            "warning: `{name}` occurs only once in its clause; write `_` if nothing else needs it, or check its spelling"
        ),
    )
}

/// Whether a name is subject to the warning.
fn counted(name: &str) -> bool {
    !name.starts_with('_')
}

struct Counter<'v> {
    is_var: &'v dyn Fn(&str) -> bool,
    /// Names bound by `ν` in the clause: channels and futures, not variables.
    names: Vec<String>,
    /// Each variable with its first position and the number of its occurrences.
    seen: Vec<(String, Pos, u32)>,
}

impl Counter<'_> {
    fn occurs(&mut self, name: &str, pos: Pos) {
        if !(self.is_var)(name) || !counted(name) || self.names.iter().any(|n| n == name) {
            return;
        }
        match self.seen.iter_mut().find(|(n, _, _)| n == name) {
            Some((_, _, k)) => *k += 1,
            None => self.seen.push((name.to_string(), pos, 1)),
        }
    }

    fn term(&mut self, t: &STerm) {
        match t {
            STerm::Ident(name, pos) | STerm::End(name, _, pos) => self.occurs(name, *pos),
            STerm::Int(..) | STerm::Rat(..) | STerm::Str(..) => {}
            STerm::App(_, args, _) | STerm::SetLit(args, _) => args.iter().for_each(|a| self.term(a)),
            STerm::Asc(t, _, _) | STerm::Neg(t, _) => self.term(t),
            STerm::Arith(_, a, b, _) => {
                self.term(a);
                self.term(b);
            }
            STerm::List(elems, tail, _) => {
                elems.iter().for_each(|e| self.term(e));
                if let Some(t) = tail {
                    self.term(t);
                }
            }
        }
    }

    fn cond(&mut self, c: &SCond) {
        for atom in &c.atoms {
            match atom {
                SAtom::Call(q) => q.args.iter().for_each(|a| self.term(a)),
                SAtom::Cmp(_, a, b, _) | SAtom::Eq(a, b, _) => {
                    self.term(a);
                    self.term(b);
                }
            }
        }
    }

    fn act(&mut self, a: &SAct) {
        match a {
            SAct::Send(k, _, t, ws, pos) => {
                self.occurs(k, *pos);
                self.term(t);
                for w in ws {
                    match w {
                        SActual::Term(t) => self.term(t),
                        SActual::Bang(name, pos) => self.occurs(name, *pos),
                    }
                }
            }
            SAct::Group(w, q, es, pos) => {
                self.occurs(q, *pos);
                for e in std::iter::once(w).chain(es) {
                    match e {
                        SActual::Term(t) => self.term(t),
                        SActual::Bang(name, pos) => self.occurs(name, *pos),
                    }
                }
            }
            SAct::App(f, es, pos, _) | SAct::Spawn(f, es, pos) => {
                // In the formal syntax a receive `c(x)` is written as a call.
                self.occurs(f, *pos);
                for e in es {
                    match e {
                        SActual::Term(t) => self.term(t),
                        SActual::Bang(name, pos) => self.occurs(name, *pos),
                    }
                }
            }
            SAct::Recv(k, _, x, ys, pos) => {
                self.occurs(k, *pos);
                self.occurs(x, *pos);
                ys.iter().for_each(|y| self.occurs(y, *pos));
            }
            SAct::Wait(k, x, pos) => {
                self.occurs(k, *pos);
                self.occurs(x, *pos);
            }
            SAct::Unify(a, b, _) | SAct::Cmp(_, a, b, _) => {
                self.term(a);
                self.term(b);
            }
            SAct::Bind(w, _, t, pos) => {
                self.occurs(w, *pos);
                self.term(t);
            }
            SAct::Once(c) => self.cond(c),
            SAct::All(_, d, t, c, _) => {
                self.term(d);
                self.term(t);
                self.cond(c);
            }
            SAct::Not(q, _) => q.args.iter().for_each(|a| self.term(a)),
            SAct::Agg(a) => {
                self.term(&a.dest);
                // The tuple names its variables, and the atom uses them: two occurrences.
                for (z, _, pos) in &a.tuple {
                    self.occurs(z, *pos);
                }
                a.atom.args.iter().for_each(|t| self.term(t));
            }
        }
    }

    fn proc(&mut self, p: &SProc) {
        let mut p = p;
        loop {
            match p {
                SProc::Nil => return,
                SProc::Seq(a, rest) => {
                    self.act(a);
                    p = rest;
                }
                SProc::If(c, a, b) => {
                    self.cond(c);
                    self.proc(a);
                    p = b;
                }
                SProc::Par(a, b) => {
                    self.proc(a);
                    p = b;
                }
                SProc::On(k, _, x, ys, a, b, pos) => {
                    self.occurs(k, *pos);
                    self.occurs(x, *pos);
                    ys.iter().for_each(|y| self.occurs(y, *pos));
                    self.proc(a);
                    p = b;
                }
                SProc::NewChan(_, _, _, _, rest, _) | SProc::NewFut(_, _, rest, _) => p = rest,
                SProc::Exists(name, _, rest, pos) => {
                    self.occurs(name, *pos);
                    p = rest;
                }
            }
        }
    }

    fn warnings(self, out: &mut Vec<Diag>) {
        out.extend(self.seen.into_iter().filter(|(_, _, k)| *k == 1).map(|(n, pos, _)| message(&n, pos)));
    }
}

/// The names bound by `ν` in a process.
fn nu_names(p: &SProc, out: &mut Vec<String>) {
    let mut p = p;
    loop {
        match p {
            SProc::Nil => return,
            SProc::Seq(_, rest) | SProc::Exists(_, _, rest, _) => p = rest,
            SProc::If(_, a, b) | SProc::Par(a, b) | SProc::On(_, _, _, _, a, b, _) => {
                nu_names(a, out);
                p = b;
            }
            SProc::NewChan(name, _, _, _, rest, _) | SProc::NewFut(name, _, rest, _) => {
                out.push(name.clone());
                p = rest;
            }
        }
    }
}

/// The variables of each clause and of the initial process that occur only once, as
/// written: the warnings, in the order of the text. `is_var` tells a variable from the
/// other identifiers of the program.
pub(crate) fn singletons(items: &[SItem], is_var: &dyn Fn(&str) -> bool) -> Vec<Diag> {
    let mut out = Vec::new();
    for item in items {
        let (body, head, guard) = match item {
            SItem::Clause { params, guard, body, .. } => (body, params.as_slice(), guard.as_ref()),
            SItem::Main { body, .. } => (body, &[][..], None),
            _ => continue,
        };
        let mut c = Counter { is_var, names: Vec::new(), seen: Vec::new() };
        nu_names(body, &mut c.names);
        head.iter().for_each(|t| c.term(t));
        if let Some(g) = guard {
            for (name, _, pos) in &g.binders {
                c.occurs(name, *pos);
            }
            c.cond(&g.cond);
        }
        c.proc(body);
        c.warnings(&mut out);
    }
    out
}
