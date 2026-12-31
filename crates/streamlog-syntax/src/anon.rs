//! The anonymous variable `_` (docs/language/syntax.md, *The anonymous variable*). Each occurrence
//! of `_` in a clause or in the initial process is a variable of its own, in both syntaxes:
//! before anything else reads the program, every occurrence is renamed apart, to a spelling
//! no program can write (`_#1`, `_#2`, …). The lowering gives such a variable the name `_`,
//! and the printers write it as `_` again. Where nothing binds it (a head binds the `_` of
//! its parameters, a receive or a `wait` the one it receives), it is bound by `∃` at the
//! front of its clause body, with the type the declarations give it, as an implicit variable
//! of the KL1-flavoured syntax is.

use crate::ast::{SAct, SActual, SAtom, SCond, SItem, SProc, SProgram, STerm};
use crate::lexer::{Diag, Pos};

/// The spelling `_`, and the name of every anonymous variable.
pub(crate) const ANON: &str = streamlog_core::ANONYMOUS;

/// Whether a name is an occurrence of `_` renamed apart.
pub(crate) fn is_anonymous(name: &str) -> bool {
    name.starts_with("_#")
}

struct Renamer {
    next: u32,
    /// Whether the body being renamed has an occurrence of `_`.
    seen: bool,
}

impl Renamer {
    fn fresh(&mut self) -> String {
        self.next += 1;
        format!("_#{}", self.next)
    }

    /// A name in a place where `_` cannot stand: a binder that names a channel or a future,
    /// a channel, a future or a procedure.
    fn not_here(name: &str, pos: Pos, what: &str) -> Result<(), Diag> {
        if name == ANON {
            return Err(Diag::at(
                pos,
                format!("`_` is the anonymous variable and cannot be {what}; write a name"),
            ));
        }
        Ok(())
    }

    fn var(&mut self, name: &mut String) {
        if name == ANON {
            *name = self.fresh();
            self.seen = true;
        }
    }

    fn term(&mut self, t: &mut STerm) {
        match t {
            STerm::Ident(name, _) => self.var(name),
            STerm::Int(..) | STerm::Rat(..) | STerm::Str(..) | STerm::End(..) => {}
            STerm::App(_, args, _) | STerm::SetLit(args, _) => args.iter_mut().for_each(|a| self.term(a)),
            STerm::Asc(t, _, _) | STerm::Neg(t, _) => self.term(t),
            STerm::Arith(_, a, b, _) => {
                self.term(a);
                self.term(b);
            }
            STerm::List(elems, tail, _) => {
                elems.iter_mut().for_each(|e| self.term(e));
                if let Some(t) = tail {
                    self.term(t);
                }
            }
        }
    }

    fn cond(&mut self, c: &mut SCond) {
        for atom in &mut c.atoms {
            match atom {
                SAtom::Call(q) => q.args.iter_mut().for_each(|a| self.term(a)),
                SAtom::Cmp(_, a, b, _) | SAtom::Eq(a, b, _) => {
                    self.term(a);
                    self.term(b);
                }
            }
        }
    }

    fn actuals(&mut self, es: &mut [SActual]) -> Result<(), Diag> {
        for e in es {
            match e {
                SActual::Term(t) => self.term(t),
                SActual::Bang(name, pos) => Self::not_here(name, *pos, "the capability of a future")?,
            }
        }
        Ok(())
    }

    fn act(&mut self, a: &mut SAct) -> Result<(), Diag> {
        match a {
            SAct::Send(k, _, t, ws, pos) => {
                Self::not_here(k, *pos, "a channel")?;
                self.term(t);
                for w in ws.iter() {
                    if let SActual::Bang(name, pos) | SActual::Term(STerm::Ident(name, pos)) = w {
                        Self::not_here(name, *pos, "a capability sent with a message")?;
                    }
                }
            }
            SAct::Group(w, q, es, pos) => {
                if let SActual::Bang(name, wpos) | SActual::Term(STerm::Ident(name, wpos)) = w {
                    Self::not_here(name, *wpos, "the capability of a group")?;
                }
                Self::not_here(q, *pos, "called")?;
                self.actuals(es)?;
            }
            SAct::App(f, es, pos, _) | SAct::Spawn(f, es, pos) => {
                Self::not_here(f, *pos, "called or received from")?;
                self.actuals(es)?;
            }
            SAct::Recv(k, _, x, ys, pos) => {
                Self::not_here(k, *pos, "a channel or a future")?;
                self.var(x);
                for y in ys.iter() {
                    Self::not_here(y, *pos, "a capability bound by a receive")?;
                }
            }
            SAct::Wait(k, x, pos) => {
                Self::not_here(k, *pos, "a channel or a future")?;
                self.var(x);
            }
            SAct::Unify(a, b, _) | SAct::Cmp(_, a, b, _) => {
                self.term(a);
                self.term(b);
            }
            SAct::Bind(w, _, t, pos) => {
                Self::not_here(w, *pos, "bound with `:=`")?;
                self.term(t);
            }
            SAct::Once(c) => self.cond(c),
            SAct::All(_, d, t, c, _) => {
                self.term(d);
                self.term(t);
                self.cond(c);
            }
            SAct::Not(q, _) => q.args.iter_mut().for_each(|a| self.term(a)),
            SAct::Agg(a) => {
                self.term(&mut a.dest);
                a.atom.args.iter_mut().for_each(|t| self.term(t));
            }
        }
        Ok(())
    }

    fn proc(&mut self, p: &mut SProc) -> Result<(), Diag> {
        // Iterative along sequences, so that a long sequence needs no deep stack.
        let mut p = p;
        loop {
            match p {
                SProc::Nil => return Ok(()),
                SProc::Seq(a, rest) => {
                    self.act(a)?;
                    p = rest;
                }
                SProc::If(c, a, b) => {
                    self.cond(c);
                    self.proc(a)?;
                    p = b;
                }
                SProc::Par(a, b) => {
                    self.proc(a)?;
                    p = b;
                }
                SProc::On(k, _, x, ys, a, b, pos) => {
                    Self::not_here(k, *pos, "a channel")?;
                    self.var(x);
                    for y in ys.iter() {
                        Self::not_here(y, *pos, "a capability bound by a receive")?;
                    }
                    self.proc(a)?;
                    p = b;
                }
                SProc::NewChan(name, _, _, _, rest, pos) => {
                    Self::not_here(name, *pos, "bound by `ν` or `new`")?;
                    p = rest;
                }
                SProc::NewFut(name, _, rest, pos) => {
                    Self::not_here(name, *pos, "bound by `ν` or `new`")?;
                    p = rest;
                }
                SProc::Exists(name, _, rest, pos) => {
                    Self::not_here(name, *pos, "bound by `∃` or `exists`: it is bound where it stands")?;
                    p = rest;
                }
            }
        }
    }
}

/// Renames every occurrence of `_` in the clauses and the initial process apart, and refuses
/// it where it cannot stand: in a table row, and as a channel, a future or a binder. Says
/// for each item whether its body has an occurrence of `_`.
pub(crate) fn anonymize(prog: &mut SProgram) -> Result<Vec<bool>, Diag> {
    let mut r = Renamer { next: 0, seen: false };
    let mut seen = Vec::with_capacity(prog.items.len());
    for item in &mut prog.items {
        r.seen = false;
        match item {
            SItem::Clause { params, guard, body, .. } => {
                params.iter_mut().for_each(|t| r.term(t));
                // A `_` in the head is bound by the head; a clause with a guard, or with
                // patterns, is translated and its variables bound by `crate::clauses`.
                r.seen = false;
                if let Some(g) = guard {
                    for (name, _, pos) in &g.binders {
                        Renamer::not_here(
                            name,
                            *pos,
                            "bound by `∃` or `exists`: it is bound where it stands",
                        )?;
                    }
                    r.cond(&mut g.cond);
                }
                r.proc(body)?;
            }
            SItem::Main { body, .. } => r.proc(body)?,
            SItem::Table { rows, pos, .. } => {
                if rows.iter().flatten().any(mentions_anon) {
                    return Err(Diag::at(
                        *pos,
                        "a table row holds values only, and `_` is a variable (§1.6)",
                    ));
                }
            }
            SItem::Data { .. } | SItem::Ext { .. } | SItem::Pred { .. } | SItem::Proc { .. } => {}
        }
        seen.push(r.seen);
    }
    Ok(seen)
}

fn mentions_anon(t: &STerm) -> bool {
    match t {
        STerm::Ident(name, _) => name == ANON,
        STerm::Int(..) | STerm::Rat(..) | STerm::Str(..) | STerm::End(..) => false,
        STerm::App(_, args, _) | STerm::SetLit(args, _) => args.iter().any(mentions_anon),
        STerm::Asc(t, _, _) | STerm::Neg(t, _) => mentions_anon(t),
        STerm::Arith(_, a, b, _) => mentions_anon(a) || mentions_anon(b),
        STerm::List(elems, tail, _) => {
            elems.iter().any(mentions_anon) || tail.as_deref().is_some_and(mentions_anon)
        }
    }
}
