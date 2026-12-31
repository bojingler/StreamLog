//! Patterns in clause heads and clause sets of procedures (docs/language/syntax.md, *Patterns* and
//! *Clause sets*; specification v0.11, Appendix C). A translation into the clauses of §1.6,
//! after `_` is renamed apart (`crate::anon`) and before the implicit variables of the
//! KL1-flavoured syntax are bound (`crate::kl1::close_all`):
//!
//! - A pure clause whose head has patterns becomes a clause with variables only. Its body
//!   begins with the equations of the patterns, those of the `+` positions first, so that a
//!   call whose arguments do not match fails before the body runs. An output pattern with a
//!   variable that is not ground after the input equations is written once more at the end:
//!   the checker tracks no aliasing (§2.1), and the second equation says that the output is
//!   ground once the body has grounded that variable.
//! - The clauses of a procedure become one clause, a chain of `if`s in textual order whose
//!   conditions are the equations of the patterns followed by the guard. The set must cover
//!   every value, so the last clause needs no condition: its equations become actions, and
//!   the chain has no failing branch (case N42 of v0.11 shows that it could not have one).
//!
//! The variables of each clause are bound by `∃` in front of its branch, at the types the
//! declarations give them. The clauses as written are kept for the printers
//! ([`SProgram::written`]). This step also checks what only the source can say: where
//! patterns may stand, that the clauses of a procedure stand together, cover every value and
//! can each apply ([`crate::coverage`]).

use crate::ast::*;
use crate::coverage::{Pat, later, pat, show, useful};
use crate::kl1::{Decls, Scope, close_binders, close_parts, core_ty, fill_tuples, is_variable};
use crate::lexer::{Diag, Pos};
use crate::lower::prelude_reserved;
use crate::singletons::singletons;
use std::collections::{BTreeMap, BTreeSet, VecDeque};
use streamlog_core::{PRELUDE_CTORS, Ty, is_builtin_symbol};

type PResult<T> = Result<T, Diag>;

/// What a parameter position takes.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum Slot {
    In,
    Out,
    Prom,
}

impl Slot {
    fn of(p: &SParam) -> Slot {
        match p {
            SParam::Val(SMode::In, _) => Slot::In,
            SParam::Val(SMode::Out, _) => Slot::Out,
            SParam::Prom(_) => Slot::Prom,
        }
    }

    fn ty(p: &SParam) -> &STy {
        match p {
            SParam::Val(_, t) | SParam::Prom(t) => t,
        }
    }
}

/// One clause as the parser gave it.
struct Clause {
    params: Vec<STerm>,
    guard: Option<SGuard>,
    body: SProc,
    pos: Pos,
}

/// The head of a clause, position by position: a variable that becomes the parameter, or a
/// pattern that becomes an equation with a generated parameter.
enum Arg {
    Var(String),
    Pattern(STerm),
}

struct Env {
    kl1: bool,
    decls: Decls,
    /// The declared signatures: predicates and tables (`false`) and procedures (`true`).
    sigs: BTreeMap<String, (bool, Vec<SParam>)>,
    /// The identifiers that are not variables in the formal syntax: constants and
    /// constructors, environment channels, predicates, tables and procedures.
    globals: BTreeSet<String>,
}

impl Env {
    fn of(prog: &SProgram) -> Env {
        let decls = Decls::of(prog);
        let mut sigs = BTreeMap::new();
        let mut globals: BTreeSet<String> = decls.ctors.keys().cloned().collect();
        for item in &prog.items {
            match item {
                SItem::Pred { name, params, .. } | SItem::Table { name, params, .. } => {
                    sigs.insert(name.clone(), (false, params.clone()));
                    globals.insert(name.clone());
                }
                SItem::Proc { name, params, .. } => {
                    sigs.insert(name.clone(), (true, params.clone()));
                    globals.insert(name.clone());
                }
                SItem::Ext { name, .. } => {
                    globals.insert(name.clone());
                }
                _ => {}
            }
        }
        Env { kl1: prog.kl1, decls, sigs, globals }
    }

    /// Whether an identifier in a term is a variable: in the KL1-flavoured syntax by its
    /// spelling, in the formal syntax when it names nothing declared (docs/language/syntax.md, *How
    /// identifiers are resolved*).
    fn is_var(&self, name: &str) -> bool {
        if self.kl1 { is_variable(name) } else { !self.globals.contains(name) && !is_builtin_symbol(name) }
    }

    /// The variables of a pattern, in order of first occurrence, added to `out`.
    fn vars(&self, t: &STerm, out: &mut Vec<String>) {
        match t {
            STerm::Ident(name, _) => {
                if self.is_var(name) && !out.contains(name) {
                    out.push(name.clone());
                }
            }
            STerm::Int(..) | STerm::Rat(..) | STerm::Str(..) | STerm::End(..) => {}
            STerm::App(_, args, _) | STerm::SetLit(args, _) => args.iter().for_each(|a| self.vars(a, out)),
            STerm::Asc(t, _, _) | STerm::Neg(t, _) => self.vars(t, out),
            STerm::Arith(_, a, b, _) => {
                self.vars(a, out);
                self.vars(b, out);
            }
            STerm::List(elems, tail, _) => {
                elems.iter().for_each(|e| self.vars(e, out));
                if let Some(t) = tail {
                    self.vars(t, out);
                }
            }
        }
    }

    fn mentions_anon(&self, t: &STerm) -> bool {
        let mut vs = Vec::new();
        self.vars(t, &mut vs);
        vs.iter().any(|v| crate::anon::is_anonymous(v))
    }

    /// Refuses a set pattern with a variable: a set is matched as a value.
    fn ground_sets(&self, t: &STerm) -> PResult<()> {
        match t {
            STerm::SetLit(elems, pos) => {
                let mut vs = Vec::new();
                elems.iter().for_each(|e| self.vars(e, &mut vs));
                if let Some(v) = vs.first() {
                    let v = if crate::anon::is_anonymous(v) { "_" } else { v };
                    return Err(Diag::at(
                        *pos,
                        format!(
                            "a set in a pattern is a value and has no variables (here `{v}`): a set with variables has no canonical order to match against; write a variable and take the set apart in the body (docs/language/syntax.md, *Patterns*)"
                        ),
                    ));
                }
                Ok(())
            }
            STerm::App(_, args, _) => args.iter().try_for_each(|a| self.ground_sets(a)),
            STerm::Asc(t, _, _) => self.ground_sets(t),
            STerm::List(elems, tail, _) => {
                elems.iter().try_for_each(|e| self.ground_sets(e))?;
                tail.as_deref().map_or(Ok(()), |t| self.ground_sets(t))
            }
            _ => Ok(()),
        }
    }

    /// The head of a clause of `head`, position by position, with the checks that do not
    /// depend on the other clauses. `procedure`: patterns stand at `+` value parameters only.
    fn args(&self, head: &str, params: &[STerm], sig: &[SParam], procedure: bool) -> PResult<Vec<Arg>> {
        let mut seen: Vec<(String, Slot)> = Vec::new();
        let mut args = Vec::new();
        for (i, (t, p)) in params.iter().zip(sig).enumerate() {
            let slot = Slot::of(p);
            self.ground_sets(t)?;
            let n = i + 1;
            if slot != Slot::In && self.mentions_anon(t) {
                let (what, why) = match slot {
                    Slot::Prom => ("the promise parameter", "bound or passed on"),
                    _ => ("the output parameter", "bound by the body"),
                };
                return Err(Diag::at(
                    t.pos(),
                    format!(
                        "`_` stands at {what} {n} of `{head}`, where nothing else can refer to it, so it would never be {why}; write a variable"
                    ),
                ));
            }
            let mut vs = Vec::new();
            self.vars(t, &mut vs);
            // A promise is linear: it occurs once in the head, wherever it stands (§1.6). So
            // does an output of a procedure, since a second occurrence would be a pattern
            // there, and its body binds it (docs/language/syntax.md, *Clause sets*).
            for v in &vs {
                if let Some((_, earlier)) = seen.iter().find(|(s, _)| s == v) {
                    let out = |s: &Slot| procedure && *s == Slot::Out;
                    if slot == Slot::Prom || *earlier == Slot::Prom || out(&slot) || out(earlier) {
                        return Err(Diag::at(
                            t.pos(),
                            format!(
                                "clause heads are linear: parameter `{v}` occurs twice in the head of `{head}` (§1.6)"
                            ),
                        ));
                    }
                }
            }
            match t {
                STerm::Ident(v, _) if self.is_var(v) && !seen.iter().any(|(s, _)| s == v) => {
                    args.push(Arg::Var(v.clone()));
                }
                _ if procedure && slot != Slot::In => {
                    let what = if slot == Slot::Prom { "a promise" } else { "an output" };
                    return Err(Diag::at(
                        t.pos(),
                        format!(
                            "a pattern stands only at a `+` value parameter of a procedure: parameter {n} of `{head}` is {what}, which the body binds; write a variable there (docs/language/syntax.md, *Clause sets*)"
                        ),
                    ));
                }
                _ => args.push(Arg::Pattern(t.clone())),
            }
            seen.extend(vs.into_iter().map(|v| (v, slot)));
        }
        Ok(args)
    }
}

/// A sequence of actions in front of a process.
fn prepend(acts: Vec<SAct>, body: SProc) -> SProc {
    acts.into_iter().rev().fold(body, |rest, a| SProc::Seq(a, Box::new(rest)))
}

/// A sequence of actions at the end of every branch of a pure goal.
fn append(body: SProc, acts: &[SAct]) -> SProc {
    match body {
        SProc::Nil => prepend(acts.to_vec(), SProc::Nil),
        SProc::Seq(a, rest) => SProc::Seq(a, Box::new(append(*rest, acts))),
        SProc::Exists(x, ty, rest, pos) => SProc::Exists(x, ty, Box::new(append(*rest, acts)), pos),
        SProc::If(c, a, b) => SProc::If(c, Box::new(append(*a, acts)), Box::new(append(*b, acts))),
        // Not a pure goal: the lowering refuses it.
        other => other,
    }
}

fn wrap(binders: &[(String, STy, Pos)], body: SProc) -> SProc {
    binders
        .iter()
        .rev()
        .fold(body, |rest, (x, ty, pos)| SProc::Exists(x.clone(), ty.clone(), Box::new(rest), *pos))
}

/// Applies `f` to every identifier of a term, a condition or a process: variables, names,
/// channels and callees alike.
trait Idents {
    fn idents(&mut self, f: &mut dyn FnMut(&mut String));
}

impl Idents for STerm {
    fn idents(&mut self, f: &mut dyn FnMut(&mut String)) {
        match self {
            STerm::Ident(name, _) | STerm::End(name, _, _) => f(name),
            STerm::Int(..) | STerm::Rat(..) | STerm::Str(..) => {}
            STerm::App(_, args, _) | STerm::SetLit(args, _) => args.iter_mut().for_each(|a| a.idents(f)),
            STerm::Asc(t, _, _) | STerm::Neg(t, _) => t.idents(f),
            STerm::Arith(_, a, b, _) => {
                a.idents(f);
                b.idents(f);
            }
            STerm::List(elems, tail, _) => {
                elems.iter_mut().for_each(|e| e.idents(f));
                if let Some(t) = tail {
                    t.idents(f);
                }
            }
        }
    }
}

impl Idents for SCond {
    fn idents(&mut self, f: &mut dyn FnMut(&mut String)) {
        for atom in &mut self.atoms {
            match atom {
                SAtom::Call(q) => q.args.iter_mut().for_each(|a| a.idents(f)),
                SAtom::Cmp(_, a, b, _) | SAtom::Eq(a, b, _) => {
                    a.idents(f);
                    b.idents(f);
                }
            }
        }
    }
}

impl Idents for SAct {
    fn idents(&mut self, f: &mut dyn FnMut(&mut String)) {
        match self {
            SAct::Send(k, _, t, ws, _) => {
                f(k);
                t.idents(f);
                for w in ws {
                    match w {
                        SActual::Term(t) => t.idents(f),
                        SActual::Bang(name, _) => f(name),
                    }
                }
            }
            SAct::Group(w, q, es, _) => {
                match w {
                    SActual::Term(t) => t.idents(f),
                    SActual::Bang(name, _) => f(name),
                }
                f(q);
                for e in es {
                    match e {
                        SActual::Term(t) => t.idents(f),
                        SActual::Bang(name, _) => f(name),
                    }
                }
            }
            SAct::App(callee, es, ..) | SAct::Spawn(callee, es, _) => {
                f(callee);
                for e in es {
                    match e {
                        SActual::Term(t) => t.idents(f),
                        SActual::Bang(name, _) => f(name),
                    }
                }
            }
            SAct::Recv(k, _, x, ys, _) => {
                f(k);
                f(x);
                ys.iter_mut().for_each(&mut *f);
            }
            SAct::Wait(k, x, _) => {
                f(k);
                f(x);
            }
            SAct::Unify(a, b, _) | SAct::Cmp(_, a, b, _) => {
                a.idents(f);
                b.idents(f);
            }
            SAct::Bind(w, _, t, _) => {
                f(w);
                t.idents(f);
            }
            SAct::Once(c) => c.idents(f),
            SAct::All(_, d, t, c, _) => {
                d.idents(f);
                t.idents(f);
                c.idents(f);
            }
            SAct::Not(q, _) => q.args.iter_mut().for_each(|a| a.idents(f)),
            SAct::Agg(a) => {
                a.dest.idents(f);
                for (z, _, _) in &mut a.tuple {
                    f(z);
                }
                a.atom.args.iter_mut().for_each(|t| t.idents(f));
            }
        }
    }
}

impl Idents for SProc {
    fn idents(&mut self, f: &mut dyn FnMut(&mut String)) {
        let mut p = self;
        loop {
            match p {
                SProc::Nil => return,
                SProc::Seq(a, rest) => {
                    a.idents(f);
                    p = rest;
                }
                SProc::If(c, a, b) => {
                    c.idents(f);
                    a.idents(f);
                    p = b;
                }
                SProc::Par(a, b) => {
                    a.idents(f);
                    p = b;
                }
                SProc::On(k, _, x, ys, a, b, _) => {
                    f(k);
                    f(x);
                    ys.iter_mut().for_each(&mut *f);
                    a.idents(f);
                    p = b;
                }
                SProc::NewChan(name, _, _, _, rest, _)
                | SProc::NewFut(name, _, rest, _)
                | SProc::Exists(name, _, rest, _) => {
                    f(name);
                    p = rest;
                }
            }
        }
    }
}

impl Clause {
    /// Every identifier the clause mentions.
    fn mentions(&self) -> BTreeSet<String> {
        let mut out = BTreeSet::new();
        let mut copy = (self.params.clone(), self.guard.clone(), self.body.clone());
        let mut add = |n: &mut String| {
            out.insert(n.clone());
        };
        copy.0.iter_mut().for_each(|t| t.idents(&mut add));
        if let Some(g) = &mut copy.1 {
            g.binders.iter_mut().for_each(|(n, _, _)| add(n));
            g.cond.idents(&mut add);
        }
        copy.2.idents(&mut add);
        out
    }

    /// Renames identifiers throughout the clause.
    fn rename(&mut self, map: &BTreeMap<String, String>) {
        if map.is_empty() {
            return;
        }
        let mut f = |n: &mut String| {
            if let Some(to) = map.get(n.as_str()) {
                *n = to.clone();
            }
        };
        self.params.iter_mut().for_each(|t| t.idents(&mut f));
        if let Some(g) = &mut self.guard {
            g.cond.idents(&mut f);
        }
        self.body.idents(&mut f);
    }
}

/// Translates the clauses with patterns or guards, and the clause sets of procedures, and
/// records the clauses as written. Also finds the variables that occur only once (as
/// warnings) and checks that the clauses of a procedure stand together. `anon` says for each
/// item whether its body has an anonymous variable still to bind; it is kept in step with
/// the items, and a translated clause has none left.
/// The variables of a query asked of a program, in order of first occurrence
/// (docs/reference/queries.md, *Queries*): in the KL1-flavoured syntax by their spelling, in the formal
/// syntax the identifiers that name nothing that `context` declares, as in a clause head.
pub(crate) fn query_vars(context: &SProgram, cond: &SCond) -> Vec<String> {
    let env = Env::of(context);
    let mut out = Vec::new();
    for atom in &cond.atoms {
        match atom {
            SAtom::Call(q) => q.args.iter().for_each(|a| env.vars(a, &mut out)),
            SAtom::Cmp(_, a, b, _) | SAtom::Eq(a, b, _) => {
                env.vars(a, &mut out);
                env.vars(b, &mut out);
            }
        }
    }
    out
}

/// No constructor is declared twice. What follows looks a constructor up by its name, for the type
/// of a pattern and for the others of its data type, before the lowering judges the declarations.
fn constructors_differ(prog: &SProgram) -> PResult<()> {
    let mut seen = BTreeSet::new();
    for item in &prog.items {
        let SItem::Data { alts, pos, .. } = item else { continue };
        for (name, _) in alts {
            if PRELUDE_CTORS.contains(&name.as_str()) {
                return Err(Diag::at(*pos, prelude_reserved(name)));
            }
            if !seen.insert(name.as_str()) {
                return Err(Diag::at(
                    *pos,
                    format!(
                        "`{name}` is already declared as a constant or constructor; the symbol classes are pairwise disjoint (§1.1)"
                    ),
                ));
            }
        }
    }
    Ok(())
}

pub(crate) fn translate(prog: &mut SProgram, anon: &mut Vec<bool>) -> PResult<()> {
    constructors_differ(prog)?;
    let env = Env::of(prog);
    prog.warnings = singletons(&prog.items, &|n| env.is_var(n));
    stand_together(&prog.items, &env)?;
    let mut items: VecDeque<(SItem, bool)> =
        std::mem::take(&mut prog.items).into_iter().zip(anon.drain(..)).collect();
    let mut out = Vec::with_capacity(items.len());
    let mut written: BTreeMap<String, Vec<Option<SWritten>>> = BTreeMap::new();
    while let Some((item, has_anon)) = items.pop_front() {
        let SItem::Clause { head, params, guard, body, pos } = item else {
            out.push((item, has_anon));
            continue;
        };
        match env.sigs.get(&head) {
            Some((true, sig)) => {
                let mut set = vec![Clause { params, guard, body, pos }];
                while let Some((SItem::Clause { head: h, .. }, _)) = items.front() {
                    if *h != head {
                        break;
                    }
                    let Some((SItem::Clause { params, guard, body, pos, .. }, _)) = items.pop_front() else {
                        unreachable!()
                    };
                    set.push(Clause { params, guard, body, pos });
                }
                match env.clause_set(&head, sig, set)? {
                    Ok((clause, ws)) => {
                        written.insert(head.clone(), ws.into_iter().map(Some).collect());
                        out.push((clause, false));
                    }
                    Err(c) => out.push((
                        SItem::Clause { head, params: c.params, guard: c.guard, body: c.body, pos: c.pos },
                        has_anon,
                    )),
                }
            }
            Some((false, sig)) => {
                let entry = written.entry(head.clone()).or_default();
                match env.pure_clause(&head, sig, Clause { params, guard, body, pos })? {
                    Ok((clause, w)) => {
                        entry.push(Some(w));
                        out.push((clause, false));
                    }
                    Err(c) => {
                        entry.push(None);
                        out.push((
                            SItem::Clause {
                                head,
                                params: c.params,
                                guard: c.guard,
                                body: c.body,
                                pos: c.pos,
                            },
                            has_anon,
                        ));
                    }
                }
            }
            // Not declared: the lowering says so.
            None => out.push((SItem::Clause { head, params, guard, body, pos }, has_anon)),
        }
    }
    written.retain(|_, ws| ws.iter().any(Option::is_some));
    prog.written = written;
    (prog.items, *anon) = out.into_iter().unzip();
    Ok(())
}

/// Refuses clauses of one procedure that do not stand together: their order is their
/// meaning, so another item between them would be easy to misread.
fn stand_together(items: &[SItem], env: &Env) -> PResult<()> {
    let mut last: BTreeMap<&str, (usize, Pos)> = BTreeMap::new();
    for (i, item) in items.iter().enumerate() {
        if let SItem::Clause { head, pos, .. } = item {
            if env.sigs.get(head).is_some_and(|(proc, _)| *proc) {
                if let Some((j, earlier)) = last.get(head.as_str()) {
                    if *j + 1 != i {
                        return Err(Diag::at(
                            *pos,
                            format!(
                                "the clauses of `{head}` do not stand together: this one is apart from the one at line {}; they are tried in textual order, so a procedure's clauses stand one after another (docs/language/syntax.md, *Clause sets*)",
                                earlier.line
                            ),
                        ));
                    }
                }
                last.insert(head, (i, *pos));
            }
        }
    }
    Ok(())
}

impl Env {
    /// The types of the parameters of `head`, for the inference of binder types.
    fn param_tys(&self, head: &str) -> Vec<Ty> {
        self.decls.procs.get(head).or_else(|| self.decls.preds.get(head)).cloned().unwrap_or_default()
    }

    /// The binders in front of a clause body or branch: its implicit variables, with types.
    /// `scope` holds the parameters; `patterns` the variables of the patterns, which are
    /// implicit in the formal syntax as well.
    fn close(
        &self,
        scope: &mut Scope,
        body: &SProc,
        patterns: &[String],
    ) -> PResult<Vec<(String, STy, Pos)>> {
        close_binders(&self.decls, scope, body, !self.kl1, patterns)
    }

    /// A pure clause whose head has patterns, translated; `Err` gives back a clause that
    /// needs no translation.
    #[allow(clippy::type_complexity)]
    fn pure_clause(
        &self,
        head: &str,
        sig: &[SParam],
        c: Clause,
    ) -> PResult<Result<(SItem, SWritten), Clause>> {
        if let Some(g) = &c.guard {
            return Err(Diag::at(
                g.pos,
                format!(
                    "a clause of the pure predicate `{head}` has no guard: a pure goal has no `if`, and backtracking needs no commit, so write the test at the front of the body (docs/language/syntax.md, *Patterns*)"
                ),
            ));
        }
        if c.params.len() != sig.len() {
            return Ok(Err(c));
        }
        let args = self.args(head, &c.params, sig, false)?;
        if args.iter().all(|a| matches!(a, Arg::Var(_))) {
            return Ok(Err(c));
        }
        let slots: Vec<Slot> = sig.iter().map(Slot::of).collect();
        let mut names = Vec::new();
        let mut ground: Vec<String> = Vec::new();
        let mut eqs_in = Vec::new();
        let mut eqs_out = Vec::new();
        let mut pattern_vars = Vec::new();
        for (i, (arg, slot)) in args.iter().zip(&slots).enumerate() {
            match arg {
                Arg::Var(v) => {
                    names.push(v.clone());
                    if *slot == Slot::In {
                        ground.push(v.clone());
                    }
                }
                Arg::Pattern(t) => {
                    let y = format!("#y{}", i + 1);
                    names.push(y.clone());
                    let eq = SAct::Unify(STerm::Ident(y, t.pos()), t.clone(), t.pos());
                    if *slot == Slot::In {
                        self.vars(t, &mut ground);
                        eqs_in.push(eq);
                    } else {
                        let mut vs = Vec::new();
                        self.vars(t, &mut vs);
                        eqs_out.push((eq, vs));
                    }
                    self.vars(t, &mut pattern_vars);
                }
            }
        }
        pattern_vars.retain(|v| !names.contains(v));
        // The output equations whose patterns are not ground after the input equations are
        // repeated at the end.
        let repeats: Vec<SAct> = eqs_out
            .iter()
            .filter(|(_, vs)| vs.iter().any(|v| !ground.contains(v)))
            .map(|(eq, _)| eq.clone())
            .collect();
        let front: Vec<SAct> = eqs_in.into_iter().chain(eqs_out.into_iter().map(|(eq, _)| eq)).collect();
        let body = prepend(front, append(c.body.clone(), &repeats));
        let tys = self.param_tys(head);
        let mut scope: Scope =
            names.iter().cloned().zip(tys.iter().cloned().chain(std::iter::repeat(Ty::Int))).collect();
        let (binders, tuples) = close_parts(&self.decls, &mut scope, &body, !self.kl1, &pattern_vars)?;
        let mut body = body;
        fill_tuples(&mut body, &tuples);
        let params = names.iter().zip(&c.params).map(|(n, t)| STerm::Ident(n.clone(), t.pos())).collect();
        let clause = SItem::Clause {
            head: head.to_string(),
            params,
            guard: None,
            body: wrap(&binders, body),
            pos: c.pos,
        };
        let mut written_binders = plain_binders(&args, sig, &c.params);
        written_binders.extend(binders);
        // The clause as it is written needs the types of its tuples, too.
        let mut written = c.body;
        fill_tuples(&mut written, &tuples);
        Ok(Ok((
            clause,
            SWritten { binders: written_binders, head: c.params, guard: None, body: written, pos: c.pos },
        )))
    }

    /// The clauses of a procedure, translated into one; `Err` gives back a single clause
    /// that needs no translation.
    #[allow(clippy::type_complexity)]
    fn clause_set(
        &self,
        head: &str,
        sig: &[SParam],
        set: Vec<Clause>,
    ) -> PResult<Result<(SItem, Vec<SWritten>), Clause>> {
        for c in &set {
            if c.params.len() != sig.len() {
                return Err(Diag::at(
                    c.pos,
                    format!(
                        "`{head}` has {} parameter(s), the clause head has {}",
                        sig.len(),
                        c.params.len()
                    ),
                ));
            }
        }
        let args = set.iter().map(|c| self.args(head, &c.params, sig, true)).collect::<PResult<Vec<_>>>()?;
        if let ([c], [a]) = (set.as_slice(), args.as_slice()) {
            if c.guard.is_none() && a.iter().all(|a| matches!(a, Arg::Var(_))) {
                let c = set.into_iter().next().expect("one clause");
                return Ok(Err(c));
            }
        }
        self.coverage(head, sig, &set, &args)?;
        if let Some(g) = set.last().and_then(|c| c.guard.as_ref()) {
            return Err(Diag::at(
                g.pos,
                format!(
                    "the last clause of `{head}` has a guard, so its clauses do not cover every value: a clause with a guard covers nothing; add a clause without one (docs/language/syntax.md, *Clause sets*)"
                ),
            ));
        }
        let shared = self.shared_names(&set, &args);
        let tys = self.param_tys(head);
        let mut next: Option<SProc> = None;
        let mut written = Vec::with_capacity(set.len());
        let last = set.len() - 1;
        for (j, (c, a)) in set.into_iter().zip(&args).enumerate().rev() {
            let original = (c.params.clone(), c.guard.clone(), c.body.clone());
            let mut c = c;
            // The clause's own parameter variables become the shared parameters.
            let map: BTreeMap<String, String> = a
                .iter()
                .zip(&shared)
                .filter_map(|(a, s)| match a {
                    Arg::Var(v) if v != s => Some((v.clone(), s.clone())),
                    _ => None,
                })
                .collect();
            c.rename(&map);
            let mut atoms = Vec::new();
            let mut pattern_vars = Vec::new();
            for (i, (arg, t)) in a.iter().zip(&c.params).enumerate() {
                if let Arg::Pattern(_) = arg {
                    atoms.push(SAtom::Eq(STerm::Ident(shared[i].clone(), t.pos()), t.clone(), t.pos()));
                    self.vars(t, &mut pattern_vars);
                }
            }
            pattern_vars.retain(|v| !shared.contains(v));
            let (guard_binders, guard_atoms) = match c.guard {
                Some(g) => (g.binders, g.cond.atoms),
                None => (Vec::new(), Vec::new()),
            };
            let mut scope: Scope =
                shared.iter().cloned().zip(tys.iter().cloned().chain(std::iter::repeat(Ty::Int))).collect();
            scope.extend(guard_binders.iter().map(|(n, ty, _)| (n.clone(), core_ty(ty))));
            let (binders, branch) = if j == last {
                // Exhaustive: when no earlier clause applies, this one matches.
                let acts = atoms
                    .into_iter()
                    .map(|atom| match atom {
                        SAtom::Eq(a, b, pos) => SAct::Unify(a, b, pos),
                        _ => unreachable!("pattern atoms are equations"),
                    })
                    .collect();
                let branch = prepend(acts, c.body);
                (self.close(&mut scope, &branch, &pattern_vars)?, branch)
            } else {
                atoms.extend(guard_atoms);
                let cond = SCond { atoms, pos: c.pos };
                let test = SProc::If(cond, Box::new(c.body), Box::new(SProc::Nil));
                let binders = self.close(&mut scope, &test, &pattern_vars)?;
                let SProc::If(cond, then, _) = test else { unreachable!() };
                (binders, SProc::If(cond, then, Box::new(next.take().expect("a later clause"))))
            };
            next = Some(wrap(&binders, wrap(&guard_binders, branch)));
            let mut written_binders = plain_binders(a, sig, &original.0);
            written_binders.extend(guard_binders);
            written_binders.extend(binders);
            written.push(SWritten {
                binders: written_binders,
                head: original.0,
                guard: original.1.map(|g| g.cond),
                body: original.2,
                pos: c.pos,
            });
        }
        written.reverse();
        let first = &written[0];
        let params = shared.iter().zip(&first.head).map(|(n, t)| STerm::Ident(n.clone(), t.pos())).collect();
        let clause = SItem::Clause {
            head: head.to_string(),
            params,
            guard: None,
            body: next.expect("at least one clause"),
            pos: first.pos,
        };
        Ok(Ok((clause, written)))
    }

    /// The parameter names of the translated clause: a clause's own variable where every
    /// clause either has the same variable there or does not use that name, a generated
    /// name otherwise.
    fn shared_names(&self, set: &[Clause], args: &[Vec<Arg>]) -> Vec<String> {
        let mentions: Vec<BTreeSet<String>> = set.iter().map(Clause::mentions).collect();
        let n = args[0].len();
        let mut names: Vec<String> = Vec::with_capacity(n);
        for i in 0..n {
            let candidate = args.iter().find_map(|a| match &a[i] {
                Arg::Var(v) if !crate::anon::is_anonymous(v) => Some(v.clone()),
                _ => None,
            });
            let fits = |v: &String| {
                !names.contains(v)
                    && args.iter().zip(&mentions).all(|(a, m)| match &a[i] {
                        Arg::Var(w) if w == v => true,
                        _ => !m.contains(v),
                    })
            };
            let name = match candidate {
                Some(v) if fits(&v) => v,
                _ => format!("#y{}", i + 1),
            };
            names.push(name);
        }
        names
    }

    /// Checks that the clauses of a set can each apply and together cover every value of
    /// the `+` value parameters. A clause with a guard, or with a variable twice in its
    /// head, covers nothing.
    fn coverage(&self, head: &str, sig: &[SParam], set: &[Clause], args: &[Vec<Arg>]) -> PResult<()> {
        let inputs: Vec<usize> = (0..sig.len()).filter(|i| Slot::of(&sig[*i]) == Slot::In).collect();
        let is_var = |n: &str| self.is_var(n);
        let mut rows = Vec::with_capacity(set.len());
        for c in set {
            let row: Option<Vec<Pat>> =
                inputs.iter().map(|i| pat(&c.params[*i], &self.decls, &is_var)).collect();
            // An ill-formed pattern is the lowering's to report.
            let Some(row) = row else { return Ok(()) };
            rows.push(row);
        }
        let covers: Vec<bool> = set
            .iter()
            .zip(args)
            .map(|(c, a)| {
                let mut vs = Vec::new();
                let mut total = 0;
                for i in &inputs {
                    let mut own = Vec::new();
                    self.vars(&c.params[*i], &mut own);
                    total += own.len();
                    own.into_iter().for_each(|v| {
                        if !vs.contains(&v) {
                            vs.push(v)
                        }
                    });
                }
                // A variable repeated within one pattern counts as well.
                let repeated = total != vs.len()
                    || a.iter().any(|a| matches!(a, Arg::Pattern(STerm::Ident(v, _)) if self.is_var(v)));
                c.guard.is_none() && !repeated
            })
            .collect();
        for j in 0..set.len() {
            let before: Vec<Vec<Pat>> = (0..j).filter(|i| covers[*i]).map(|i| rows[i].clone()).collect();
            if useful(&before, &rows[j], &self.decls).is_none() {
                let n = j + 1;
                let taker = (0..j)
                    .find(|i| covers[*i] && useful(&[rows[*i].clone()], &rows[j], &self.decls).is_none());
                let why = match taker {
                    Some(i) => format!("clause {} takes every value it matches", i + 1),
                    None => "the clauses before it take every value it matches".to_string(),
                };
                let hint =
                    taker.and_then(|i| self.variable_hint(i, &set[i], &set[j], &inputs)).unwrap_or_default();
                return Err(Diag::at(
                    set[j].pos,
                    format!(
                        "clause {n} of `{head}` can never apply: {why}{hint} (docs/language/syntax.md, *Clause sets*)"
                    ),
                ));
            }
        }
        let all: Vec<Vec<Pat>> = (0..set.len()).filter(|i| covers[*i]).map(|i| rows[i].clone()).collect();
        if let Some(w) = useful(&all, &vec![Pat::Any; inputs.len()], &self.decls) {
            let mut call = vec!["_".to_string(); sig.len()];
            for (i, p) in inputs.iter().zip(&w) {
                call[*i] = show(p);
            }
            if let Some(ty) = w.iter().find_map(later) {
                return Err(Diag::at(
                    set[0].pos,
                    format!(
                        "the clauses of `{head}` do not cover every value: `{ty}` is an open type, which may get more cases later, so a clause with a variable in its place must take what the others leave, as in `{head}({})` (docs/language/syntax.md, *Clause sets*)",
                        call.join(", ")
                    ),
                ));
            }
            let note = if covers.iter().all(|c| *c) {
                String::new()
            } else {
                "; a clause with a guard, or with a variable twice in its head, covers nothing here"
                    .to_string()
            };
            return Err(Diag::at(
                set[0].pos,
                format!(
                    "the clauses of `{head}` do not cover every value: no clause applies to `{head}({})`{note}; add a clause for it (docs/language/syntax.md, *Clause sets*)",
                    call.join(", ")
                ),
            ));
        }
        Ok(())
    }

    /// In the formal syntax, a variable of the clause that takes the values of a later one,
    /// at a position where the later one has a constant or constructor: perhaps a misspelt
    /// constant.
    fn variable_hint(&self, i: usize, taker: &Clause, later: &Clause, inputs: &[usize]) -> Option<String> {
        if self.kl1 {
            return None;
        }
        let n = i + 1;
        inputs.iter().find_map(|i| match (&taker.params[*i], &later.params[*i]) {
            (STerm::Ident(v, _), other)
                if self.is_var(v)
                    && !crate::anon::is_anonymous(v)
                    && !matches!(other, STerm::Ident(w, _) if self.is_var(w)) =>
            {
                Some(format!(
                    "; `{v}` in clause {n} is a variable, since no constant of that spelling is declared"
                ))
            }
            _ => None,
        })
    }
}

/// The binders of the head variables a clause has at its parameter positions, at the
/// declared types: they are bound by the head as written.
fn plain_binders(args: &[Arg], sig: &[SParam], params: &[STerm]) -> Vec<(String, STy, Pos)> {
    args.iter()
        .zip(sig)
        .zip(params)
        .filter_map(|((a, p), t)| match a {
            Arg::Var(v) => Some((v.clone(), Slot::ty(p).clone(), t.pos())),
            Arg::Pattern(_) => None,
        })
        .collect()
}
