//! The KL1-flavoured front-end (docs/language/syntax.md, "KL1-flavoured syntax").
//!
//! It is sugar and nothing else: a program is parsed into the same surface tree as the
//! formal syntax and lowered by the same code, so every diagnostic and every rule of the
//! language applies to it unchanged. What the flavour adds is the look of the Fifth
//! Generation languages: variables are capitalised, goals are separated by commas, clauses
//! end with a full stop, and a variable that no binder introduces is bound by `∃` at the
//! front of its clause, with its type inferred from the declarations.

use crate::anon::is_anonymous;
use crate::ast::*;
use crate::lexer::{Diag, Pos, Tok, capacity, lex_file};
use crate::parser::{MAX_NESTING, Parser, data_name, finish, no_includes, starts_operand};
use std::collections::{BTreeMap, BTreeSet};
use streamlog_core::{DataDecl, Infer, Pole, Symbol, Ty, builtin, prelude};

type PResult<T> = Result<T, Diag>;

/// A variable of the KL1-flavoured syntax: it starts with an upper-case letter or `_`.
pub fn is_variable(name: &str) -> bool {
    name.chars().next().is_some_and(|c| c.is_uppercase() || c == '_')
}

fn variable(p: &mut Parser, what: &str) -> PResult<(String, Pos)> {
    let (name, pos) = p.ident()?;
    if is_variable(&name) {
        Ok((name, pos))
    } else {
        Err(Diag::at(
            pos,
            format!("{what} `{name}` must be a variable: it starts with an upper-case letter or `_`"),
        ))
    }
}

fn symbol(p: &mut Parser, what: &str) -> PResult<(String, Pos)> {
    let (name, pos) = p.ident()?;
    if is_variable(&name) {
        Err(Diag::at(
            pos,
            format!(
                "{what} `{name}` must not start with an upper-case letter or `_`: that spelling is for variables"
            ),
        ))
    } else {
        Ok((name, pos))
    }
}

// ---------------------------------------------------------------------------------------
// Parsing

fn params(p: &mut Parser) -> PResult<Vec<SParam>> {
    p.expect(&Tok::LParen)?;
    let mut ps = vec![p.param()?];
    while p.eat(&Tok::Comma) {
        ps.push(p.param()?);
    }
    p.expect(&Tok::RParen)?;
    Ok(ps)
}

/// `new X : ch(τ, κ)` or `new X : fut(τ)`, after the keyword.
fn new_binder(p: &mut Parser, pos: Pos) -> PResult<(String, STy, Vec<STy>, Option<u32>)> {
    let (name, _) = variable(p, "the name bound by `new`")?;
    p.expect(&Tok::Colon)?;
    let (kind, kpos) = p.ident()?;
    p.expect(&Tok::LParen)?;
    let ty = p.ty()?;
    let caps = if kind == "ch" { p.msg_caps()? } else { Vec::new() };
    let capacity = match kind.as_str() {
        "ch" => {
            p.expect(&Tok::Comma)?;
            match p.bump() {
                Tok::Int(n) if capacity(&n).is_some() => capacity(&n),
                Tok::Int(_) => return Err(Diag::at(pos, "a mailbox capacity κ must be at least 1 (§1.1)")),
                other => return Err(Diag::at(pos, format!("expected a capacity, found {other}"))),
            }
        }
        "fut" => None,
        _ => return Err(Diag::at(kpos, "expected `ch(τ, κ)` or `fut(τ)` after `new X :`")),
    };
    p.expect(&Tok::RParen)?;
    Ok((name, ty, caps, capacity))
}

/// The binders of a receive after `?`: `X`, or `(X ; Y₁, …, Yₙ)` for a message with
/// capabilities (v0.13).
fn recv_binders(p: &mut Parser) -> PResult<(String, Vec<String>)> {
    if p.eat(&Tok::LParen) {
        let (x, _) = variable(p, "the variable bound by a receive")?;
        p.expect(&Tok::Semi)?;
        let mut ys = Vec::new();
        loop {
            ys.push(variable(p, "a capability bound by a receive")?.0);
            if !p.eat(&Tok::Comma) {
                break;
            }
        }
        p.expect(&Tok::RParen)?;
        return Ok((x, ys));
    }
    let (x, _) = variable(p, "the variable bound by a receive")?;
    Ok((x, Vec::new()))
}

/// Whether a `;` stands inside the parentheses that open here, at their own depth: the
/// form `C ! (t ; W)` of a send with capabilities.
fn semi_inside(p: &Parser) -> bool {
    let mut depth = 0usize;
    let mut i = 0;
    loop {
        match p.peek_at(i) {
            Tok::LParen | Tok::LBracket | Tok::LBrace => depth += 1,
            Tok::RParen | Tok::RBracket | Tok::RBrace => {
                if depth <= 1 {
                    return false;
                }
                depth -= 1;
            }
            Tok::Semi if depth == 1 => return true,
            Tok::Eof => return false,
            _ => {}
        }
        i += 1;
    }
}

/// A send `C ! t` or `C ! (t ; W̄)`, or a receive `C ? X` or `C ? (X ; Ȳ)`, the channel
/// name and its end read already, at the `!` or `?`.
fn channel_goal(p: &mut Parser, name: String, end: Option<Pole>, pos: Pos) -> PResult<SAct> {
    if p.eat(&Tok::Bang) {
        if p.peek() == &Tok::LParen && semi_inside(p) {
            p.bump();
            let t = p.term()?;
            p.expect(&Tok::Semi)?;
            let ws = p.cap_list()?;
            p.expect(&Tok::RParen)?;
            return Ok(SAct::Send(name, end, t, ws, pos));
        }
        return Ok(SAct::Send(name, end, p.term()?, Vec::new(), pos));
    }
    p.expect(&Tok::Question)?;
    let (x, ys) = recv_binders(p)?;
    Ok(SAct::Recv(name, end, x, ys, pos))
}

fn action(p: &mut Parser) -> PResult<SAct> {
    let pos = p.pos();
    if let Some(act) = p.negation()? {
        return Ok(act);
    }
    if p.is_kw("wait") && p.peek_at(1) == &Tok::LParen {
        p.bump();
        p.bump();
        let (k, _) = p.ident()?;
        p.expect(&Tok::Comma)?;
        let (x, _) = variable(p, "the variable bound by `wait`")?;
        p.expect(&Tok::RParen)?;
        return Ok(SAct::Wait(k, x, pos));
    }
    if p.is_kw("spawn") && matches!(p.peek_at(1), Tok::Ident(_)) {
        p.bump();
        let (q, _) = p.ident()?;
        p.expect(&Tok::LParen)?;
        let es = p.actuals()?;
        p.expect(&Tok::RParen)?;
        return Ok(SAct::Spawn(q, es, pos));
    }
    // `group W q(…)` (v0.13); `group(…)` is a call of a procedure of that name.
    if p.is_kw("group") && matches!(p.peek_at(1), Tok::Ident(_)) {
        p.bump();
        let (w, wpos) = p.ident()?;
        let cap =
            if p.eat(&Tok::Bang) { SActual::Bang(w, wpos) } else { SActual::Term(STerm::Ident(w, wpos)) };
        let (q, _) = p.ident()?;
        p.expect(&Tok::LParen)?;
        let es = p.actuals()?;
        p.expect(&Tok::RParen)?;
        return Ok(SAct::Group(cap, q, es, pos));
    }
    if p.is_kw("once") && starts_operand(p.peek_at(1)) {
        p.bump();
        return Ok(SAct::Once(p.once_query(&Tok::Comma)?));
    }
    if let Tok::Ident(name) = p.peek().clone() {
        // `C⁺ ! t`, `C⁻ ? X`: an end of a channel (v0.13).
        if let (Tok::Up(pole), Tok::Bang | Tok::Question) = (p.peek_at(1).clone(), p.peek_at(2).clone()) {
            p.bump();
            p.bump();
            return channel_goal(p, name, Some(pole), pos);
        }
        match (p.peek_at(1).clone(), p.peek_at(2).clone()) {
            // `F! := t` and `U := t`
            (Tok::Bang, Tok::ColonEq) => {
                p.bump();
                p.bump();
                p.bump();
                return Ok(SAct::Bind(name, true, p.term()?, pos));
            }
            (Tok::ColonEq, _) => {
                p.bump();
                p.bump();
                return Ok(SAct::Bind(name, false, p.term()?, pos));
            }
            // `C ! t`, `C ? X`
            (Tok::Bang | Tok::Question, _) => {
                p.bump();
                return channel_goal(p, name, None, pos);
            }
            // `q(e, …)`, unless it is the left side of an equation.
            (Tok::LParen, _) => {
                let save = p.save();
                p.bump();
                p.bump();
                if let Ok(es) = p.actuals() {
                    if p.eat(&Tok::RParen) {
                        let operator = p.peek() == &Tok::Eq
                            || p.cmp_op().is_some()
                            || matches!(p.peek(), Tok::Plus | Tok::Minus | Tok::Times | Tok::Slash);
                        if !operator {
                            return Ok(SAct::App(name, es, pos, false));
                        }
                    }
                }
                p.restore(save);
            }
            _ => {}
        }
    }
    let lhs = p.term()?;
    // A comparison: an atom of a pure goal (in a process the lowering explains where it
    // belongs). Sends are written `C ! t`, so `<` is never anything else here.
    if let Some(op) = p.cmp_op() {
        p.bump();
        let rhs = p.cmp_rhs(",")?;
        return Ok(SAct::Cmp(op, lhs, rhs, pos));
    }
    p.expect(&Tok::Eq)?;
    if let Some(agg) = p.aggregate(&lhs, pos, false)? {
        return Ok(agg);
    }
    if let Some((kind, template, query)) = p.all_form(&Tok::Comma)? {
        return Ok(SAct::All(kind, lhs, template, query, pos));
    }
    Ok(SAct::Unify(lhs, p.term()?, pos))
}

/// The rest of a sequence after a goal: `, goals` or nothing.
fn rest(p: &mut Parser) -> PResult<SProc> {
    if p.eat(&Tok::Comma) { seq(p) } else { Ok(SProc::Nil) }
}

/// A sequence of goals. `if`, a parenthesized body and `true` end the sequence they are in.
fn seq(p: &mut Parser) -> PResult<SProc> {
    p.nested(seq_here)
}

fn seq_here(p: &mut Parser) -> PResult<SProc> {
    let pos = p.pos();
    if p.is_kw("true") && p.peek_at(1) != &Tok::Eq {
        p.bump();
        return Ok(SProc::Nil);
    }
    // `on C ? X then S₁ else S₂` (v0.13); `on(…)` is a call of that name.
    if p.is_kw("on") && matches!(p.peek_at(1), Tok::Ident(_)) {
        p.bump();
        let (k, _) = p.ident()?;
        let end = p.end_mark();
        p.expect(&Tok::Question)?;
        let (x, ys) = recv_binders(p)?;
        if !p.eat_kw("then") {
            return Err(p.error("expected `then` after the receive of `on`"));
        }
        let p1 = seq(p)?;
        if !p.eat_kw("else") {
            return Err(p.error("expected `else`"));
        }
        let p2 = seq(p)?;
        return Ok(SProc::On(k, end, x, ys, Box::new(p1), Box::new(p2), pos));
    }
    if p.is_kw("if") && starts_operand(p.peek_at(1)) {
        p.bump();
        let q = p.cond(&Tok::Comma)?;
        if !p.eat_kw("then") {
            return Err(p.error("expected `then`"));
        }
        let p1 = seq(p)?;
        if !p.eat_kw("else") {
            return Err(p.error("expected `else`"));
        }
        let p2 = seq(p)?;
        return Ok(SProc::If(q, Box::new(p1), Box::new(p2)));
    }
    if p.peek() == &Tok::LParen {
        // An equation whose left side is an ascription, `(X : rat) = Y`, or a parenthesized
        // body.
        let save = p.save();
        if let Ok(act @ (SAct::Unify(..) | SAct::All(..) | SAct::Cmp(..) | SAct::Agg(..))) = action(p) {
            return Ok(SProc::Seq(act, Box::new(rest(p)?)));
        }
        p.restore(save);
        p.bump();
        let inner = body(p)?;
        p.expect(&Tok::RParen)?;
        if p.peek() == &Tok::Comma {
            return Err(p.error(
                "nothing can follow a parenthesized body: `|` and `if` end the sequence they are in",
            ));
        }
        return Ok(inner);
    }
    if p.eat(&Tok::New) {
        let (name, ty, caps, capacity) = new_binder(p, pos)?;
        let tail = Box::new(rest(p)?);
        return Ok(match capacity {
            Some(k) => SProc::NewChan(name, ty, caps, k, tail, pos),
            None => SProc::NewFut(name, ty, tail, pos),
        });
    }
    if p.eat(&Tok::Exists) {
        let (name, _) = variable(p, "the variable bound by `exists`")?;
        p.expect(&Tok::Colon)?;
        let ty = p.ty()?;
        let tail = Box::new(rest(p)?);
        return Ok(SProc::Exists(name, ty, tail, pos));
    }
    let act = action(p)?;
    Ok(SProc::Seq(act, Box::new(rest(p)?)))
}

fn body(p: &mut Parser) -> PResult<SProc> {
    p.nested(body_here)
}

fn body_here(p: &mut Parser) -> PResult<SProc> {
    let first = seq(p)?;
    if p.eat(&Tok::Bar) {
        return Ok(SProc::Par(Box::new(first), Box::new(body(p)?)));
    }
    Ok(first)
}

fn declaration(p: &mut Parser, pos: Pos) -> PResult<Vec<SItem>> {
    let (kw, kpos) = p.ident()?;
    match kw.as_str() {
        "data" => {
            let (name, npos) = symbol(p, "the data type")?;
            data_name(&name, npos)?;
            let params = p.data_params()?;
            p.expect(&Tok::Eq)?;
            let mut alts = Vec::new();
            loop {
                let (alt, _) = symbol(p, "the constructor")?;
                let mut tys = Vec::new();
                if p.eat(&Tok::LParen) {
                    loop {
                        tys.push(p.ty()?);
                        if !p.eat(&Tok::Comma) {
                            break;
                        }
                    }
                    p.expect(&Tok::RParen)?;
                }
                alts.push((alt, tys));
                if !p.eat(&Tok::Bar) {
                    break;
                }
            }
            Ok(vec![SItem::Data { name, params, alts, pos }])
        }
        "ext" => {
            let mut items = Vec::new();
            loop {
                let (name, npos) = symbol(p, "the environment channel")?;
                p.expect(&Tok::Colon)?;
                let ty = p.ty()?;
                items.push(SItem::Ext { name, ty, pos: npos });
                if !p.eat(&Tok::Comma) {
                    break;
                }
            }
            Ok(items)
        }
        "pred" => {
            let (name, _) = symbol(p, "the predicate")?;
            Ok(vec![SItem::Pred { name, params: params(p)?, pos }])
        }
        "proc" => {
            let (name, _) = symbol(p, "the procedure")?;
            Ok(vec![SItem::Proc { name, params: params(p)?, pos }])
        }
        "table" => {
            let (name, _) = symbol(p, "the table")?;
            let params = params(p)?;
            let mut rows = Vec::new();
            if p.eat(&Tok::Eq) {
                p.expect(&Tok::LBrace)?;
                if !p.eat(&Tok::RBrace) {
                    loop {
                        p.expect(&Tok::LParen)?;
                        rows.push(p.term_list()?);
                        p.expect(&Tok::RParen)?;
                        if !p.eat(&Tok::Comma) {
                            break;
                        }
                    }
                    p.expect(&Tok::RBrace)?;
                }
            }
            let source = p.table_source()?;
            Ok(vec![SItem::Table { name, params, rows, source, file_rows: Default::default(), pos }])
        }
        other => Err(Diag::at(
            kpos,
            format!("unknown declaration `:- {other}`; expected data, ext, pred, table or proc"),
        )),
    }
}

pub(crate) fn item(p: &mut Parser) -> PResult<Vec<SItem>> {
    let pos = p.pos();
    if p.eat(&Tok::ColonDash) {
        let items = declaration(p, pos)?;
        p.expect(&Tok::Dot)?;
        return Ok(items);
    }
    let (head, _) = symbol(p, "the head of a clause")?;
    if head == "main" && p.peek() != &Tok::LParen {
        p.expect(&Tok::ColonDash)?;
        let main = body(p)?;
        p.expect(&Tok::Dot)?;
        return Ok(vec![SItem::Main { body: main, pos }]);
    }
    let params = p.head_patterns()?;
    let (guard, clause_body) =
        if p.eat(&Tok::ColonDash) { p.guard_and_body(true, &Tok::Comma, body)? } else { (None, SProc::Nil) };
    p.expect(&Tok::Dot)?;
    Ok(vec![SItem::Clause { head, params, guard, body: clause_body, pos }])
}

// ---------------------------------------------------------------------------------------
// Implicit ∃: which variables, and at which types

/// The declarations, in the types of the core language, for the inference of implicit
/// variables. The inference only proposes binder types; the lowering and the checker judge
/// the program that results, so a declaration with an error does no harm here.
pub(crate) struct Decls {
    pub(crate) datas: Vec<DataDecl>,
    /// Constructor ↦ its declaration (an index into `datas`) and argument types.
    pub(crate) ctors: BTreeMap<String, (usize, Vec<Ty>)>,
    /// Pure predicates and tables ↦ parameter types.
    pub(crate) preds: BTreeMap<String, Vec<Ty>>,
    /// Procedures ↦ parameter types; a promise parameter `prom(τ)` is recorded as `fut(τ)`,
    /// which is all the inference needs: the payload type of a bind.
    pub(crate) procs: BTreeMap<String, Vec<Ty>>,
    pub(crate) ext: BTreeMap<String, Ty>,
    /// The data types that may get more cases later (`SProgram::open`).
    pub(crate) open: BTreeSet<String>,
}

/// A surface type as a core type, without resolving names: a name that is not a base type
/// is taken for a data type.
pub(crate) fn core_ty(t: &STy) -> Ty {
    match t {
        STy::Named(n, args, _) => match (n.as_str(), args.is_empty()) {
            ("int", true) => Ty::Int,
            ("rat", true) => Ty::Rat,
            ("string", true) => Ty::Str,
            _ => Ty::Data(Symbol::new(n), args.iter().map(core_ty).collect()),
        },
        STy::Param(a, nf, _) => Ty::Param(Symbol::new(a), *nf),
        STy::Ch(e, t, caps) => {
            let mut msg = vec![core_ty(t)];
            msg.extend(caps.iter().map(core_ty));
            Ty::Ch(*e, msg)
        }
        STy::Fut(t) => Ty::fut(core_ty(t)),
        STy::Set(t) => Ty::set(core_ty(t)),
    }
}

/// A core type without unknowns as a surface type.
fn surface_ty(t: &Ty, pos: Pos) -> STy {
    match t {
        Ty::Int => STy::Named("int".into(), Vec::new(), pos),
        Ty::Rat => STy::Named("rat".into(), Vec::new(), pos),
        Ty::Str => STy::Named("string".into(), Vec::new(), pos),
        Ty::Data(d, args) => {
            STy::Named(d.to_string(), args.iter().map(|a| surface_ty(a, pos)).collect(), pos)
        }
        Ty::Param(a, nf) => STy::Param(a.to_string(), *nf, pos),
        Ty::Ch(e, msg) => STy::Ch(
            *e,
            Box::new(surface_ty(&msg[0], pos)),
            msg[1..].iter().map(|t| surface_ty(t, pos)).collect(),
        ),
        Ty::Fut(t) => STy::Fut(Box::new(surface_ty(t, pos))),
        Ty::Set(t) => STy::Set(Box::new(surface_ty(t, pos))),
        Ty::Meta(_) => unreachable!("an open type is reported before it is written"),
    }
}

fn param_ty(p: &SParam) -> Ty {
    match p {
        SParam::Val(_, t) => core_ty(t),
        SParam::Prom(t) => Ty::fut(core_ty(t)),
    }
}

/// The type parameters of a signature: those that occur in it (§1.9).
fn params_of(tys: &[Ty]) -> Vec<(Symbol, bool)> {
    let mut out = Vec::new();
    tys.iter().for_each(|t| t.params_into(&mut out));
    out
}

impl Decls {
    pub(crate) fn of(prog: &SProgram) -> Decls {
        let mut d = Decls {
            datas: prelude(),
            ctors: BTreeMap::new(),
            preds: BTreeMap::new(),
            procs: BTreeMap::new(),
            ext: BTreeMap::new(),
            open: prog.open.clone(),
        };
        for item in &prog.items {
            match item {
                SItem::Data { name, params, alts, .. } => d.datas.push(DataDecl {
                    name: Symbol::new(name),
                    params: params.iter().map(|(a, nf, _)| (Symbol::new(a), *nf)).collect(),
                    alts: alts
                        .iter()
                        .map(|(c, tys)| (Symbol::new(c), tys.iter().map(core_ty).collect()))
                        .collect(),
                }),
                SItem::Ext { name, ty, .. } => {
                    d.ext.insert(name.clone(), core_ty(ty));
                }
                SItem::Pred { name, params, .. } | SItem::Table { name, params, .. } => {
                    d.preds.insert(name.clone(), params.iter().map(param_ty).collect());
                }
                SItem::Proc { name, params, .. } => {
                    d.procs.insert(name.clone(), params.iter().map(param_ty).collect());
                }
                SItem::Clause { .. } | SItem::Main { .. } => {}
            }
        }
        for (i, decl) in d.datas.iter().enumerate() {
            for (c, tys) in &decl.alts {
                d.ctors.insert(c.to_string(), (i, tys.clone()));
            }
        }
        d
    }
}

/// The implicit variables of one clause, in order of first occurrence, and the unknowns of
/// their types. Every rule of §2.2 to §2.5 relates types by equations, so unification finds
/// the most general types; integer literals are then read at `int` where they can be (§2.7).
struct Inference<'d> {
    decls: &'d Decls,
    inf: Infer<'d>,
    implicit: Vec<(String, Ty, Pos)>,
    /// The formal syntax, where only the anonymous variable `_` and the names in `extra`
    /// are implicit, and an identifier denotes its innermost binder before a constant of
    /// the same spelling.
    formal: bool,
    /// Names that are implicit in the formal syntax: the variables of the patterns of a
    /// clause head (`crate::clauses`).
    extra: &'d [String],
    /// The tuple variables of the aggregates, by position, with the unknowns of their types:
    /// binders of their atom, not implicit variables of the clause (§1.4).
    tuples: Vec<(Pos, Ty)>,
}

pub(crate) type Scope = Vec<(String, Ty)>;

impl Inference<'_> {
    /// Relates two types. A clash is left to the checker, which reports it at the term that
    /// has it; the inference keeps what it found before.
    fn unify(&mut self, a: &Ty, b: &Ty) {
        let _ = self.inf.unify(a, b);
    }

    /// The type of a variable, a bound name or an environment channel. A variable that no
    /// binder introduces becomes implicit.
    fn ident_ty(&mut self, scope: &Scope, name: &str, pos: Pos) -> Ty {
        if let Some((_, ty)) = scope.iter().rev().find(|(n, _)| n == name) {
            return ty.clone();
        }
        if let Some(ty) = self.decls.ext.get(name) {
            return ty.clone();
        }
        if let Some((_, ty, _)) = self.implicit.iter().find(|(n, _, _)| n == name) {
            return ty.clone();
        }
        let ty = self.inf.fresh(false, false);
        if is_anonymous(name) || (!self.formal && is_variable(name)) || self.extra.iter().any(|n| n == name) {
            self.implicit.push((name.to_string(), ty.clone(), pos));
        }
        ty
    }

    /// A fresh instance of a constructor's declaration (§2.2, (const) and (con)).
    fn ctor(&mut self, c: &str) -> Option<(Ty, Vec<Ty>)> {
        let decls = self.decls;
        let (i, tys) = decls.ctors.get(c)?;
        let decl = &decls.datas[*i];
        let sigma = self.inf.fresh_instance(&decl.params);
        let own = Ty::Data(decl.name.clone(), sigma.iter().map(|(_, t)| t.clone()).collect());
        Some((own, tys.iter().map(|t| t.instantiate(&sigma)).collect()))
    }

    fn term(&mut self, scope: &Scope, t: &STerm) -> Ty {
        match t {
            // An end `C⁺` or `C⁻` (v0.13): the end type of its channel's message type.
            STerm::End(name, pole, pos) => {
                let k = self.ident_ty(scope, name, *pos);
                match self.inf.resolve(&k) {
                    Ty::Ch(_, msg) => Ty::Ch(pole.ends(), msg),
                    _ => self.inf.fresh(false, false),
                }
            }
            STerm::Int(..) => self.inf.fresh(false, true),
            STerm::Rat(..) => Ty::Rat,
            STerm::Str(..) => Ty::Str,
            STerm::SetLit(elems, _) => {
                let elem = self.inf.fresh(true, false);
                for e in elems {
                    let ty = self.term(scope, e);
                    self.unify(&elem, &ty);
                }
                Ty::set(elem)
            }
            STerm::Asc(t, ty, _) => {
                let inner = self.term(scope, t);
                let ty = core_ty(ty);
                self.unify(&inner, &ty);
                ty
            }
            // `+`, `-`, `*` and negation at `int` or `rat`; `/` at `rat`; `div` and `mod`
            // at `int`.
            STerm::Arith(op, a, b, _) => {
                let ty = match op {
                    ArithOp::Div => Ty::Rat,
                    ArithOp::IntDiv | ArithOp::Mod => Ty::Int,
                    _ => self.inf.fresh(false, true),
                };
                for operand in [a, b] {
                    let t = self.term(scope, operand);
                    self.unify(&t, &ty);
                }
                ty
            }
            STerm::Neg(a, _) => {
                let ty = self.inf.fresh(false, true);
                let t = self.term(scope, a);
                self.unify(&t, &ty);
                ty
            }
            STerm::List(elems, tail, _) => {
                let elem = self.inf.fresh(false, false);
                let ty = Ty::Data(Symbol::new("list"), vec![elem.clone()]);
                for e in elems {
                    let t = self.term(scope, e);
                    self.unify(&t, &elem);
                }
                if let Some(tail) = tail {
                    let t = self.term(scope, tail);
                    self.unify(&t, &ty);
                }
                ty
            }
            STerm::Ident(name, pos) => {
                let bound = self.formal && scope.iter().any(|(n, _)| n == name);
                if !is_variable(name) && !bound {
                    if let Some((own, tys)) = self.ctor(name) {
                        if tys.is_empty() {
                            return own;
                        }
                    }
                }
                self.ident_ty(scope, name, *pos)
            }
            STerm::App(c, args, _) => match self.ctor(c) {
                Some((own, tys)) if tys.len() == args.len() => {
                    for (arg, ty) in args.iter().zip(&tys) {
                        let a = self.term(scope, arg);
                        self.unify(&a, ty);
                    }
                    own
                }
                _ => {
                    for arg in args {
                        self.term(scope, arg);
                    }
                    self.inf.fresh(false, false)
                }
            },
        }
    }

    /// The arguments of a call meet the parameter types of a fresh instance of the callee.
    fn args(&mut self, scope: &Scope, tys: &[Ty], args: &[&STerm]) {
        let sigma = self.inf.fresh_instance(&params_of(tys));
        for (i, arg) in args.iter().enumerate() {
            let a = self.term(scope, arg);
            if let Some(ty) = tys.get(i) {
                self.unify(&a, &ty.instantiate(&sigma));
            }
        }
    }

    fn query(&mut self, scope: &Scope, q: &SQuery) {
        let args: Vec<&STerm> = q.args.iter().collect();
        // A built-in (§1.8) at a fresh instance of its name-free parameter.
        if let Some(b) = builtin(&q.pred).filter(|b| b.arity() == q.args.len()) {
            let alpha = self.inf.fresh(true, false);
            let tys: Vec<Ty> = b.instance(&alpha).into_iter().map(|(_, t)| t).collect();
            for (arg, ty) in args.iter().zip(&tys) {
                let a = self.term(scope, arg);
                self.unify(&a, ty);
            }
            return;
        }
        let decls = self.decls;
        match decls.preds.get(&q.pred) {
            Some(tys) => self.args(scope, tys, &args),
            None => {
                for arg in args {
                    self.term(scope, arg);
                }
            }
        }
    }

    /// The atoms of a condition: calls, comparisons (both sides of one type) and equations.
    fn cond(&mut self, scope: &Scope, c: &SCond) {
        for atom in &c.atoms {
            match atom {
                SAtom::Call(q) => self.query(scope, q),
                SAtom::Cmp(_, a, b, _) | SAtom::Eq(a, b, _) => {
                    let (a, b) = (self.term(scope, a), self.term(scope, b));
                    self.unify(&a, &b);
                }
            }
        }
    }

    fn call(&mut self, scope: &Scope, f: &str, es: &[SActual]) {
        // A built-in in a clause body is a pure call like a query.
        if builtin(f).is_some() {
            if let Some(args) = es
                .iter()
                .map(|e| match e {
                    SActual::Term(t) => Some(t.clone()),
                    SActual::Bang(..) => None,
                })
                .collect::<Option<Vec<STerm>>>()
            {
                if let Some(pos) = args.first().map(STerm::pos) {
                    self.query(scope, &SQuery { pred: f.to_string(), args, pos });
                    return;
                }
            }
        }
        let decls = self.decls;
        let tys = decls.procs.get(f).or_else(|| decls.preds.get(f)).map(Vec::as_slice).unwrap_or(&[]);
        let sigma = self.inf.fresh_instance(&params_of(tys));
        for (i, e) in es.iter().enumerate() {
            match e {
                SActual::Term(t) => {
                    let a = self.term(scope, t);
                    if let Some(ty) = tys.get(i) {
                        self.unify(&a, &ty.instantiate(&sigma));
                    }
                }
                SActual::Bang(name, pos) => {
                    self.ident_ty(scope, name, *pos);
                }
            }
        }
    }

    /// Whether `f` names a channel: a bound name or an environment channel.
    fn is_channel(&self, scope: &Scope, f: &str) -> bool {
        scope.iter().any(|(n, _)| n == f) || self.decls.ext.contains_key(f)
    }

    /// The payload type of a channel (`ch`) or future (`fut`) written as an identifier.
    fn payload(&mut self, scope: &Scope, name: &str, pos: Pos, channel: bool) -> Ty {
        let k = self.ident_ty(scope, name, pos);
        let payload = self.inf.fresh(false, false);
        let wrapped = if channel { Ty::ch(payload.clone()) } else { Ty::fut(payload.clone()) };
        self.unify(&k, &wrapped);
        payload
    }

    /// The message type of a channel position, a name or one of its ends, as the value type
    /// and the capability types (v0.13). A position of unknown type is taken for a channel
    /// `ch(τ)` with value messages; that the ends fit the action is the checker's to say.
    fn message(&mut self, scope: &Scope, name: &str, pos: Pos) -> (Ty, Vec<Ty>) {
        let k = self.ident_ty(scope, name, pos);
        match self.inf.resolve(&k) {
            Ty::Ch(_, msg) if !msg.is_empty() => (msg[0].clone(), msg[1..].to_vec()),
            _ => (self.payload(scope, name, pos, true), Vec::new()),
        }
    }

    fn proc(&mut self, scope: &mut Scope, p: &SProc) {
        match p {
            SProc::Nil => {}
            SProc::On(k, _, x, ys, a, b, pos) => {
                let (payload, caps) = self.message(scope, k, *pos);
                scope.push((x.clone(), payload));
                for (i, y) in ys.iter().enumerate() {
                    let c = caps.get(i).cloned().unwrap_or_else(|| self.inf.fresh(false, false));
                    scope.push((y.clone(), Ty::fut(c)));
                }
                self.proc(scope, a);
                scope.truncate(scope.len() - 1 - ys.len());
                self.proc(scope, b);
            }
            SProc::Par(a, b) => {
                self.proc(scope, a);
                self.proc(scope, b);
            }
            SProc::If(q, a, b) => {
                self.cond(scope, q);
                self.proc(scope, a);
                self.proc(scope, b);
            }
            SProc::NewChan(name, ty, caps, _, rest, _) => {
                let mut msg = vec![core_ty(ty)];
                msg.extend(caps.iter().map(core_ty));
                scope.push((name.clone(), Ty::Ch(streamlog_core::Ends::Both, msg)));
                self.proc(scope, rest);
                scope.pop();
            }
            SProc::NewFut(name, ty, rest, _) => {
                scope.push((name.clone(), Ty::fut(core_ty(ty))));
                self.proc(scope, rest);
                scope.pop();
            }
            SProc::Exists(name, ty, rest, _) => {
                scope.push((name.clone(), core_ty(ty)));
                self.proc(scope, rest);
                scope.pop();
            }
            SProc::Seq(act, rest) => {
                // A receive and a wait bind their variable in the rest of the sequence.
                let mut binds = None;
                let mut caps_bound: Vec<(String, Ty)> = Vec::new();
                match act {
                    SAct::Send(k, _, t, _, pos) => {
                        let (payload, _) = self.message(scope, k, *pos);
                        let ty = self.term(scope, t);
                        self.unify(&ty, &payload);
                    }
                    SAct::Recv(k, _, x, ys, pos) => {
                        let (payload, caps) = self.message(scope, k, *pos);
                        binds = Some((x.clone(), payload));
                        // A received capability is recorded like a promise parameter, as
                        // `fut(σ)`, so that a bind through it gets its type.
                        for (i, y) in ys.iter().enumerate() {
                            let c = caps.get(i).cloned().unwrap_or_else(|| self.inf.fresh(false, false));
                            caps_bound.push((y.clone(), Ty::fut(c)));
                        }
                    }
                    SAct::Wait(k, x, pos) => binds = Some((x.clone(), self.payload(scope, k, *pos, false))),
                    SAct::Group(_, q, es, _) => self.call(scope, q, es),
                    // In the formal syntax `c(x)` is a receive when `c` is a channel.
                    SAct::App(f, es, pos, _) if self.formal && self.is_channel(scope, f) => {
                        match es.as_slice() {
                            [SActual::Term(STerm::Ident(x, _))] => {
                                binds = Some((x.clone(), self.payload(scope, f, *pos, true)));
                            }
                            _ => self.call(scope, f, es),
                        }
                    }
                    SAct::App(f, es, ..) | SAct::Spawn(f, es, _) => self.call(scope, f, es),
                    SAct::Unify(a, b, _) | SAct::Cmp(_, a, b, _) => {
                        let (a, b) = (self.term(scope, a), self.term(scope, b));
                        self.unify(&a, &b);
                    }
                    SAct::Bind(w, _, t, pos) => {
                        let payload = self.payload(scope, w, *pos, false);
                        let ty = self.term(scope, t);
                        self.unify(&ty, &payload);
                    }
                    SAct::Once(q) => self.cond(scope, q),
                    SAct::All(_, d, t, q, _) => {
                        // Destination and template first, so that implicit variables are
                        // bound in the order in which they are written.
                        let dest = self.term(scope, d);
                        let template = self.term(scope, t);
                        self.cond(scope, q);
                        let elem = self.inf.fresh(true, false);
                        self.unify(&elem, &template);
                        self.unify(&dest, &Ty::set(elem));
                    }
                    SAct::Not(q, _) => self.query(scope, q),
                    SAct::Agg(a) => {
                        // The destination first; the tuple binds its variables in the atom only.
                        let dest = self.term(scope, &a.dest);
                        let mut first = None;
                        for (z, ty, pos) in &a.tuple {
                            let t = match ty {
                                Some(st) => core_ty(st),
                                None => self.inf.fresh(false, false),
                            };
                            first.get_or_insert_with(|| t.clone());
                            self.tuples.push((*pos, t.clone()));
                            scope.push((z.clone(), t));
                        }
                        self.query(scope, &a.atom);
                        scope.truncate(scope.len() - a.tuple.len());
                        // `res(agg, τ̄)` (§2.4): `int` for `count`, the aggregated type otherwise.
                        let result = match (a.kind, first) {
                            (streamlog_core::AggKind::Count, _) => Some(Ty::Int),
                            (_, first) => first,
                        };
                        if let Some(result) = result {
                            self.unify(&dest, &result);
                        }
                    }
                }
                let n = usize::from(binds.is_some()) + caps_bound.len();
                if let Some((x, ty)) = binds {
                    scope.push((x, ty));
                }
                scope.extend(caps_bound);
                self.proc(scope, rest);
                scope.truncate(scope.len() - n);
            }
        }
    }
}

/// Binds the implicit variables of a clause body by `∃` at its front: in the KL1-flavoured
/// syntax every variable that no binder introduces, in the formal syntax (`formal`) the
/// anonymous variables `_` only.
fn close(decls: &Decls, scope: &mut Scope, body: SProc, formal: bool) -> PResult<SProc> {
    let (binders, tuples) = close_parts(decls, scope, &body, formal, &[])?;
    let mut closed = body;
    fill_tuples(&mut closed, &tuples);
    for (name, ty, pos) in binders.into_iter().rev() {
        closed = SProc::Exists(name, ty, Box::new(closed), pos);
    }
    Ok(closed)
}

/// The binders that [`close`] puts in front of a body, in order: the implicit variables,
/// with their types. In the formal syntax the names in `extra` are implicit as well.
pub(crate) fn close_binders(
    decls: &Decls,
    scope: &mut Scope,
    body: &SProc,
    formal: bool,
    extra: &[String],
) -> PResult<Vec<(String, STy, Pos)>> {
    Ok(close_parts(decls, scope, body, formal, extra)?.0)
}

/// Writes the inferred types of the tuple variables of aggregates, found by
/// [`close_parts`], into a body where they were left out.
pub(crate) fn fill_tuples(body: &mut SProc, tys: &[(Pos, STy)]) {
    if tys.is_empty() {
        return;
    }
    let mut stack: Vec<&mut SProc> = vec![body];
    while let Some(p) = stack.pop() {
        match p {
            SProc::Nil => {}
            SProc::Seq(act, rest) => {
                if let SAct::Agg(a) = act {
                    for (_, ty, pos) in &mut a.tuple {
                        if ty.is_none() {
                            *ty = tys.iter().find(|(p, _)| p == pos).map(|(_, t)| t.clone());
                        }
                    }
                }
                stack.push(&mut **rest);
            }
            SProc::If(_, a, b) | SProc::Par(a, b) | SProc::On(_, _, _, _, a, b, _) => {
                stack.push(&mut **a);
                stack.push(&mut **b);
            }
            SProc::NewChan(_, _, _, _, rest, _)
            | SProc::NewFut(_, _, rest, _)
            | SProc::Exists(_, _, rest, _) => {
                stack.push(&mut **rest);
            }
        }
    }
}

/// [`close_binders`], and the types of the tuple variables of the body's aggregates by
/// position.
#[allow(clippy::type_complexity)]
pub(crate) fn close_parts(
    decls: &Decls,
    scope: &mut Scope,
    body: &SProc,
    formal: bool,
    extra: &[String],
) -> PResult<(Vec<(String, STy, Pos)>, Vec<(Pos, STy)>)> {
    let mut infer = Inference {
        decls,
        inf: Infer::new(&decls.datas),
        implicit: Vec::new(),
        formal,
        extra,
        tuples: Vec::new(),
    };
    infer.proc(scope, body);
    infer.inf.read_literals();
    // Each implicit variable adds a binder around the body: they count like nesting.
    if let Some((name, _, pos)) = infer.implicit.get(MAX_NESTING as usize) {
        return Err(Diag::at(
            *pos,
            format!(
                "the clause has more than {MAX_NESTING} implicit variables (`{name}` is one too many); split it"
            ),
        ));
    }
    let mut binders = Vec::new();
    for (name, ty, pos) in &infer.implicit {
        let ty = infer.inf.resolve(ty);
        if infer.inf.is_open(&ty) && is_anonymous(name) {
            return Err(Diag::at(
                *pos,
                "the type of this `_` cannot be inferred from the declarations; write a variable in its place and bind it with its type",
            ));
        }
        if infer.inf.is_open(&ty) {
            return Err(Diag::at(
                *pos,
                format!(
                    "the type of `{name}` cannot be inferred from the declarations; bind it with `exists {name} : τ`"
                ),
            ));
        }
        binders.push((name.clone(), surface_ty(&ty, *pos), *pos));
    }
    let mut tuples = Vec::new();
    for (pos, ty) in &infer.tuples {
        let ty = infer.inf.resolve(ty);
        if infer.inf.is_open(&ty) {
            return Err(Diag::at(
                *pos,
                "the type of this tuple variable cannot be inferred from the atom of the aggregate; write it, `Z : τ`",
            ));
        }
        tuples.push((*pos, surface_ty(&ty, *pos)));
    }
    Ok((binders, tuples))
}

/// Parses a program in the KL1-flavoured syntax into a surface tree of the formal syntax,
/// with every implicit variable bound.
pub fn parse_kl1(src: &str) -> Result<SProgram, Diag> {
    let mut prog = read_kl1(src, 0)?;
    no_includes(&prog)?;
    finish(&mut prog, &[])?;
    Ok(prog)
}

/// Reads the text of one file of the KL1-flavoured syntax: its items and its include lines,
/// before anything is translated. `file` is its index in the program (see [`Pos::file`]).
pub(crate) fn read_kl1(src: &str, file: u32) -> Result<SProgram, Diag> {
    let mut p = Parser::new(lex_file(src, file)?);
    let mut items = Vec::new();
    let mut includes = Vec::new();
    let mut extents = Vec::new();
    while p.peek() != &Tok::Eof {
        if let Some(line) = include(&mut p)? {
            includes.push(line);
            continue;
        }
        let start = p.pos();
        let read = item(&mut p)?;
        let end = p.last_end();
        extents.extend(read.iter().map(|_| (start, end)));
        items.extend(read);
    }
    Ok(SProgram { items, includes, extents, kl1: true, ..SProgram::default() })
}

/// An include directive, if one begins here: `:- include("geo.kl1").` names a file,
/// `:- include(listkit).` a module of the library (docs/language/syntax.md, *Included files*).
pub(crate) fn include(p: &mut Parser) -> PResult<Option<(SInclude, Pos)>> {
    let directive = p.peek() == &Tok::ColonDash
        && matches!(p.peek_at(1), Tok::Ident(w) if w == "include")
        && p.peek_at(2) == &Tok::LParen;
    if !directive {
        return Ok(None);
    }
    let pos = p.pos();
    p.bump();
    p.bump();
    p.bump();
    let target = match p.bump() {
        Tok::Str(path) => SInclude::File(path),
        Tok::Ident(module) => SInclude::Module(module),
        other => {
            return Err(Diag::at(
                pos,
                format!(
                    "expected a file name in quotes or the name of a module after `include(`, found {other}"
                ),
            ));
        }
    };
    p.expect(&Tok::RParen)?;
    p.expect(&Tok::Dot)?;
    Ok(Some((target, pos)))
}

/// Binds the implicit variables of every clause and of the initial process (`close`). In
/// the formal syntax, `formal` says which items have an anonymous variable in their body
/// (`crate::anon::anonymize`); only those are looked at, for their anonymous variables.
pub(crate) fn close_all(prog: &mut SProgram, formal: Option<&[bool]>) -> PResult<()> {
    let decls = Decls::of(prog);
    for (i, item) in prog.items.iter_mut().enumerate() {
        if formal.is_some_and(|f| !f[i]) {
            continue;
        }
        let formal = formal.is_some();
        match item {
            SItem::Clause { head, params, body, .. } => {
                let tys = decls.procs.get(head.as_str()).or_else(|| decls.preds.get(head.as_str()));
                // After `crate::clauses` a head has variables only, but for a symbol that is
                // not declared, which the lowering reports.
                let mut scope: Scope = params
                    .iter()
                    .enumerate()
                    .filter_map(|(i, t)| match t {
                        STerm::Ident(name, _) => {
                            Some((name.clone(), tys.and_then(|t| t.get(i)).cloned().unwrap_or(Ty::Int)))
                        }
                        _ => None,
                    })
                    .collect();
                *body = close(&decls, &mut scope, std::mem::replace(body, SProc::Nil), formal)?;
            }
            SItem::Main { body, .. } => {
                *body = close(&decls, &mut Vec::new(), std::mem::replace(body, SProc::Nil), formal)?;
            }
            _ => {}
        }
    }
    Ok(())
}
