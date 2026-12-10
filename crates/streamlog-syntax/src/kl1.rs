//! The KL1-flavoured front-end (docs/syntax.md, "KL1-flavoured syntax").
//!
//! It is sugar and nothing else: a program is parsed into the same surface tree as the
//! formal syntax and lowered by the same code, so every diagnostic and every rule of the
//! language applies to it unchanged. What the flavour adds is the look of the Fifth
//! Generation languages: variables are capitalised, goals are separated by commas, clauses
//! end with a full stop, and a variable that no binder introduces is bound by `∃` at the
//! front of its clause, with its type inferred from the declarations.

use crate::ast::*;
use crate::lexer::{Diag, Pos, Tok, capacity, lex};
use crate::parser::{MAX_NESTING, Parser};
use std::collections::BTreeMap;
use streamlog_core::{Slot as BSlot, builtin};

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
fn new_binder(p: &mut Parser, pos: Pos) -> PResult<(String, STy, Option<u32>)> {
    let (name, _) = variable(p, "the name bound by `new`")?;
    p.expect(&Tok::Colon)?;
    let (kind, kpos) = p.ident()?;
    p.expect(&Tok::LParen)?;
    let ty = p.ty()?;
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
    Ok((name, ty, capacity))
}

fn action(p: &mut Parser) -> PResult<SAct> {
    let pos = p.pos();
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
    if p.is_kw("once") && matches!(p.peek_at(1), Tok::Ident(_)) {
        p.bump();
        return Ok(SAct::Once(p.query()?));
    }
    if let Tok::Ident(name) = p.peek().clone() {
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
            // `C ! t`
            (Tok::Bang, _) => {
                p.bump();
                p.bump();
                return Ok(SAct::Send(name, p.term()?, pos));
            }
            // `C ? X`
            (Tok::Question, _) => {
                p.bump();
                p.bump();
                let (x, _) = variable(p, "the variable bound by a receive")?;
                return Ok(SAct::Recv(name, x, pos));
            }
            // `q(e, …)`, unless it is the left side of an equation.
            (Tok::LParen, _) => {
                let save = p.save();
                p.bump();
                p.bump();
                if let Ok(es) = p.actuals() {
                    if p.eat(&Tok::RParen) && p.peek() != &Tok::Eq {
                        return Ok(SAct::App(name, es, pos));
                    }
                }
                p.restore(save);
            }
            _ => {}
        }
    }
    let lhs = p.term()?;
    p.expect(&Tok::Eq)?;
    if let Some((kind, template, query)) = p.all_form()? {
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
    if p.is_kw("if") && matches!(p.peek_at(1), Tok::Ident(_)) {
        p.bump();
        let q = p.query()?;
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
    if p.eat(&Tok::LParen) {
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
        let (name, ty, capacity) = new_binder(p, pos)?;
        let tail = Box::new(rest(p)?);
        return Ok(match capacity {
            Some(k) => SProc::NewChan(name, ty, k, tail, pos),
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
            let (name, _) = symbol(p, "the data type")?;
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
            Ok(vec![SItem::Data { name, alts, pos }])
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
            Ok(vec![SItem::Table { name, params, rows, pos }])
        }
        other => Err(Diag::at(
            kpos,
            format!("unknown declaration `:- {other}`; expected data, ext, pred, table or proc"),
        )),
    }
}

fn item(p: &mut Parser) -> PResult<Vec<SItem>> {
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
    p.expect(&Tok::LParen)?;
    let mut params = vec![variable(p, "the parameter")?];
    while p.eat(&Tok::Comma) {
        params.push(variable(p, "the parameter")?);
    }
    p.expect(&Tok::RParen)?;
    let clause_body = if p.eat(&Tok::ColonDash) { body(p)? } else { SProc::Nil };
    p.expect(&Tok::Dot)?;
    Ok(vec![SItem::Clause { head, params, body: clause_body, pos }])
}

// ---------------------------------------------------------------------------------------
// Implicit ∃: which variables, and at which types

struct Decls {
    /// Constructor ↦ its data type and argument types.
    ctors: BTreeMap<String, (String, Vec<STy>)>,
    /// Pure predicates and tables ↦ parameter types.
    preds: BTreeMap<String, Vec<STy>>,
    /// Procedures ↦ parameter types; a promise parameter `prom(τ)` is recorded as `fut(τ)`,
    /// which is all the inference needs: the payload type of a bind.
    procs: BTreeMap<String, Vec<STy>>,
    ext: BTreeMap<String, STy>,
}

fn param_ty(p: &SParam) -> STy {
    match p {
        SParam::Val(_, t) => t.clone(),
        SParam::Prom(t) => STy::Fut(Box::new(t.clone())),
    }
}

impl Decls {
    fn of(prog: &SProgram) -> Decls {
        let mut d = Decls {
            ctors: BTreeMap::new(),
            preds: BTreeMap::new(),
            procs: BTreeMap::new(),
            ext: BTreeMap::new(),
        };
        for item in &prog.items {
            match item {
                SItem::Data { name, alts, .. } => {
                    for (alt, tys) in alts {
                        d.ctors.insert(alt.clone(), (name.clone(), tys.clone()));
                    }
                }
                SItem::Ext { name, ty, .. } => {
                    d.ext.insert(name.clone(), ty.clone());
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
        d
    }
}

fn named(name: &str) -> STy {
    STy::Named(name.to_string(), Pos::default())
}

/// The implicit variables of one clause, in order of first occurrence, with the types
/// found for them so far.
struct Infer<'d> {
    decls: &'d Decls,
    implicit: Vec<(String, Option<STy>, Pos)>,
    changed: bool,
}

type Scope = Vec<(String, STy)>;

impl Infer<'_> {
    fn bound(scope: &Scope, name: &str) -> bool {
        scope.iter().any(|(n, _)| n == name)
    }

    /// Records an occurrence of an identifier; an unbound variable becomes implicit.
    fn occurs(&mut self, scope: &Scope, name: &str, pos: Pos) {
        if is_variable(name) && !Self::bound(scope, name) && !self.implicit.iter().any(|(n, _, _)| n == name)
        {
            self.implicit.push((name.to_string(), None, pos));
        }
    }

    fn lookup(&self, scope: &Scope, name: &str) -> Option<STy> {
        if let Some((_, ty)) = scope.iter().rev().find(|(n, _)| n == name) {
            return Some(ty.clone());
        }
        if let Some(ty) = self.decls.ext.get(name) {
            return Some(ty.clone());
        }
        self.implicit.iter().find(|(n, _, _)| n == name).and_then(|(_, ty, _)| ty.clone())
    }

    /// The term is used at type `ty`.
    fn expect(&mut self, scope: &Scope, t: &STerm, ty: &STy) {
        match t {
            STerm::Ident(name, pos) if is_variable(name) => {
                self.occurs(scope, name, *pos);
                if !Self::bound(scope, name) {
                    if let Some(entry) = self.implicit.iter_mut().find(|(n, _, _)| n == name) {
                        if entry.1.is_none() {
                            entry.1 = Some(ty.clone());
                            self.changed = true;
                        }
                    }
                }
            }
            _ => {
                self.synth(scope, t);
            }
        }
    }

    /// The type of the term, if the declarations determine it.
    fn synth(&mut self, scope: &Scope, t: &STerm) -> Option<STy> {
        match t {
            STerm::Int(..) => Some(named("int")),
            STerm::Str(..) => Some(named("string")),
            // A set written in the program: the type of its elements, if one of them has one.
            STerm::SetLit(elems, _) => {
                let mut elem = None;
                for e in elems {
                    elem = elem.or(self.synth(scope, e));
                }
                elem.map(|e| STy::Set(Box::new(e)))
            }
            STerm::Ident(name, pos) => {
                self.occurs(scope, name, *pos);
                if is_variable(name) {
                    return self.lookup(scope, name);
                }
                match self.decls.ctors.get(name) {
                    Some((data, _)) => Some(named(data)),
                    None => self.decls.ext.get(name).cloned(),
                }
            }
            STerm::App(c, args, _) => {
                let decls = self.decls;
                match decls.ctors.get(c) {
                    Some((data, tys)) => {
                        for (arg, ty) in args.iter().zip(tys) {
                            self.expect(scope, arg, ty);
                        }
                        Some(named(data))
                    }
                    None => {
                        for arg in args {
                            self.synth(scope, arg);
                        }
                        None
                    }
                }
            }
        }
    }

    fn unify(&mut self, scope: &Scope, a: &STerm, b: &STerm) {
        if let Some(ty) = self.synth(scope, a) {
            self.expect(scope, b, &ty);
        }
        if let Some(ty) = self.synth(scope, b) {
            self.expect(scope, a, &ty);
        }
    }

    fn query(&mut self, scope: &Scope, q: &SQuery) {
        // A built-in (§1.8): its fixed slots give their types; the slots of the type
        // variable take the type that one of them has, or the element type of a set.
        if let Some(b) = builtin(&q.pred).filter(|b| b.arity() == q.args.len()) {
            let mut alpha = None;
            for ((_, slot), arg) in b.params.iter().zip(&q.args) {
                match (slot, self.synth(scope, arg)) {
                    (BSlot::Alpha, Some(ty)) => alpha = alpha.or(Some(ty)),
                    (BSlot::SetOfAlpha, Some(STy::Set(elem))) => alpha = alpha.or(Some(*elem)),
                    _ => {}
                }
            }
            for ((_, slot), arg) in b.params.iter().zip(&q.args) {
                let ty = match slot {
                    BSlot::Int => Some(named("int")),
                    BSlot::Str => Some(named("string")),
                    BSlot::Alpha => alpha.clone(),
                    BSlot::SetOfAlpha => alpha.clone().map(|a| STy::Set(Box::new(a))),
                };
                if let Some(ty) = ty {
                    self.expect(scope, arg, &ty);
                }
            }
            return;
        }
        let decls = self.decls;
        match decls.preds.get(&q.pred) {
            Some(tys) => {
                for (arg, ty) in q.args.iter().zip(tys) {
                    self.expect(scope, arg, ty);
                }
                // Arguments beyond the signature are still scanned for variables.
                for arg in q.args.iter().skip(tys.len()) {
                    self.synth(scope, arg);
                }
            }
            None => {
                for arg in &q.args {
                    self.synth(scope, arg);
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
        let tys = decls.procs.get(f).or_else(|| decls.preds.get(f));
        for (i, e) in es.iter().enumerate() {
            match e {
                SActual::Term(t) => match tys.and_then(|tys| tys.get(i)) {
                    Some(ty) => self.expect(scope, t, ty),
                    None => {
                        self.synth(scope, t);
                    }
                },
                SActual::Bang(name, pos) => self.occurs(scope, name, *pos),
            }
        }
    }

    /// The payload type of a channel or future written as an identifier.
    fn payload(&mut self, scope: &Scope, name: &str, pos: Pos) -> Option<STy> {
        self.occurs(scope, name, pos);
        match self.lookup(scope, name) {
            Some(STy::Ch(t) | STy::Fut(t)) => Some(*t),
            _ => None,
        }
    }

    fn proc(&mut self, scope: &mut Scope, p: &SProc) {
        match p {
            SProc::Nil => {}
            SProc::Par(a, b) => {
                self.proc(scope, a);
                self.proc(scope, b);
            }
            SProc::If(q, a, b) => {
                self.query(scope, q);
                self.proc(scope, a);
                self.proc(scope, b);
            }
            SProc::NewChan(name, ty, _, rest, _) => {
                scope.push((name.clone(), STy::Ch(Box::new(ty.clone()))));
                self.proc(scope, rest);
                scope.pop();
            }
            SProc::NewFut(name, ty, rest, _) => {
                scope.push((name.clone(), STy::Fut(Box::new(ty.clone()))));
                self.proc(scope, rest);
                scope.pop();
            }
            SProc::Exists(name, ty, rest, _) => {
                scope.push((name.clone(), ty.clone()));
                self.proc(scope, rest);
                scope.pop();
            }
            SProc::Seq(act, rest) => {
                // A receive and a wait bind their variable in the rest of the sequence.
                let mut binds = None;
                match act {
                    SAct::Send(k, t, pos) => match self.payload(scope, k, *pos) {
                        Some(ty) => self.expect(scope, t, &ty),
                        None => {
                            self.synth(scope, t);
                        }
                    },
                    SAct::Recv(k, x, pos) | SAct::Wait(k, x, pos) => {
                        binds = Some((x.clone(), self.payload(scope, k, *pos)));
                    }
                    SAct::App(f, es, _) | SAct::Spawn(f, es, _) => self.call(scope, f, es),
                    SAct::Unify(a, b, _) => self.unify(scope, a, b),
                    SAct::Bind(w, _, t, pos) => match self.payload(scope, w, *pos) {
                        Some(ty) => self.expect(scope, t, &ty),
                        None => {
                            self.synth(scope, t);
                        }
                    },
                    SAct::Once(q) => self.query(scope, q),
                    SAct::All(_, d, t, q, _) => {
                        // Destination and template first, so that implicit variables are
                        // bound in the order in which they are written.
                        self.synth(scope, d);
                        self.synth(scope, t);
                        self.query(scope, q);
                        if let Some(STy::Set(elem)) = self.synth(scope, d) {
                            self.expect(scope, t, &elem);
                        }
                        if let Some(elem) = self.synth(scope, t) {
                            self.expect(scope, d, &STy::Set(Box::new(elem)));
                        }
                    }
                }
                match binds {
                    Some((x, ty)) => {
                        // An unknown payload type is reported by the lowering or the checker
                        // at the channel; any type will do for the scope entry here.
                        scope.push((x, ty.unwrap_or_else(|| named("int"))));
                        self.proc(scope, rest);
                        scope.pop();
                    }
                    None => self.proc(scope, rest),
                }
            }
        }
    }
}

/// Binds the implicit variables of a clause body by `∃` at its front.
fn close(decls: &Decls, scope: &mut Scope, body: SProc) -> PResult<SProc> {
    let mut infer = Infer { decls, implicit: Vec::new(), changed: true };
    while infer.changed {
        infer.changed = false;
        infer.proc(scope, &body);
    }
    // Each implicit variable adds a binder around the body: they count like nesting.
    if let Some((name, _, pos)) = infer.implicit.get(MAX_NESTING as usize) {
        return Err(Diag::at(
            *pos,
            format!(
                "the clause has more than {MAX_NESTING} implicit variables (`{name}` is one too many); split it"
            ),
        ));
    }
    let mut closed = body;
    for (name, ty, pos) in infer.implicit.into_iter().rev() {
        let Some(ty) = ty else {
            return Err(Diag::at(
                pos,
                format!(
                    "the type of `{name}` cannot be inferred from the declarations; bind it with `exists {name} : τ`"
                ),
            ));
        };
        closed = SProc::Exists(name, ty, Box::new(closed), pos);
    }
    Ok(closed)
}

/// Parses a program in the KL1-flavoured syntax into a surface tree of the formal syntax,
/// with every implicit variable bound.
pub fn parse_kl1(src: &str) -> Result<SProgram, Diag> {
    let mut p = Parser::new(lex(src)?);
    let mut items = Vec::new();
    while p.peek() != &Tok::Eof {
        items.extend(item(&mut p)?);
    }
    let mut prog = SProgram { items };
    let decls = Decls::of(&prog);
    for item in &mut prog.items {
        match item {
            SItem::Clause { head, params, body, .. } => {
                let tys = decls.procs.get(head.as_str()).or_else(|| decls.preds.get(head.as_str()));
                let mut scope: Scope = params
                    .iter()
                    .enumerate()
                    .map(|(i, (name, _))| {
                        (name.clone(), tys.and_then(|t| t.get(i)).cloned().unwrap_or_else(|| named("int")))
                    })
                    .collect();
                *body = close(&decls, &mut scope, std::mem::replace(body, SProc::Nil))?;
            }
            SItem::Main { body, .. } => {
                *body = close(&decls, &mut Vec::new(), std::mem::replace(body, SProc::Nil))?;
            }
            _ => {}
        }
    }
    Ok(prog)
}
