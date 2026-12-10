//! Parser for the formal syntax (docs/syntax.md, "Formal syntax"). It mirrors the abstract
//! syntax of specification §1 one to one, so the programs of the specification can be
//! pasted as they stand, in Unicode or with the ASCII spellings.

use crate::ast::*;
use crate::lexer::{Diag, Pos, Tok, Token, capacity, lex};
use streamlog_core::AllKind;

pub(crate) struct Parser {
    toks: Vec<Token>,
    i: usize,
    /// How many terms, types and processes are open around the current token.
    depth: u32,
}

/// How deeply a program may nest. Every argument of a term, every type inside a type, every
/// action of a sequence, every binder, branch and parallel component opens one level. A
/// deeper program is refused with a diagnostic. The bound keeps the passes over a program,
/// which recurse, within the stack of the thread that runs them (see `streamlog_core::deep`).
pub const MAX_NESTING: u32 = 10_000;

type PResult<T> = Result<T, Diag>;

/// Whether an identifier in a type is a type parameter: it starts with a lower-case Greek
/// letter, as in the specification (`α`, `β`, §1.9).
pub(crate) fn is_greek(name: &str) -> bool {
    name.chars().next().is_some_and(|c| ('α'..='ω').contains(&c))
}

impl Parser {
    pub(crate) fn new(toks: Vec<Token>) -> Parser {
        Parser { toks, i: 0, depth: 0 }
    }

    /// Parses one level deeper, or refuses if that would exceed [`MAX_NESTING`].
    pub(crate) fn nested<T>(&mut self, f: impl FnOnce(&mut Parser) -> PResult<T>) -> PResult<T> {
        if self.depth >= MAX_NESTING {
            return Err(self.error(format!(
                "the program nests more than {MAX_NESTING} levels deep here (terms in terms, or actions in one sequence); split it into smaller parts"
            )));
        }
        self.depth += 1;
        let result = f(self);
        self.depth -= 1;
        result
    }

    pub(crate) fn peek(&self) -> &Tok {
        &self.toks[self.i].tok
    }
    pub(crate) fn peek_at(&self, n: usize) -> &Tok {
        &self.toks[(self.i + n).min(self.toks.len() - 1)].tok
    }
    pub(crate) fn pos(&self) -> Pos {
        self.toks[self.i].pos
    }
    pub(crate) fn bump(&mut self) -> Tok {
        let t = self.toks[self.i].tok.clone();
        if self.i + 1 < self.toks.len() {
            self.i += 1;
        }
        t
    }
    pub(crate) fn eat(&mut self, t: &Tok) -> bool {
        if self.peek() == t {
            self.bump();
            true
        } else {
            false
        }
    }
    pub(crate) fn expect(&mut self, t: &Tok) -> PResult<()> {
        if self.eat(t) { Ok(()) } else { Err(self.error(format!("expected {t}, found {}", self.peek()))) }
    }
    pub(crate) fn error(&self, msg: impl Into<String>) -> Diag {
        Diag::at(self.pos(), msg)
    }
    pub(crate) fn is_kw(&self, kw: &str) -> bool {
        matches!(self.peek(), Tok::Ident(s) if s == kw)
    }
    pub(crate) fn eat_kw(&mut self, kw: &str) -> bool {
        if self.is_kw(kw) {
            self.bump();
            true
        } else {
            false
        }
    }
    pub(crate) fn ident(&mut self) -> PResult<(String, Pos)> {
        let pos = self.pos();
        match self.peek().clone() {
            Tok::Ident(s) => {
                self.bump();
                Ok((s, pos))
            }
            other => Err(self.error(format!("expected an identifier, found {other}"))),
        }
    }
    pub(crate) fn save(&self) -> usize {
        self.i
    }
    pub(crate) fn restore(&mut self, i: usize) {
        self.i = i;
    }

    // -- types and signatures ----------------------------------------------------------

    pub(crate) fn ty(&mut self) -> PResult<STy> {
        self.nested(Parser::ty_here)
    }

    fn ty_here(&mut self) -> PResult<STy> {
        let pos = self.pos();
        if let Tok::TyParam(a, nf) = self.peek().clone() {
            self.bump();
            return Ok(STy::Param(a, nf, pos));
        }
        let (name, pos) = self.ident()?;
        let wrap = |p: &mut Parser, f: fn(Box<STy>) -> STy| -> PResult<STy> {
            p.expect(&Tok::LParen)?;
            let inner = p.ty()?;
            p.expect(&Tok::RParen)?;
            Ok(f(Box::new(inner)))
        };
        match name.as_str() {
            "ch" => wrap(self, STy::Ch),
            "fut" => wrap(self, STy::Fut),
            "set" => wrap(self, STy::Set),
            _ if is_greek(&name) => Ok(STy::Param(name, false, pos)),
            _ => {
                let mut args = Vec::new();
                if self.eat(&Tok::LParen) {
                    loop {
                        args.push(self.ty()?);
                        if !self.eat(&Tok::Comma) {
                            break;
                        }
                    }
                    self.expect(&Tok::RParen)?;
                }
                Ok(STy::Named(name, args, pos))
            }
        }
    }

    /// The parameter list of a data declaration, `(π₁, …, πₙ)`, if one follows.
    pub(crate) fn data_params(&mut self) -> PResult<Vec<(String, bool, Pos)>> {
        let mut params = Vec::new();
        if self.eat(&Tok::LParen) {
            loop {
                let pos = self.pos();
                match self.bump() {
                    Tok::TyParam(a, nf) => params.push((a, nf, pos)),
                    Tok::Ident(a) if is_greek(&a) => params.push((a, false, pos)),
                    other => {
                        return Err(Diag::at(
                            pos,
                            format!(
                                "expected a type parameter (`'a`, `''a`, `α` or `⋄α`), found {other}: a data declaration lists its parameters (§1.9)"
                            ),
                        ));
                    }
                }
                if !self.eat(&Tok::Comma) {
                    break;
                }
            }
            self.expect(&Tok::RParen)?;
        }
        Ok(params)
    }

    pub(crate) fn param(&mut self) -> PResult<SParam> {
        if self.eat(&Tok::Plus) {
            return Ok(SParam::Val(SMode::In, self.ty()?));
        }
        if self.eat(&Tok::Minus) {
            return Ok(SParam::Val(SMode::Out, self.ty()?));
        }
        if self.is_kw("prom") && self.peek_at(1) == &Tok::LParen {
            self.bump();
            self.expect(&Tok::LParen)?;
            let t = self.ty()?;
            self.expect(&Tok::RParen)?;
            return Ok(SParam::Prom(t));
        }
        Err(self.error("expected a mode `+` or `-` (or `prom(τ)` for a procedure)"))
    }

    pub(crate) fn signature(&mut self) -> PResult<Vec<SParam>> {
        let mut params = vec![self.param()?];
        while self.eat(&Tok::Times) {
            params.push(self.param()?);
        }
        Ok(params)
    }

    // -- terms -------------------------------------------------------------------------

    pub(crate) fn term(&mut self) -> PResult<STerm> {
        self.nested(Parser::term_here)
    }

    fn term_here(&mut self) -> PResult<STerm> {
        let pos = self.pos();
        match self.peek().clone() {
            Tok::Int(n) => {
                self.bump();
                Ok(STerm::Int(n, pos))
            }
            Tok::Rat(n, d) => {
                self.bump();
                Ok(STerm::Rat(n, d, pos))
            }
            Tok::Minus => {
                self.bump();
                match self.bump() {
                    Tok::Int(n) => Ok(STerm::Int(n.neg(), pos)),
                    Tok::Rat(n, d) => Ok(STerm::Rat(n.neg(), d, pos)),
                    other => Err(Diag::at(pos, format!("expected a number after `-`, found {other}"))),
                }
            }
            // A type ascription `(t : τ)` (§1.3).
            Tok::LParen => {
                self.bump();
                let t = self.term()?;
                self.expect(&Tok::Colon)?;
                let ty = self.ty()?;
                self.expect(&Tok::RParen)?;
                Ok(STerm::Asc(Box::new(t), ty, pos))
            }
            Tok::Str(s) => {
                self.bump();
                Ok(STerm::Str(s, pos))
            }
            Tok::LBrace => {
                self.bump();
                let mut elems = Vec::new();
                if !self.eat(&Tok::RBrace) {
                    loop {
                        elems.push(self.term()?);
                        if !self.eat(&Tok::Comma) {
                            break;
                        }
                    }
                    self.expect(&Tok::RBrace)?;
                }
                Ok(STerm::SetLit(elems, pos))
            }
            Tok::Ident(name) => {
                self.bump();
                if self.eat(&Tok::LParen) {
                    let args = self.term_list()?;
                    self.expect(&Tok::RParen)?;
                    Ok(STerm::App(name, args, pos))
                } else {
                    Ok(STerm::Ident(name, pos))
                }
            }
            other => Err(self.error(format!("expected a term, found {other}"))),
        }
    }

    pub(crate) fn term_list(&mut self) -> PResult<Vec<STerm>> {
        let mut ts = vec![self.term()?];
        while self.eat(&Tok::Comma) {
            ts.push(self.term()?);
        }
        Ok(ts)
    }

    pub(crate) fn query(&mut self) -> PResult<SQuery> {
        let (pred, pos) = self.ident()?;
        self.expect(&Tok::LParen)?;
        let args = self.term_list()?;
        self.expect(&Tok::RParen)?;
        Ok(SQuery { pred, args, pos })
    }

    pub(crate) fn actuals(&mut self) -> PResult<Vec<SActual>> {
        let mut es = Vec::new();
        loop {
            if let (Tok::Ident(name), Tok::Bang) = (self.peek().clone(), self.peek_at(1).clone()) {
                let pos = self.pos();
                self.bump();
                self.bump();
                es.push(SActual::Bang(name, pos));
            } else {
                es.push(SActual::Term(self.term()?));
            }
            if !self.eat(&Tok::Comma) {
                break;
            }
        }
        Ok(es)
    }

    /// `all(t : p(ū))`, `tabled all(…)`, `@gpu all(…)` if one starts here.
    pub(crate) fn all_form(&mut self) -> PResult<Option<(AllKind, STerm, SQuery)>> {
        let kind = if self.eat(&Tok::AtGpu) {
            AllKind::Gpu
        } else if self.is_kw("tabled") {
            self.bump();
            AllKind::Tabled
        } else if self.is_kw("all") && self.peek_at(1) == &Tok::LParen {
            AllKind::Dfs
        } else {
            return Ok(None);
        };
        if !self.eat_kw("all") {
            return Err(self.error("expected `all`"));
        }
        self.expect(&Tok::LParen)?;
        let template = self.term()?;
        self.expect(&Tok::Colon)?;
        let query = self.query()?;
        self.expect(&Tok::RParen)?;
        Ok(Some((kind, template, query)))
    }

    // -- processes ---------------------------------------------------------------------

    /// `t₁ = t₂`, `d = all(…)` or `w := t`, without the surrounding parentheses.
    fn equation(&mut self) -> PResult<SAct> {
        let pos = self.pos();
        if let Tok::Ident(name) = self.peek().clone() {
            let banged = self.peek_at(1) == &Tok::Bang && self.peek_at(2) == &Tok::ColonEq;
            let plain = self.peek_at(1) == &Tok::ColonEq;
            if banged || plain {
                self.bump();
                if banged {
                    self.bump();
                }
                self.bump();
                let t = self.term()?;
                return Ok(SAct::Bind(name, banged, t, pos));
            }
        }
        let lhs = self.term()?;
        self.expect(&Tok::Eq)?;
        if let Some((kind, template, query)) = self.all_form()? {
            return Ok(SAct::All(kind, lhs, template, query, pos));
        }
        let rhs = self.term()?;
        Ok(SAct::Unify(lhs, rhs, pos))
    }

    fn action(&mut self) -> PResult<SAct> {
        let pos = self.pos();
        if self.peek() == &Tok::LParen {
            let save = self.save();
            self.bump();
            if let Ok(act) = self.equation() {
                if self.eat(&Tok::RParen) {
                    return Ok(act);
                }
            }
            self.restore(save);
            return Err(self.error("expected an action"));
        }
        if self.eat_kw("wait") {
            let (k, _) = self.ident()?;
            self.expect(&Tok::LParen)?;
            let (x, _) = self.ident()?;
            self.expect(&Tok::RParen)?;
            return Ok(SAct::Wait(k, x, pos));
        }
        if self.eat_kw("spawn") {
            let (q, _) = self.ident()?;
            self.expect(&Tok::LParen)?;
            let es = self.actuals()?;
            self.expect(&Tok::RParen)?;
            return Ok(SAct::Spawn(q, es, pos));
        }
        if self.eat_kw("once") {
            return Ok(SAct::Once(self.query()?));
        }
        // An unparenthesized equation or bind.
        let save = self.save();
        if let Ok(act) = self.equation() {
            return Ok(act);
        }
        self.restore(save);
        let (name, _) = self.ident()?;
        if self.eat(&Tok::LAngle) {
            let t = self.term()?;
            self.expect(&Tok::RAngle)?;
            return Ok(SAct::Send(name, t, pos));
        }
        if self.eat(&Tok::LParen) {
            let es = self.actuals()?;
            self.expect(&Tok::RParen)?;
            return Ok(SAct::App(name, es, pos));
        }
        Err(self.error(format!("expected an action, found `{name}` followed by {}", self.peek())))
    }

    fn seq(&mut self) -> PResult<SProc> {
        self.nested(Parser::seq_here)
    }

    fn seq_here(&mut self) -> PResult<SProc> {
        let pos = self.pos();
        if matches!(self.peek(), Tok::Int(n) if n.small() == Some(0)) && self.peek_at(1) != &Tok::Eq {
            self.bump();
            return Ok(SProc::Nil);
        }
        if self.eat_kw("if") {
            let q = self.query()?;
            if !self.eat_kw("then") {
                return Err(self.error("expected `then`"));
            }
            let p1 = self.seq()?;
            if !self.eat_kw("else") {
                return Err(self.error("expected `else`"));
            }
            let p2 = self.seq()?;
            return Ok(SProc::If(q, Box::new(p1), Box::new(p2)));
        }
        if self.peek() == &Tok::LParen {
            match self.peek_at(1) {
                Tok::New => {
                    self.bump();
                    self.bump();
                    let (name, _) = self.ident()?;
                    self.expect(&Tok::Colon)?;
                    let ty = self.ty()?;
                    let cap = if self.eat(&Tok::Comma) {
                        match self.bump() {
                            Tok::Int(n) if capacity(&n).is_some() => capacity(&n),
                            Tok::Int(_) => {
                                return Err(Diag::at(pos, "a mailbox capacity κ must be at least 1 (§1.1)"));
                            }
                            other => {
                                return Err(Diag::at(pos, format!("expected a capacity, found {other}")));
                            }
                        }
                    } else {
                        None
                    };
                    self.expect(&Tok::RParen)?;
                    let body = Box::new(self.seq()?);
                    return Ok(match cap {
                        Some(k) => SProc::NewChan(name, ty, k, body, pos),
                        None => SProc::NewFut(name, ty, body, pos),
                    });
                }
                Tok::Exists => {
                    self.bump();
                    self.bump();
                    let (name, _) = self.ident()?;
                    self.expect(&Tok::Colon)?;
                    let ty = self.ty()?;
                    self.expect(&Tok::RParen)?;
                    let body = Box::new(self.seq()?);
                    return Ok(SProc::Exists(name, ty, body, pos));
                }
                _ => {}
            }
            // A parenthesized action followed by `.`, or a parenthesized process.
            let save = self.save();
            if let Ok(act) = self.action() {
                if self.eat(&Tok::Dot) {
                    let rest = self.seq()?;
                    return Ok(SProc::Seq(act, Box::new(rest)));
                }
            }
            self.restore(save);
            self.bump();
            let p = self.proc()?;
            self.expect(&Tok::RParen)?;
            return Ok(p);
        }
        let act = self.action()?;
        self.expect(&Tok::Dot)?;
        let rest = self.seq()?;
        Ok(SProc::Seq(act, Box::new(rest)))
    }

    pub(crate) fn proc(&mut self) -> PResult<SProc> {
        self.nested(Parser::proc_here)
    }

    fn proc_here(&mut self) -> PResult<SProc> {
        let first = self.seq()?;
        if self.eat(&Tok::Bar) {
            let rest = self.proc()?;
            return Ok(SProc::Par(Box::new(first), Box::new(rest)));
        }
        Ok(first)
    }

    // -- items -------------------------------------------------------------------------

    fn item(&mut self) -> PResult<Vec<SItem>> {
        let pos = self.pos();
        let is_main =
            |p: &Parser| (p.is_kw("main") || p.is_kw("P₀") || p.is_kw("P0")) && p.peek_at(1) == &Tok::Eq;
        if is_main(self) {
            self.bump();
            self.bump();
            return Ok(vec![SItem::Main { body: self.proc()?, pos }]);
        }
        if self.is_kw("data")
            && matches!(self.peek_at(1), Tok::Ident(_))
            && matches!(self.peek_at(2), Tok::Eq | Tok::LParen)
        {
            self.bump();
            let (name, _) = self.ident()?;
            let params = self.data_params()?;
            self.expect(&Tok::Eq)?;
            let mut alts = Vec::new();
            loop {
                let (alt, _) = self.ident()?;
                let mut tys = Vec::new();
                if self.eat(&Tok::LParen) {
                    loop {
                        tys.push(self.ty()?);
                        if !self.eat(&Tok::Comma) {
                            break;
                        }
                    }
                    self.expect(&Tok::RParen)?;
                }
                alts.push((alt, tys));
                if !self.eat(&Tok::Bar) {
                    break;
                }
            }
            return Ok(vec![SItem::Data { name, params, alts, pos }]);
        }
        let ext_kw =
            self.is_kw("ext") && matches!(self.peek_at(1), Tok::Ident(_)) && self.peek_at(2) == &Tok::Colon;
        let ext_spec = self.is_kw("Ext") && self.peek_at(1) == &Tok::Colon;
        if ext_kw || ext_spec {
            self.bump();
            if ext_spec {
                self.bump();
            }
            let mut items = Vec::new();
            loop {
                let (name, npos) = self.ident()?;
                self.expect(&Tok::Colon)?;
                let ty = self.ty()?;
                items.push(SItem::Ext { name, ty, pos: npos });
                if !self.eat(&Tok::Comma) {
                    break;
                }
            }
            return Ok(items);
        }
        for kw in ["pred", "table", "proc"] {
            if self.is_kw(kw) && matches!(self.peek_at(1), Tok::Ident(_)) && self.peek_at(2) == &Tok::Colon {
                self.bump();
                let (name, _) = self.ident()?;
                self.expect(&Tok::Colon)?;
                let params = self.signature()?;
                return Ok(vec![match kw {
                    "pred" => SItem::Pred { name, params, pos },
                    "proc" => SItem::Proc { name, params, pos },
                    _ => {
                        let mut rows = Vec::new();
                        if self.eat_kw("rows") || self.eat_kw("row") {
                            while self.peek() == &Tok::LParen {
                                self.bump();
                                rows.push(self.term_list()?);
                                self.expect(&Tok::RParen)?;
                                if !self.eat(&Tok::Comma) {
                                    break;
                                }
                            }
                        }
                        SItem::Table { name, params, rows, pos }
                    }
                }]);
            }
        }
        // A clause: head(params) :- body
        let (head, _) = self.ident()?;
        self.expect(&Tok::LParen)?;
        let mut params = vec![self.ident()?];
        while self.eat(&Tok::Comma) {
            params.push(self.ident()?);
        }
        self.expect(&Tok::RParen)?;
        self.expect(&Tok::ColonDash)?;
        let body = self.proc()?;
        Ok(vec![SItem::Clause { head, params, body, pos }])
    }

    pub(crate) fn program(&mut self) -> PResult<SProgram> {
        let mut items = Vec::new();
        while self.peek() != &Tok::Eof {
            items.extend(self.item()?);
        }
        Ok(SProgram { items })
    }
}

/// Parses a program in the formal syntax into a surface tree.
pub fn parse_formal(src: &str) -> Result<SProgram, Diag> {
    Parser::new(lex(src)?).program()
}

/// Parses a single term (used for values in scripts and expected events).
pub fn parse_term(src: &str) -> Result<STerm, Diag> {
    let mut p = Parser::new(lex(src)?);
    let t = p.term()?;
    p.expect(&Tok::Eof)?;
    Ok(t)
}
