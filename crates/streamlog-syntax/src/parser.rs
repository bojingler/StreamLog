//! Parser for the formal syntax (docs/language/syntax.md, "Formal syntax"). It mirrors the abstract
//! syntax of specification §1 one to one, so the programs of the specification can be
//! pasted as they stand, in Unicode or with the ASCII spellings.

use crate::anon::anonymize;
use crate::ast::*;
use crate::clauses::translate;
use crate::kl1::close_all;
use crate::lexer::{Diag, Pos, Tok, Token, capacity, lex, lex_file};
use streamlog_core::{AggKind, AllKind, Ends, Pole};

pub(crate) struct Parser {
    toks: Vec<Token>,
    i: usize,
    /// How many terms, types and processes are open around the current token.
    depth: u32,
    /// The predicates the program declares by `pred`, found before parsing: the body of
    /// their clauses is a pure goal, where `<` is a comparison and not a send.
    preds: std::collections::BTreeSet<String>,
    /// Whether the body being parsed is a pure goal.
    pub(crate) pure: bool,
}

/// Whether a token can begin an operand of an operator.
pub(crate) fn starts_operand(t: &Tok) -> bool {
    matches!(
        t,
        Tok::Int(_)
            | Tok::Rat(..)
            | Tok::Str(_)
            | Tok::Ident(_)
            | Tok::LParen
            | Tok::LBrace
            | Tok::LBracket
            | Tok::Minus
    )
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

/// A data type has no name that is read as a type parameter wherever a type stands: a value of a
/// type declared as `φ` could be sent nowhere.
pub(crate) fn data_name(name: &str, pos: Pos) -> PResult<()> {
    if !is_greek(name) {
        return Ok(());
    }
    Err(Diag::at(
        pos,
        format!(
            "`{name}` cannot name a data type: a name that begins with a small Greek letter is a type parameter where a type stands (§1.9)"
        ),
    ))
}

impl Parser {
    pub(crate) fn new(toks: Vec<Token>) -> Parser {
        let mut preds = std::collections::BTreeSet::new();
        for w in toks.windows(2) {
            if let (Tok::Ident(kw), Tok::Ident(name)) = (&w[0].tok, &w[1].tok) {
                if kw == "pred" {
                    preds.insert(name.clone());
                }
            }
        }
        Parser { toks, i: 0, depth: 0, preds, pure: false }
    }

    /// Whether clauses with this head are pure goals.
    pub(crate) fn is_pred(&self, head: &str) -> bool {
        self.preds.contains(head)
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
    /// The index of the token at hand.
    pub(crate) fn at(&self) -> usize {
        self.i
    }
    /// Goes on at the token with this index, after an error (`crate::recover`).
    pub(crate) fn go_on_at(&mut self, i: usize) {
        (self.i, self.depth, self.pure) = (i, 0, false);
    }
    /// Whether an item of the formal syntax seems to begin at the token with this index, which begins a
    /// line: a declaration or the initial process by its first word, and a clause by the `:-` that
    /// comes before another line begins at the margin. The item may have an error.
    pub(crate) fn seems_item_at(&self, i: usize) -> bool {
        let Tok::Ident(word) = &self.toks[i].tok else { return false };
        let next = &self.toks[i + 1];
        let apart = next.pos != self.toks[i].end;
        match word.as_str() {
            "main" | "P₀" | "P0" | "Ext" if next.tok != Tok::LParen => true,
            "data" | "ext" | "pred" | "table" | "proc" | "include" if apart => true,
            _ => self.toks[i + 1..]
                .iter()
                .take_while(|t| t.pos.col > 1 && t.tok != Tok::Eof)
                .any(|t| t.tok == Tok::ColonDash),
        }
    }

    /// Where the token read last ends: the end of the item just parsed.
    pub(crate) fn last_end(&self) -> Pos {
        self.toks[self.i.saturating_sub(1)].end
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
        let chan = |p: &mut Parser, ends: Ends| -> PResult<STy> {
            p.expect(&Tok::LParen)?;
            let value = p.ty()?;
            let caps = p.msg_caps()?;
            p.expect(&Tok::RParen)?;
            Ok(STy::Ch(ends, Box::new(value), caps))
        };
        match name.as_str() {
            "ch" => chan(self, Ends::Both),
            "snd" => chan(self, Ends::Send),
            "rcv" => chan(self, Ends::Recv),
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

    /// The capability types of a message type, `; prom(σ₁), …, prom(σₙ)` after its value
    /// type (§1.2, v0.13), if they follow; a comma that is not followed by `prom` is left.
    pub(crate) fn msg_caps(&mut self) -> PResult<Vec<STy>> {
        let mut caps = Vec::new();
        if !self.eat(&Tok::Semi) {
            return Ok(caps);
        }
        loop {
            if !self.eat_kw("prom") {
                return Err(self.error(format!(
                    "expected `prom(σ)` after `;` in a message type, found {}",
                    self.peek()
                )));
            }
            self.expect(&Tok::LParen)?;
            caps.push(self.ty()?);
            self.expect(&Tok::RParen)?;
            if !(self.peek() == &Tok::Comma && matches!(self.peek_at(1), Tok::Ident(w) if w == "prom")) {
                break;
            }
            self.bump();
        }
        Ok(caps)
    }

    /// The capabilities sent with a message, `w₁, …, wₙ` after `;` (§1.5, v0.13): each
    /// `φ!` or a promise variable.
    pub(crate) fn cap_list(&mut self) -> PResult<Vec<SActual>> {
        let mut ws = Vec::new();
        loop {
            let (w, pos) = self.ident()?;
            ws.push(if self.eat(&Tok::Bang) {
                SActual::Bang(w, pos)
            } else {
                SActual::Term(STerm::Ident(w, pos))
            });
            if !self.eat(&Tok::Comma) {
                return Ok(ws);
            }
        }
    }

    /// The binders of the capabilities of a received message, `y₁, …, yₙ` after `;`.
    pub(crate) fn binder_list(&mut self) -> PResult<Vec<String>> {
        let mut ys = Vec::new();
        loop {
            ys.push(self.ident()?.0);
            if !self.eat(&Tok::Comma) {
                return Ok(ys);
            }
        }
    }

    /// An end mark `⁺` or `⁻` after a channel name, if one follows.
    pub(crate) fn end_mark(&mut self) -> Option<Pole> {
        if let Tok::Up(p) = self.peek().clone() {
            self.bump();
            Some(p)
        } else {
            None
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
        if self.peek_at(0) == &Tok::RParen {
            return Err(self.error(
                "expected a mode `+` or `-` (or `prom(τ)` for a procedure): a predicate or procedure has at least one parameter",
            ));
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

    /// A term, or an expression of terms and arithmetic operators (docs/language/syntax.md,
    /// *Operators and lists*).
    pub(crate) fn term(&mut self) -> PResult<STerm> {
        self.nested(Parser::sum)
    }

    /// Runs `f` once per operand of a chain `a op b op c …`, counting each link as one
    /// level of nesting: a chain builds a tree as deep as it is long.
    fn chain(
        &mut self,
        operand: fn(&mut Parser) -> PResult<STerm>,
        op: fn(&Parser) -> Option<ArithOp>,
    ) -> PResult<STerm> {
        let mut lhs = operand(self)?;
        let depth = self.depth;
        let result = loop {
            let pos = self.pos();
            let Some(o) = op(self) else { break Ok(lhs) };
            if self.depth >= MAX_NESTING {
                break Err(self.error(format!(
                    "the program nests more than {MAX_NESTING} levels deep here (terms in terms, or actions in one sequence); split it into smaller parts"
                )));
            }
            self.depth += 1;
            self.bump();
            if o == ArithOp::Div && self.rational_follows() {
                break Err(self.error(
                    "`x / 3/4` would read as `x / (3/4)`, against the left associativity of `/`: `3/4` is one token, a literal; write `x / (3/4)` or `x / 3 / 4`",
                ));
            }
            match operand(self) {
                Ok(rhs) => lhs = STerm::Arith(o, Box::new(lhs), Box::new(rhs), pos),
                Err(e) => break Err(e),
            }
        };
        self.depth = depth;
        result
    }

    fn rational_follows(&self) -> bool {
        matches!(self.peek(), Tok::Rat(..))
            || (self.peek() == &Tok::Minus && matches!(self.peek_at(1), Tok::Rat(..)))
    }

    /// `a + b`, `a - b`: left-associative.
    fn sum(&mut self) -> PResult<STerm> {
        self.chain(Parser::product, |p| match p.peek() {
            Tok::Plus => Some(ArithOp::Add),
            Tok::Minus => Some(ArithOp::Sub),
            _ => None,
        })
    }

    /// `a * b`, `a / b`, `a div b`, `a mod b`: left-associative. `div` and `mod` are
    /// operators only between two operands, so neither is a reserved word.
    fn product(&mut self) -> PResult<STerm> {
        self.chain(Parser::unary, |p| match p.peek() {
            Tok::Times => Some(ArithOp::Mul),
            Tok::Slash => Some(ArithOp::Div),
            Tok::Ident(w) if w == "div" && starts_operand(p.peek_at(1)) => Some(ArithOp::IntDiv),
            Tok::Ident(w) if w == "mod" && starts_operand(p.peek_at(1)) => Some(ArithOp::Mod),
            _ => None,
        })
    }

    /// A sign before a numeral or a rational literal is part of the literal, with or
    /// without a space (§1.2); before anything else it is a negation.
    fn unary(&mut self) -> PResult<STerm> {
        let pos = self.pos();
        if self.peek() != &Tok::Minus {
            return self.primary();
        }
        match self.peek_at(1).clone() {
            Tok::Int(n) => {
                self.bump();
                self.bump();
                Ok(STerm::Int(n.neg(), pos))
            }
            Tok::Rat(n, d) => {
                self.bump();
                self.bump();
                Ok(STerm::Rat(n.neg(), d, pos))
            }
            _ => {
                self.bump();
                let a = self.nested(Parser::unary)?;
                Ok(STerm::Neg(Box::new(a), pos))
            }
        }
    }

    fn primary(&mut self) -> PResult<STerm> {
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
            // A type ascription `(t : τ)` (§1.3), or an expression in parentheses.
            Tok::LParen => {
                self.bump();
                let t = self.term()?;
                if self.eat(&Tok::RParen) {
                    return Ok(t);
                }
                self.expect(&Tok::Colon)?;
                let ty = self.ty()?;
                self.expect(&Tok::RParen)?;
                Ok(STerm::Asc(Box::new(t), ty, pos))
            }
            // List notation: `[]`, `[a, b]`, `[h | t]`, `[a, b | t]`.
            Tok::LBracket => {
                self.bump();
                let mut elems = Vec::new();
                let mut tail = None;
                if !self.eat(&Tok::RBracket) {
                    elems = self.term_list()?;
                    if self.eat(&Tok::Bar) {
                        tail = Some(Box::new(self.term()?));
                    }
                    self.expect(&Tok::RBracket)?;
                }
                Ok(STerm::List(elems, tail, pos))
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
                if let Some(p) = self.end_mark() {
                    return Ok(STerm::End(name, p, pos));
                }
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

    /// The comparison operator at the current token, if there is one.
    pub(crate) fn cmp_op(&self) -> Option<CmpOp> {
        match self.peek() {
            Tok::Lt => Some(CmpOp::Lt),
            Tok::Le => Some(CmpOp::Le),
            Tok::Gt => Some(CmpOp::Gt),
            Tok::Ge => Some(CmpOp::Ge),
            Tok::EqEq => Some(CmpOp::Eq),
            Tok::NotEq => Some(CmpOp::Ne),
            _ => None,
        }
    }

    /// The right operand of a comparison whose operator has just been read. Comparisons do
    /// not chain.
    pub(crate) fn cmp_rhs(&mut self, sep: &str) -> PResult<STerm> {
        let rhs = self.term()?;
        if self.cmp_op().is_some() {
            return Err(self.error(format!(
                "comparisons do not chain: `a < b < c` is not a test; write two atoms, `a < b{sep} b < c`, in a condition"
            )));
        }
        Ok(rhs)
    }

    /// One atom of a condition or query: a call, a comparison or an equation. `sep` is the
    /// separator of atoms in this syntax, for messages.
    pub(crate) fn atom(&mut self, sep: &str) -> PResult<SAtom> {
        let pos = self.pos();
        let lhs = self.term()?;
        if let Some(op) = self.cmp_op() {
            self.bump();
            let rhs = self.cmp_rhs(sep)?;
            return Ok(SAtom::Cmp(op, lhs, rhs, pos));
        }
        if self.eat(&Tok::Eq) {
            let rhs = self.term()?;
            return Ok(SAtom::Eq(lhs, rhs, pos));
        }
        match lhs {
            STerm::App(pred, args, pos) => Ok(SAtom::Call(SQuery { pred, args, pos })),
            _ => Err(Diag::at(pos, "expected a call, a comparison or an equation")),
        }
    }

    /// A condition or query: atoms separated by `sep` (`.` in the formal syntax, `,` in
    /// the KL1-flavoured one).
    pub(crate) fn cond(&mut self, sep: &Tok) -> PResult<SCond> {
        let pos = self.pos();
        let sep_text = if sep == &Tok::Dot { " ." } else { "," };
        let mut atoms = vec![self.atom(sep_text)?];
        while self.eat(sep) {
            atoms.push(self.atom(sep_text)?);
        }
        Ok(SCond { atoms, pos })
    }

    /// The query of `once`: one atom, or a sequence in parentheses (without them, the
    /// separator would continue the process).
    pub(crate) fn once_query(&mut self, sep: &Tok) -> PResult<SCond> {
        if self.eat(&Tok::LParen) {
            let c = self.cond(sep)?;
            self.expect(&Tok::RParen)?;
            return Ok(c);
        }
        let pos = self.pos();
        let sep_text = if sep == &Tok::Dot { " ." } else { "," };
        Ok(SCond { atoms: vec![self.atom(sep_text)?], pos })
    }

    /// A call `p(ū)`: the atom of a negated call or of an aggregate. `what` ends the
    /// message if something else stands here.
    pub(crate) fn call_atom(&mut self, what: &str) -> PResult<SQuery> {
        let pos = self.pos();
        match self.term()? {
            STerm::App(pred, args, pos) => Ok(SQuery { pred, args, pos }),
            _ => Err(Diag::at(pos, format!("expected a call `p(…)` {what}"))),
        }
    }

    /// `¬p(ū)`, or `not p(ū)`, if a negated call starts here (§1.4). `not` is not reserved:
    /// it negates only where a goal begins with it and a call follows.
    pub(crate) fn negation(&mut self) -> PResult<Option<SAct>> {
        let pos = self.pos();
        let ascii =
            self.is_kw("not") && matches!(self.peek_at(1), Tok::Ident(_)) && self.peek_at(2) == &Tok::LParen;
        if self.peek() != &Tok::Not && !ascii {
            return Ok(None);
        }
        self.bump();
        let q = self.call_atom(
            "after `not`: a negated call applies to one atom (§1.4); a condition over several atoms is given a predicate of its own",
        )?;
        Ok(Some(SAct::Not(q, pos)))
    }

    /// After `t =`: `agg{z̄:τ̄ | p(ū)}`, if an aggregate starts here (§1.4). The four words
    /// are not reserved; they are recognized before `{` only. `typed` says whether the
    /// tuple's types must be written (the formal syntax) or may be left out (KL1).
    pub(crate) fn aggregate(&mut self, dest: &STerm, pos: Pos, typed: bool) -> PResult<Option<SAct>> {
        let kind = match self.peek() {
            Tok::Ident(w) if self.peek_at(1) == &Tok::LBrace => match AggKind::from_word(w) {
                Some(k) => k,
                None => return Ok(None),
            },
            _ => return Ok(None),
        };
        self.bump();
        self.bump();
        let mut tuple = Vec::new();
        if !self.eat(&Tok::Bar) {
            loop {
                let (z, zpos) = self.ident()?;
                if !typed && !crate::kl1::is_variable(&z) {
                    return Err(Diag::at(
                        zpos,
                        format!(
                            "the tuple variable `{z}` of an aggregate must be a variable: it starts with an upper-case letter or `_`"
                        ),
                    ));
                }
                let ty = if self.eat(&Tok::Colon) {
                    Some(self.ty()?)
                } else if typed {
                    return Err(Diag::at(
                        zpos,
                        format!(
                            "the tuple variable `{z}` of an aggregate is a binder and has its type written: `{z}:τ` (§1.4)"
                        ),
                    ));
                } else {
                    None
                };
                tuple.push((z, ty, zpos));
                if !self.eat(&Tok::Comma) {
                    break;
                }
            }
            self.expect(&Tok::Bar)?;
        }
        let atom = self.call_atom(
            "in an aggregate: it ranges over the answers of one atom (§1.4); a condition over several atoms is given a predicate of its own",
        )?;
        self.expect(&Tok::RBrace)?;
        Ok(Some(SAct::Agg(Box::new(SAgg { kind, dest: dest.clone(), tuple, atom, pos }))))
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

    /// `all(t : q)`, `tabled all(…)`, `@gpu all(…)` if one starts here; the atoms of `q`
    /// are separated by `sep`.
    pub(crate) fn all_form(&mut self, sep: &Tok) -> PResult<Option<(AllKind, STerm, SCond)>> {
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
        let query = self.cond(sep)?;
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
        if let Some(op) = self.cmp_op() {
            // Where an action of a process stands, `c<t>` is a send; the caller reads it.
            if !self.pure && op == CmpOp::Lt && matches!(lhs, STerm::Ident(..)) {
                return Err(self.error("a send"));
            }
            self.bump();
            let rhs = self.cmp_rhs(" .")?;
            return Ok(SAct::Cmp(op, lhs, rhs, pos));
        }
        self.expect(&Tok::Eq)?;
        if let Some(agg) = self.aggregate(&lhs, pos, true)? {
            return Ok(agg);
        }
        if let Some((kind, template, query)) = self.all_form(&Tok::Dot)? {
            return Ok(SAct::All(kind, lhs, template, query, pos));
        }
        let rhs = self.term()?;
        Ok(SAct::Unify(lhs, rhs, pos))
    }

    fn action(&mut self) -> PResult<SAct> {
        let pos = self.pos();
        if let Some(act) = self.negation()? {
            return Ok(act);
        }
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
        // `group w q(ē)` (v0.13); `group(…)` is a call of a procedure of that name.
        if self.is_kw("group") && matches!(self.peek_at(1), Tok::Ident(_)) {
            self.bump();
            let (w, wpos) = self.ident()?;
            let cap = if self.eat(&Tok::Bang) {
                SActual::Bang(w, wpos)
            } else {
                SActual::Term(STerm::Ident(w, wpos))
            };
            let (q, _) = self.ident()?;
            self.expect(&Tok::LParen)?;
            let es = self.actuals()?;
            self.expect(&Tok::RParen)?;
            return Ok(SAct::Group(cap, q, es, pos));
        }
        if self.eat_kw("once") {
            return Ok(SAct::Once(self.once_query(&Tok::Dot)?));
        }
        // An unparenthesized equation or bind.
        let save = self.save();
        if let Ok(act) = self.equation() {
            return Ok(act);
        }
        self.restore(save);
        let (name, _) = self.ident()?;
        let end = self.end_mark();
        if self.eat(&Tok::LAngle) || self.eat(&Tok::Lt) {
            let t = self.term()?;
            let ws = if self.eat(&Tok::Semi) { self.cap_list()? } else { Vec::new() };
            if !self.eat(&Tok::RAngle) && !self.eat(&Tok::Gt) {
                return Err(self.error(format!(
                    "expected `>` to close the send `{name}<…>`, found {}; a comparison is a test and stands where a query stands: `once {name} < …` or `if {name} < … then … else …`",
                    self.peek()
                )));
            }
            return Ok(SAct::Send(name, end, t, ws, pos));
        }
        if self.eat(&Tok::LParen) {
            // A receive is unambiguous with an end or with capabilities: `k⁻(x)`, `k(x ; y)`.
            if end.is_some() || (matches!(self.peek(), Tok::Ident(_)) && self.peek_at(1) == &Tok::Semi) {
                let (x, _) = self.ident()?;
                let ys = if self.eat(&Tok::Semi) { self.binder_list()? } else { Vec::new() };
                self.expect(&Tok::RParen)?;
                return Ok(SAct::Recv(name, end, x, ys, pos));
            }
            let parenthesis = self.peek() == &Tok::LParen;
            let es = self.actuals()?;
            self.expect(&Tok::RParen)?;
            return Ok(SAct::App(name, es, pos, parenthesis));
        }
        if end.is_some() {
            return Err(
                self.error(format!("expected a send or a receive on `{name}`, found {}", self.peek()))
            );
        }
        Err(self.error(format!("expected an action, found `{name}` followed by {}", self.peek())))
    }

    fn seq(&mut self) -> PResult<SProc> {
        self.nested(Parser::seq_here)
    }

    fn seq_here(&mut self) -> PResult<SProc> {
        let pos = self.pos();
        let operator_follows = matches!(
            self.peek_at(1),
            Tok::Eq
                | Tok::Lt
                | Tok::Gt
                | Tok::Le
                | Tok::Ge
                | Tok::EqEq
                | Tok::NotEq
                | Tok::Plus
                | Tok::Minus
                | Tok::Times
                | Tok::Slash
        );
        if matches!(self.peek(), Tok::Int(n) if n.small() == Some(0)) && !operator_follows {
            self.bump();
            return Ok(SProc::Nil);
        }
        // `on k(x ; ȳ) then P else Q` (v0.13); `on(…)` is a call of that name.
        if self.is_kw("on") && matches!(self.peek_at(1), Tok::Ident(_)) {
            self.bump();
            let (k, _) = self.ident()?;
            let end = self.end_mark();
            self.expect(&Tok::LParen)?;
            let (x, _) = self.ident()?;
            let ys = if self.eat(&Tok::Semi) { self.binder_list()? } else { Vec::new() };
            self.expect(&Tok::RParen)?;
            if !self.eat_kw("then") {
                return Err(self.error("expected `then` after the receive of `on`"));
            }
            let p1 = self.seq()?;
            if !self.eat_kw("else") {
                return Err(self.error("expected `else`"));
            }
            let p2 = self.seq()?;
            return Ok(SProc::On(k, end, x, ys, Box::new(p1), Box::new(p2), pos));
        }
        if self.eat_kw("if") {
            let q = self.cond(&Tok::Dot)?;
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
                    let caps = self.msg_caps()?;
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
                        Some(k) => SProc::NewChan(name, ty, caps, k, body, pos),
                        None if caps.is_empty() => SProc::NewFut(name, ty, body, pos),
                        None => {
                            return Err(Diag::at(
                                pos,
                                "a future's type carries no capabilities; `; prom(…)` belongs to a channel, which has a capacity",
                            ));
                        }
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

    pub(crate) fn item(&mut self) -> PResult<Vec<SItem>> {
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
            let (name, npos) = self.ident()?;
            data_name(&name, npos)?;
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
                            // At least one row, and none missing after a comma: a table without
                            // rows is declared without the word.
                            loop {
                                if !self.eat(&Tok::LParen) {
                                    return Err(self.error(format!(
                                        "expected a row `(…)`, found {}: a table without rows is declared without `rows`, and no comma follows the last row",
                                        self.peek()
                                    )));
                                }
                                rows.push(self.term_list()?);
                                self.expect(&Tok::RParen)?;
                                if !self.eat(&Tok::Comma) {
                                    break;
                                }
                            }
                        }
                        let source = self.table_source()?;
                        SItem::Table { name, params, rows, source, file_rows: Default::default(), pos }
                    }
                }]);
            }
        }
        // A clause: head(patterns) :- [guard |] body
        let (head, _) = self.ident()?;
        let params = self.head_patterns()?;
        self.expect(&Tok::ColonDash)?;
        self.pure = self.is_pred(&head);
        let parts = self.guard_and_body(false, &Tok::Dot, |p| p.proc());
        self.pure = false;
        let (guard, body) = parts?;
        Ok(vec![SItem::Clause { head, params, guard, body, pos }])
    }

    /// The patterns of a clause head, in parentheses (docs/language/syntax.md, *Patterns*): terms
    /// without operators.
    pub(crate) fn head_patterns(&mut self) -> PResult<Vec<STerm>> {
        self.expect(&Tok::LParen)?;
        let mut params = Vec::new();
        loop {
            let pattern = self.term()?;
            no_operator(&pattern)?;
            params.push(pattern);
            if !self.eat(&Tok::Comma) {
                break;
            }
        }
        self.expect(&Tok::RParen)?;
        Ok(params)
    }

    /// The guard and the body of a clause, after its `:-` (docs/language/syntax.md, *Clause sets*).
    /// A guard begins the body if a `|` stands at bracket depth zero before the clause ends
    /// and what comes before it reads as a guard. A guard and a sequence can begin alike
    /// (`x < y | …` and the send `x<y> . …`), which is why the parser looks that far ahead.
    /// A body with a `|` of its own is refused by the checker, since a procedure body is
    /// sequential and a pure goal has no parallel composition (§1.6): its sequence ends in
    /// `0` or `)`, never reads as a condition, and is read as a body so that the checker
    /// can say so. Where neither reading works, the error that came further is reported.
    pub(crate) fn guard_and_body(
        &mut self,
        kl1: bool,
        sep: &Tok,
        body: impl Fn(&mut Self) -> PResult<SProc>,
    ) -> PResult<(Option<SGuard>, SProc)> {
        if !self.guard_follows(kl1) {
            return Ok((None, body(self)?));
        }
        let (start, depth) = (self.i, self.depth);
        let guard_err = match self.guard(sep) {
            Ok(guard) => return Ok((Some(guard), body(self)?)),
            Err(e) => e,
        };
        self.i = start;
        self.depth = depth;
        match body(self) {
            Ok(b) => Ok((None, b)),
            Err(body_err) => {
                let key = |d: &Diag| d.pos.map(|p| (p.line, p.col));
                Err(if key(&body_err) > key(&guard_err) { body_err } else { guard_err })
            }
        }
    }

    /// Whether a `|` stands at bracket depth zero before the clause that starts here ends.
    /// A clause ends with `.` in the KL1-flavoured syntax (`kl1`); in the formal syntax,
    /// whose conditions separate their atoms with `.`, it ends where the next item begins.
    fn guard_follows(&self, kl1: bool) -> bool {
        let mut depth = 0usize;
        let mut i = 0;
        loop {
            match self.peek_at(i) {
                Tok::Eof => return false,
                Tok::LParen | Tok::LBracket | Tok::LBrace | Tok::LAngle => depth += 1,
                Tok::RParen | Tok::RBracket | Tok::RBrace | Tok::RAngle => depth = depth.saturating_sub(1),
                Tok::Bar if depth == 0 => return true,
                Tok::Dot if depth == 0 && kl1 => return false,
                Tok::ColonDash if depth == 0 => return false,
                Tok::Ident(_) if depth == 0 && !kl1 && self.item_starts_at(i) => return false,
                _ => {}
            }
            i += 1;
        }
    }

    /// Whether a declaration or the initial process of the formal syntax begins at the
    /// token `i` ahead.
    fn item_starts_at(&self, i: usize) -> bool {
        let Tok::Ident(w) = self.peek_at(i) else { return false };
        let next = self.peek_at(i + 1);
        match w.as_str() {
            "main" | "P₀" | "P0" => next == &Tok::Eq,
            "include" => matches!(next, Tok::Str(_) | Tok::Ident(_)),
            "Ext" => next == &Tok::Colon,
            "data" => matches!(next, Tok::Ident(_)) && matches!(self.peek_at(i + 2), Tok::Eq | Tok::LParen),
            "ext" | "pred" | "table" | "proc" => {
                matches!(next, Tok::Ident(_)) && self.peek_at(i + 2) == &Tok::Colon
            }
            _ => false,
        }
    }

    /// A guard and its bar: a condition, as after `if` (`sep` separates its atoms), in the
    /// formal syntax with binders `(∃x:τ)` for its variables before it.
    pub(crate) fn guard(&mut self, sep: &Tok) -> PResult<SGuard> {
        let pos = self.pos();
        let mut binders = Vec::new();
        while sep == &Tok::Dot && self.peek() == &Tok::LParen && self.peek_at(1) == &Tok::Exists {
            self.bump();
            self.bump();
            let (name, npos) = self.ident()?;
            self.expect(&Tok::Colon)?;
            let ty = self.ty()?;
            self.expect(&Tok::RParen)?;
            binders.push((name, ty, npos));
        }
        let cond = self.cond(sep)?;
        if !self.eat(&Tok::Bar) {
            return Err(self.error(format!(
                "expected `|` after the guard, found {}: a guard is a condition, as after `if`",
                self.peek()
            )));
        }
        Ok(SGuard { binders, cond, pos })
    }

    pub(crate) fn program(&mut self) -> PResult<SProgram> {
        let mut items = Vec::new();
        let mut includes = Vec::new();
        let mut extents = Vec::new();
        while self.peek() != &Tok::Eof {
            if let Some(include) = self.include()? {
                includes.push(include);
                continue;
            }
            let start = self.pos();
            let read = self.item()?;
            let end = self.last_end();
            extents.extend(read.iter().map(|_| (start, end)));
            items.extend(read);
        }
        Ok(SProgram { items, includes, extents, ..SProgram::default() })
    }

    /// The file a table's rows are read from, if `from "…"` follows, with `encoding "…"`
    /// and `format "…"` in either order (docs/reference/files.md, *Tables read from files*). The
    /// three words mean this only before a string, so they stay identifiers elsewhere.
    pub(crate) fn table_source(&mut self) -> PResult<Option<STableSource>> {
        if !self.is_kw("from") || !matches!(self.peek_at(1), Tok::Str(_)) {
            return Ok(None);
        }
        let pos = self.pos();
        self.bump();
        let Tok::Str(path) = self.bump() else { unreachable!("checked above") };
        let mut source = STableSource { path, encoding: None, format: None, pos };
        loop {
            let word = if self.is_kw("encoding") {
                "encoding"
            } else if self.is_kw("format") {
                "format"
            } else {
                break;
            };
            if !matches!(self.peek_at(1), Tok::Str(_)) {
                break;
            }
            let at = self.pos();
            self.bump();
            let Tok::Str(value) = self.bump() else { unreachable!("checked above") };
            let slot = if word == "encoding" { &mut source.encoding } else { &mut source.format };
            if slot.replace(value).is_some() {
                return Err(Diag::at(at, format!("the table's `{word}` is given twice")));
            }
        }
        Ok(Some(source))
    }

    /// An `include` line of the formal syntax, if one begins here: `include "geo.sl"` names
    /// a file, `include listkit` a module of the library (docs/language/syntax.md, *Included files*).
    pub(crate) fn include(&mut self) -> PResult<Option<(SInclude, Pos)>> {
        if !self.is_kw("include") || !matches!(self.peek_at(1), Tok::Str(_) | Tok::Ident(_)) {
            return Ok(None);
        }
        let pos = self.pos();
        self.bump();
        let target = match self.bump() {
            Tok::Str(path) => SInclude::File(path),
            Tok::Ident(module) => SInclude::Module(module),
            _ => unreachable!("checked above"),
        };
        Ok(Some((target, pos)))
    }
}

/// Refuses an operator in a pattern: an expression would need calls of the built-ins, and a
/// clause head has no place for them (docs/language/syntax.md, *Patterns*). A negative numeral is a
/// literal, not an operator.
pub(crate) fn no_operator(t: &STerm) -> PResult<()> {
    match t {
        STerm::Arith(_, _, _, pos) | STerm::Neg(_, pos) => Err(Diag::at(
            *pos,
            "a pattern has no operators: an expression would need calls, and a clause head has no place for them; write a variable and compute the value in the body",
        )),
        STerm::Ident(..) | STerm::End(..) | STerm::Int(..) | STerm::Rat(..) | STerm::Str(..) => Ok(()),
        STerm::App(_, args, _) | STerm::SetLit(args, _) => args.iter().try_for_each(no_operator),
        STerm::Asc(t, _, _) => no_operator(t),
        STerm::List(elems, tail, _) => {
            elems.iter().try_for_each(no_operator)?;
            tail.as_deref().map_or(Ok(()), no_operator)
        }
    }
}

/// Parses a program in the formal syntax into a surface tree, with every anonymous
/// variable `_` renamed apart and bound (`crate::anon`), its patterns and clause sets
/// translated (`crate::clauses`). A program with `include` lines is read by the loader
/// (`crate::load`, `crate::load_file`), which puts its files together.
pub fn parse_formal(src: &str) -> Result<SProgram, Diag> {
    let mut prog = read_formal(src, 0)?;
    no_includes(&prog)?;
    finish(&mut prog, &[])?;
    Ok(prog)
}

/// Reads the text of one file of the formal syntax: its items and its include lines, before
/// anything is translated. `file` is its index in the program (see [`Pos::file`]).
pub(crate) fn read_formal(src: &str, file: u32) -> Result<SProgram, Diag> {
    Parser::new(lex_file(src, file)?).program()
}

/// Refuses include lines where no loader resolves them.
pub(crate) fn no_includes(prog: &SProgram) -> Result<(), Diag> {
    match prog.includes.first() {
        Some((_, pos)) => Err(Diag::at(
            *pos,
            "an `include` line is resolved by the loader: read the program with `streamlog_syntax::load` or `load_file` (docs/language/syntax.md, *Included files*)",
        )),
        None => Ok(()),
    }
}

/// The steps after reading, for one file (docs/language/syntax.md, *Patterns and clause sets*): `_`
/// renamed apart, patterns and clause sets translated, implicit binders closed. `context`
/// holds the declarations of the other files of the program, which the translation and the
/// inference of binder types read as if they stood in this file.
pub(crate) fn finish(prog: &mut SProgram, context: &[SItem]) -> Result<(), Diag> {
    let k = context.len();
    let own = std::mem::take(&mut prog.items);
    prog.items = context.iter().cloned().chain(own).collect();
    let mut seen = anonymize(prog)?;
    translate(prog, &mut seen)?;
    if prog.kl1 {
        close_all(prog, None)?;
    } else if seen.contains(&true) {
        close_all(prog, Some(&seen))?;
    }
    prog.items.drain(..k);
    Ok(())
}

/// Parses a single term (used for values in scripts and expected events).
pub fn parse_term(src: &str) -> Result<STerm, Diag> {
    let mut p = Parser::new(lex(src)?);
    let t = p.term()?;
    p.expect(&Tok::Eof)?;
    Ok(t)
}
