//! Lowering: from a surface tree to the core language. This is where identifiers are
//! resolved, binders receive their identities (shadowing becomes α-renaming, §2.1), calls
//! are directed by signatures (§1.3), and the well-formedness conditions of §1.1 and §1.6
//! that concern symbols and clause heads are enforced.

use crate::anon::{ANON, is_anonymous};
use crate::ast::*;
use crate::facts::{FileRows, Named, Piece};
use crate::lexer::{Diag, Pos};
use std::cell::Cell;
use std::collections::{BTreeMap, BTreeSet};
use std::sync::Arc;
use streamlog_core::notation::{self, Arith, Cmp};
use streamlog_core::threads::fill_parts;
use streamlog_core::{
    Action, Actual, AggKind, Aggregate, Cap, DataDecl, Ends, Goal, Include, Mode, Msg, Name, Number,
    PRELUDE_CTORS, PRELUDE_TYPES, ParamTy, Pole, PredKind, PredSig, Proc, ProcClause, ProcSig, Program,
    PureClause, Query, Supply, Symbol, TableFile, Term, Ty, Var, WrittenBody, WrittenClause, builtin, cons,
    in_reserved_namespace, is_builtin_symbol, namespace, nil,
};

fn arith(op: ArithOp) -> Arith {
    match op {
        ArithOp::Add => Arith::Add,
        ArithOp::Sub => Arith::Sub,
        ArithOp::Mul => Arith::Mul,
        ArithOp::Div => Arith::Div,
        ArithOp::IntDiv => Arith::IntDiv,
        ArithOp::Mod => Arith::Mod,
    }
}

fn cmp(op: CmpOp) -> Cmp {
    match op {
        CmpOp::Lt => Cmp::Lt,
        CmpOp::Le => Cmp::Le,
        CmpOp::Gt => Cmp::Gt,
        CmpOp::Ge => Cmp::Ge,
        CmpOp::Eq => Cmp::Eq,
        CmpOp::Ne => Cmp::Ne,
    }
}

/// Why an expression cannot stand in a place (docs/language/syntax.md, *Operators and lists*).
fn no_place(pos: Pos, place: &str, advice: &str) -> Diag {
    Diag::at(pos, format!("an expression has no place for its calls in {place}; {advice}"))
}

const FIRST: &str = "compute the value first and use a variable";

/// Words that are not constructors, predicates, procedures or variables (§1.1), and the
/// keywords of the concrete syntax.
const RESERVED: &[&str] = &[
    "member", "tup", "all", "tabled", "once", "if", "then", "else", "wait", "spawn", "new", "exists", "data",
    "ext", "Ext", "pred", "table", "proc", "rows", "row", "main", "include",
];

/// The names of the built-in types that the prelude does not declare: reserved as names of data
/// types and free as every other name (§1.1; §2.6, N68 and N69). Those of the prelude are
/// `PRELUDE_TYPES`.
const TYPE_NAMES: &[&str] = &["int", "rat", "string", "set", "ch", "snd", "rcv", "fut", "prom"];

/// Whether a word has a meaning in every program, whatever the program declares: a reserved word, the
/// name of a type, or a name of the prelude or of a built-in.
pub(crate) fn is_known(word: &str) -> bool {
    RESERVED.contains(&word)
        || TYPE_NAMES.contains(&word)
        || PRELUDE_TYPES.contains(&word)
        || PRELUDE_CTORS.contains(&word)
        || is_builtin_symbol(word)
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum Global {
    Ctor,
    Ext,
    Pred,
    Proc,
}

impl Global {
    fn describe(self) -> &'static str {
        match self {
            Global::Ctor => "a constant or constructor",
            Global::Ext => "an environment channel",
            Global::Pred => "a pure predicate",
            Global::Proc => "a procedure",
        }
    }
}

#[derive(Clone, Debug)]
enum Binding {
    Var(Var),
    Name(Name),
}

/// Whether names may be written as literals: yes in processes, no in pure goals (§1.4).
#[derive(Clone, Copy, PartialEq, Eq)]
enum Ctx {
    Pure,
    Process,
}

struct Lower {
    prog: Program,
    /// Data type names, of the prelude and the program, with their numbers of parameters.
    data_arity: BTreeMap<String, usize>,
    globals: BTreeMap<String, Global>,
    supply: Supply,
    scope: Vec<(String, Binding)>,
    /// The next number for an expression node of operator notation.
    exprs: Cell<u32>,
    /// While a clause body or the initial process is lowered: the position of each node,
    /// in the order the checker visits them (`Sources::spans`).
    spans: Option<Vec<Option<Pos>>>,
    /// The positions of the nodes of each body, keyed by the place of the checker.
    bodies: BTreeMap<String, Vec<Option<Pos>>>,
}

type LResult<T> = Result<T, Diag>;

impl Lower {
    fn ty(&self, t: &STy) -> LResult<Ty> {
        Ok(match t {
            STy::Named(n, args, pos) => {
                let base = match n.as_str() {
                    "int" => Some(Ty::Int),
                    "rat" => Some(Ty::Rat),
                    "string" => Some(Ty::Str),
                    _ => None,
                };
                if let Some(base) = base {
                    if !args.is_empty() {
                        return Err(Diag::at(*pos, format!("the base type `{n}` takes no type arguments")));
                    }
                    return Ok(base);
                }
                let Some(&arity) = self.data_arity.get(n) else {
                    return Err(Diag::at(*pos, format!("unknown type `{n}`")));
                };
                if args.len() != arity {
                    return Err(Diag::at(
                        *pos,
                        format!(
                            "the data type `{n}` takes {arity} type argument(s), {} given (§1.9)",
                            args.len()
                        ),
                    ));
                }
                Ty::Data(Symbol::new(n), args.iter().map(|a| self.ty(a)).collect::<LResult<Vec<_>>>()?)
            }
            STy::Param(a, _, pos) if namespace(a).is_some() => {
                return Err(Diag::at(*pos, format!("type parameter `{a}`: {NEVER_QUALIFIED}")));
            }
            STy::Param(a, nf, _) => Ty::Param(Symbol::new(a), *nf),
            STy::Ch(e, t, caps) => {
                let mut msg = vec![self.ty(t)?];
                for c in caps {
                    msg.push(self.ty(c)?);
                }
                Ty::Ch(*e, msg)
            }
            STy::Fut(t) => Ty::fut(self.ty(t)?),
            STy::Set(t) => Ty::set(self.ty(t)?),
        })
    }

    fn declare(&mut self, name: &str, kind: Global, pos: Pos) -> LResult<()> {
        if is_builtin_symbol(name) {
            return Err(Diag::at(pos, builtin_reserved(name)));
        }
        if PRELUDE_CTORS.contains(&name) {
            return Err(Diag::at(pos, prelude_reserved(name)));
        }
        if RESERVED.contains(&name) {
            return Err(Diag::at(pos, format!("`{name}` is a reserved word (§1.1)")));
        }
        if let Some(prev) = self.globals.get(name) {
            return Err(Diag::at(
                pos,
                format!(
                    "`{name}` is already declared as {}; the symbol classes are pairwise disjoint (§1.1)",
                    prev.describe()
                ),
            ));
        }
        self.globals.insert(name.to_string(), kind);
        Ok(())
    }

    fn lookup(&self, name: &str) -> Option<&Binding> {
        self.scope.iter().rev().find(|(n, _)| n == name).map(|(_, b)| b)
    }

    fn check_binder(&self, name: &str, pos: Pos) -> LResult<()> {
        if namespace(name).is_some() {
            return Err(Diag::at(pos, format!("`{name}` cannot be bound: {NEVER_QUALIFIED}")));
        }
        if RESERVED.contains(&name) {
            return Err(Diag::at(pos, format!("`{name}` is a reserved word and cannot be bound (§1.1)")));
        }
        if let Some(g) = self.globals.get(name) {
            return Err(Diag::at(
                pos,
                format!(
                    "`{name}` is {} and cannot be bound: the symbol classes are pairwise disjoint (§1.1)",
                    g.describe()
                ),
            ));
        }
        Ok(())
    }

    fn bind_var(&mut self, name: &str, pos: Pos) -> LResult<Var> {
        self.check_binder(name, pos)?;
        // Each `_` was renamed apart (`crate::anon`); its variable is called `_` again.
        let base = if is_anonymous(name) { ANON } else { name };
        let x = Var { base: Symbol::new(base), id: self.supply.fresh() };
        self.scope.push((name.to_string(), Binding::Var(x.clone())));
        Ok(x)
    }

    fn bind_name(&mut self, name: &str, pos: Pos) -> LResult<Name> {
        self.check_binder(name, pos)?;
        let n = Name::Bound(Symbol::new(name), self.supply.fresh());
        self.scope.push((name.to_string(), Binding::Name(n.clone())));
        Ok(n)
    }

    fn term(&self, t: &STerm, ctx: Ctx) -> LResult<Term> {
        match t {
            STerm::Int(n, _) => Ok(Term::Int(n.clone())),
            STerm::Rat(n, d, _) => Ok(rational(n, d)),
            STerm::Str(s, _) => Ok(Term::Str(s.as_str().into())),
            STerm::Asc(t, ty, _) => Ok(Term::asc(self.term(t, ctx)?, self.ty(ty)?)),
            STerm::Arith(op, a, b, _) => {
                let (a, b) = (self.term(a, ctx)?, self.term(b, ctx)?);
                Ok(arith(*op).node(self.next_expr(), vec![a, b]))
            }
            STerm::Neg(a, _) => {
                let a = self.term(a, ctx)?;
                Ok(Arith::Neg.node(self.next_expr(), vec![a]))
            }
            // List notation is the prelude's `cons` and `nil` (§1.9).
            STerm::List(elems, tail, _) => {
                let tail = match tail {
                    Some(t) => self.term(t, ctx)?,
                    None => nil(),
                };
                let elems = elems.iter().map(|e| self.term(e, ctx)).collect::<LResult<Vec<_>>>()?;
                Ok(elems.into_iter().rev().fold(tail, |t, h| cons(h, t)))
            }
            // A set written in a program is a value, normalized: `{2, 1, 2}` is `{1, 2}`
            // (§1.3). A set with a variable or a name in it is not a term.
            STerm::SetLit(elems, pos) => {
                let elems = elems.iter().map(|e| self.term(e, ctx)).collect::<LResult<Vec<_>>>()?;
                if elems.iter().any(notation::has_expr) {
                    return Err(no_place(*pos, "a set value, which holds values only", FIRST));
                }
                if let Some(bad) = elems.iter().find(|e| !e.strip().is_name_free_value()) {
                    return Err(Diag::at(
                        *pos,
                        format!(
                            "a set written in a program holds values only, and `{bad}` is not one: a set with a variable in it would need unification of sets (§1.3); build it with `all` or the set built-ins"
                        ),
                    ));
                }
                Ok(Term::set(elems))
            }
            // An end `c⁺` or `c⁻` (§1.3, v0.13) exists only for a name bound by `ν`.
            STerm::End(name, pole, pos) => match self.lookup(name) {
                Some(Binding::Name(n)) if ctx == Ctx::Process => Ok(Term::End(n.clone(), *pole)),
                Some(Binding::Name(_)) => Err(Diag::at(
                    *pos,
                    format!("pure goals contain no names as literals (§1.4): `{name}{}`", pole.mark()),
                )),
                _ => Err(Diag::at(
                    *pos,
                    format!(
                        "`{name}{}`: only a channel bound by `ν` has ends (§1.3); `{name}` is not one",
                        pole.mark()
                    ),
                )),
            },
            STerm::Ident(name, pos) => {
                match self.lookup(name) {
                    Some(Binding::Var(x)) => return Ok(Term::Var(x.clone())),
                    Some(Binding::Name(n)) => return Ok(Term::Name(n.clone())),
                    None => {}
                }
                match self.globals.get(name.as_str()) {
                    Some(Global::Ext) if ctx == Ctx::Process => Ok(Term::Name(Name::Ext(Symbol::new(name)))),
                    Some(Global::Ext) => Err(Diag::at(
                        *pos,
                        format!("pure goals contain no names as literals (§1.4): `{name}`"),
                    )),
                    Some(Global::Ctor) => {
                        let Some((_, ctor, tys)) = self.prog.ctor(&Symbol::new(name)) else {
                            return Err(refused_ctor(name, *pos));
                        };
                        if !tys.is_empty() {
                            return Err(Diag::at(
                                *pos,
                                format!("constructor `{name}` takes {} argument(s)", tys.len()),
                            ));
                        }
                        Ok(Term::Ctor(ctor, Vec::new().into()))
                    }
                    Some(g) => Err(Diag::at(*pos, format!("`{name}` is {}, not a term", g.describe()))),
                    None => Err(Diag::at(*pos, format!("unknown identifier `{name}`"))),
                }
            }
            STerm::App(name, args, pos) => {
                if self.globals.get(name.as_str()) != Some(&Global::Ctor) {
                    return Err(Diag::at(*pos, format!("`{name}` is not a constructor")));
                }
                let Some((_, ctor, tys)) = self.prog.ctor(&Symbol::new(name)) else {
                    return Err(refused_ctor(name, *pos));
                };
                if tys.len() != args.len() {
                    return Err(Diag::at(
                        *pos,
                        format!("constructor `{name}` takes {} argument(s), {} given", tys.len(), args.len()),
                    ));
                }
                let args = args.iter().map(|a| self.term(a, ctx)).collect::<LResult<Vec<_>>>()?;
                Ok(Term::Ctor(ctor, args.into()))
            }
        }
    }

    fn next_expr(&self) -> u32 {
        let n = self.exprs.get();
        self.exprs.set(n + 1);
        n
    }

    /// A condition, or the query of `once` or of an all form. One call without operators is
    /// the query itself; anything else written with notation is a condition `#cond(k)`,
    /// which the checker elaborates (`streamlog_core::notation`).
    fn cond(&mut self, c: &SCond, ctx: Ctx) -> LResult<Query> {
        if let [SAtom::Call(q)] = c.atoms.as_slice() {
            let q = self.query(q, ctx)?;
            if !notation::query_has_notation(&q) {
                return Ok(q);
            }
        }
        let goal = self.atoms(c, ctx)?;
        self.prog.conds.push(goal);
        Ok(notation::cond_query(self.prog.conds.len() - 1))
    }

    /// The atoms of a condition as a goal.
    fn atoms(&mut self, c: &SCond, ctx: Ctx) -> LResult<Goal> {
        let mut atoms = Vec::new();
        for a in &c.atoms {
            atoms.push(match a {
                SAtom::Call(q) => Goal::Call(self.query(q, ctx)?, Box::new(Goal::True)),
                SAtom::Cmp(op, a, b, _) => {
                    Goal::Call(cmp(*op).query(self.term(a, ctx)?, self.term(b, ctx)?), Box::new(Goal::True))
                }
                SAtom::Eq(a, b, _) => {
                    Goal::Unify(self.term(a, ctx)?, self.term(b, ctx)?, Box::new(Goal::True))
                }
            });
        }
        Ok(atoms.into_iter().rev().fold(Goal::True, |rest, a| match a {
            Goal::Call(q, _) => Goal::Call(q, Box::new(rest)),
            Goal::Unify(a, b, _) => Goal::Unify(a, b, Box::new(rest)),
            other => other,
        }))
    }

    /// A clause as its source wrote it (`SProgram::written`), for the printers: its
    /// binders, its patterns, its guard and its body.
    fn written(&mut self, w: &SWritten, pure: bool) -> LResult<WrittenClause> {
        self.scope.clear();
        let mut binders = Vec::new();
        for (name, ty, pos) in &w.binders {
            let ty = self.ty(ty)?;
            binders.push((self.bind_var(name, *pos)?, ty));
        }
        let ctx = if pure { Ctx::Pure } else { Ctx::Process };
        let head = w.head.iter().map(|t| self.term(t, ctx)).collect::<LResult<Vec<_>>>()?;
        let guard = w.guard.as_ref().map(|c| self.atoms(c, ctx)).transpose()?;
        let body = if pure {
            WrittenBody::Goal(self.goal(&w.body)?)
        } else {
            WrittenBody::Proc(self.process(&w.body)?)
        };
        Ok(WrittenClause { binders, head, guard, body })
    }

    fn query(&self, q: &SQuery, ctx: Ctx) -> LResult<Query> {
        if self.lookup(&q.pred).is_some() {
            return Err(Diag::at(
                q.pos,
                format!("`{}` is a variable or a name, not a pure predicate", q.pred),
            ));
        }
        // Said as the checker says it, which also judges programs that were not read from a text.
        if is_builtin_symbol(&q.pred) {
            if builtin(&q.pred).is_none() {
                return Err(Diag::at(q.pos, streamlog_core::no_such_builtin(&q.pred)));
            }
        } else if self.globals.get(&q.pred) != Some(&Global::Pred) {
            return Err(Diag::at(q.pos, format!("`{}` is not a declared pure predicate (query)", q.pred)));
        }
        let args = q.args.iter().map(|a| self.term(a, ctx)).collect::<LResult<Vec<_>>>()?;
        Ok(Query { pred: Symbol::new(&q.pred), args })
    }

    /// The channel or future position `k ::= c | φ | x` of a send, receive or wait.
    fn position(&self, k: &str, pos: Pos) -> LResult<Term> {
        self.term(&STerm::Ident(k.to_string(), pos), Ctx::Process)
    }

    /// A channel position with an end, `c⁺` or `c⁻`, or without one (v0.13).
    fn position_at(&self, k: &str, end: Option<Pole>, pos: Pos) -> LResult<Term> {
        match end {
            Some(p) => self.term(&STerm::End(k.to_string(), p, pos), Ctx::Process),
            None => self.position(k, pos),
        }
    }

    /// A capability written as an actual: `φ!` or a promise variable.
    fn cap_actual(&self, w: &SActual) -> LResult<Cap> {
        match w {
            SActual::Bang(name, p) => self.cap(name, true, *p),
            SActual::Term(STerm::Ident(name, p)) => self.cap(name, false, *p),
            SActual::Term(t) => {
                Err(Diag::at(t.pos(), "a capability is `φ!` or a promise variable, not a term (§1.5)"))
            }
        }
    }

    fn cap(&self, name: &str, banged: bool, pos: Pos) -> LResult<Cap> {
        match (self.lookup(name), banged) {
            (Some(Binding::Name(n)), true) => Ok(Cap::Fut(n.clone())),
            (Some(Binding::Var(x)), false) => Ok(Cap::Var(x.clone())),
            (Some(Binding::Name(_)), false) => Err(Diag::at(
                pos,
                format!("the write capability of the future `{name}` is written `{name}!` (§1.3)"),
            )),
            (Some(Binding::Var(_)), true) => {
                Err(Diag::at(pos, format!("`{name}` is a variable; `!` applies to a future name (§1.3)")))
            }
            (None, _) => Err(Diag::at(pos, format!("`{name}` is not a write capability in scope"))),
        }
    }

    fn actuals(&self, q: &str, es: &[SActual], pos: Pos) -> LResult<Vec<Actual>> {
        let Some(sig) = self.prog.procs.get(&Symbol::new(q)).cloned() else {
            return Err(Diag::at(pos, format!("procedure `{q}` has a declaration with an error")));
        };
        if sig.params.len() != es.len() {
            return Err(Diag::at(
                pos,
                format!("procedure `{q}` takes {} argument(s), {} given", sig.params.len(), es.len()),
            ));
        }
        sig.params
            .iter()
            .zip(es)
            .enumerate()
            .map(|(i, (param, e))| match (param, e) {
                (ParamTy::Val(..), SActual::Term(t)) => Ok(Actual::Term(self.term(t, Ctx::Process)?)),
                (ParamTy::Val(..), SActual::Bang(name, p)) => Err(Diag::at(
                    *p,
                    format!(
                        "argument {} of `{q}` takes a term, not the write capability `{name}!` (§1.3)",
                        i + 1
                    ),
                )),
                (ParamTy::Prom(_), SActual::Bang(name, p)) => Ok(Actual::Cap(self.cap(name, true, *p)?)),
                (ParamTy::Prom(_), SActual::Term(STerm::Ident(name, p))) => {
                    Ok(Actual::Cap(self.cap(name, false, *p)?))
                }
                (ParamTy::Prom(_), SActual::Term(t)) => Err(Diag::at(
                    t.pos(),
                    format!("argument {} of `{q}` takes a write capability, not a term (§1.3)", i + 1),
                )),
            })
            .collect()
    }

    /// Records where a node of the body being lowered stands (`Sources::spans`).
    fn node(&mut self, p: &SProc) {
        if let Some(spans) = &mut self.spans {
            spans.push(match p {
                SProc::Nil | SProc::Par(..) => None,
                SProc::Seq(act, _) => Some(act_pos(act)),
                SProc::If(c, _, _) => Some(c.pos),
                SProc::On(.., pos)
                | SProc::NewChan(.., pos)
                | SProc::NewFut(.., pos)
                | SProc::Exists(.., pos) => Some(*pos),
            });
        }
    }

    fn goal(&mut self, p: &SProc) -> LResult<Goal> {
        self.node(p);
        let effect = |pos: Pos, what: &str| {
            Err(Diag::at(
                pos,
                format!("{what} is not allowed in a pure goal: pure goals contain no effects (§1.4)"),
            ))
        };
        match p {
            SProc::Nil => Ok(Goal::True),
            SProc::Exists(x, ty, body, pos) => {
                let ty = self.ty(ty)?;
                let depth = self.scope.len();
                let x = self.bind_var(x, *pos)?;
                let body = self.goal(body);
                self.scope.truncate(depth);
                Ok(Goal::Exists(x, ty, Box::new(body?)))
            }
            SProc::Seq(act, rest) => match act {
                SAct::Unify(a, b, _) => {
                    let (a, b) = (self.term(a, Ctx::Pure)?, self.term(b, Ctx::Pure)?);
                    Ok(Goal::Unify(a, b, Box::new(self.goal(rest)?)))
                }
                SAct::App(pred, es, pos, _) => {
                    let mut args = Vec::new();
                    for e in es {
                        match e {
                            SActual::Term(t) => args.push(t.clone()),
                            SActual::Bang(_, p) => return effect(*p, "a write capability"),
                        }
                    }
                    let q = self.query(&SQuery { pred: pred.clone(), args, pos: *pos }, Ctx::Pure)?;
                    Ok(Goal::Call(q, Box::new(self.goal(rest)?)))
                }
                SAct::Cmp(op, a, b, _) => {
                    let q = cmp(*op).query(self.term(a, Ctx::Pure)?, self.term(b, Ctx::Pure)?);
                    Ok(Goal::Call(q, Box::new(self.goal(rest)?)))
                }
                SAct::Not(q, pos) => {
                    let q = self.query(q, Ctx::Pure)?;
                    if q.args.iter().any(notation::has_expr) {
                        return Err(no_place(*pos, "a negated call", FIRST));
                    }
                    Ok(Goal::Not(q, Box::new(self.goal(rest)?)))
                }
                SAct::Agg(a) => {
                    let agg = self.aggregate(a)?;
                    Ok(Goal::Agg(Box::new(agg), Box::new(self.goal(rest)?)))
                }
                SAct::Send(.., pos) => effect(*pos, "a send"),
                SAct::Recv(.., pos) => effect(*pos, "a receive"),
                SAct::Group(.., pos) => effect(*pos, "`group`"),
                SAct::Bind(_, _, _, pos) => effect(*pos, "a bind"),
                SAct::Wait(_, _, pos) => effect(*pos, "`wait`"),
                SAct::Spawn(_, _, pos) => effect(*pos, "`spawn`"),
                SAct::Once(c) => effect(c.pos, "`once`"),
                SAct::All(_, _, _, _, pos) => effect(*pos, "an `all` form"),
            },
            SProc::If(c, _, _) => effect(c.pos, "`if`"),
            SProc::Par(..) => Err(Diag::new("parallel composition does not occur in pure goals (§1.4)")),
            SProc::NewChan(.., pos) | SProc::NewFut(_, _, _, pos) => effect(*pos, "a `ν` binder"),
            SProc::On(.., pos) => effect(*pos, "`on`"),
        }
    }

    /// `t = agg{z̄:τ̄ | p(ū)}` (§1.4): the tuple variables are pairwise distinct binders of
    /// the atom, each of which occurs in it.
    fn aggregate(&mut self, a: &SAgg) -> LResult<Aggregate> {
        let dest = self.term(&a.dest, Ctx::Pure)?;
        for (i, (z, _, zpos)) in a.tuple.iter().enumerate() {
            if a.tuple[..i].iter().any(|(y, _, _)| y == z) {
                return Err(Diag::at(
                    *zpos,
                    format!(
                        "`{z}` occurs twice in the tuple of the aggregate; its variables are pairwise distinct (§1.4)"
                    ),
                ));
            }
        }
        let depth = self.scope.len();
        let lowered = (|| {
            let mut tuple = Vec::new();
            for (z, ty, zpos) in &a.tuple {
                let Some(ty) = ty else {
                    return Err(Diag::at(
                        *zpos,
                        format!("the tuple variable `{z}` of an aggregate has no type (§1.4)"),
                    ));
                };
                let ty = self.ty(ty)?;
                tuple.push((self.bind_var(z, *zpos)?, ty));
            }
            let atom = self.query(&a.atom, Ctx::Pure)?;
            Ok((tuple, atom))
        })();
        self.scope.truncate(depth);
        let (tuple, atom) = lowered?;
        if notation::has_expr(&dest) || atom.args.iter().any(notation::has_expr) {
            return Err(no_place(a.pos, "an aggregate", FIRST));
        }
        let mut vars = std::collections::BTreeSet::new();
        atom.collect_vars(&mut vars);
        for ((z, _), (name, _, zpos)) in tuple.iter().zip(&a.tuple) {
            if !vars.contains(z) {
                return Err(Diag::at(
                    *zpos,
                    format!("the tuple variable `{name}` does not occur in the atom of the aggregate (§1.4)"),
                ));
            }
        }
        if a.kind != AggKind::Count && tuple.is_empty() {
            return Err(Diag::at(
                a.pos,
                format!(
                    "`{}` needs a tuple whose first variable is the one aggregated: `{}{{z:τ | p(…)}}` (§1.4)",
                    a.kind.word(),
                    a.kind.word()
                ),
            ));
        }
        Ok(Aggregate { kind: a.kind, dest, tuple, atom })
    }

    fn action(&mut self, act: &SAct) -> LResult<Action> {
        Ok(match act {
            SAct::Send(k, end, t, ws, pos) => {
                let k = self.position_at(k, *end, *pos)?;
                let t = self.term(t, Ctx::Process)?;
                Action::Send(k, t, ws.iter().map(|w| self.cap_actual(w)).collect::<LResult<_>>()?)
            }
            SAct::Recv(k, end, x, ys, pos) => {
                let k = self.position_at(k, *end, *pos)?;
                let x = self.bind_var(x, *pos)?;
                Action::Recv(k, x, ys.iter().map(|y| self.bind_var(y, *pos)).collect::<LResult<_>>()?)
            }
            SAct::Group(w, q, es, pos) => {
                if self.globals.get(q.as_str()) != Some(&Global::Proc) || self.lookup(q).is_some() {
                    return Err(Diag::at(*pos, format!("`group` needs a procedure; `{q}` is not one")));
                }
                let w = self.cap_actual(w)?;
                Action::Group(w, Symbol::new(q), self.actuals(q, es, *pos)?)
            }
            SAct::Unify(a, b, _) => Action::Unify(self.term(a, Ctx::Process)?, self.term(b, Ctx::Process)?),
            SAct::Bind(w, banged, t, pos) => {
                Action::Bind(self.cap(w, *banged, *pos)?, self.term(t, Ctx::Process)?)
            }
            SAct::Wait(k, x, pos) => {
                let k = self.position(k, *pos)?;
                Action::Wait(k, self.bind_var(x, *pos)?)
            }
            SAct::Spawn(q, es, pos) => {
                if self.globals.get(q.as_str()) != Some(&Global::Proc) || self.lookup(q).is_some() {
                    return Err(Diag::at(*pos, format!("`spawn` needs a procedure; `{q}` is not one")));
                }
                Action::Spawn(Symbol::new(q), self.actuals(q, es, *pos)?)
            }
            SAct::Once(c) => Action::Once(self.cond(c, Ctx::Process)?),
            SAct::All(kind, d, t, c, pos) => {
                let (d, t) = (self.term(d, Ctx::Process)?, self.term(t, Ctx::Process)?);
                if notation::has_expr(&d) {
                    return Err(no_place(
                        *pos,
                        "the destination of an all form",
                        "it is a variable or a set value",
                    ));
                }
                if notation::has_expr(&t) {
                    return Err(no_place(
                        *pos,
                        "the template of an all form, which collects what the query binds",
                        "compute the value in the query, or in a predicate it calls",
                    ));
                }
                Action::All(*kind, d, t, self.cond(c, Ctx::Process)?)
            }
            SAct::Not(_, pos) => {
                return Err(Diag::at(
                    *pos,
                    "a negated call is a pure goal (§1.4); in a process, ask with `if p(…) then 0 else …`",
                ));
            }
            SAct::Agg(a) => {
                return Err(Diag::at(
                    a.pos,
                    "an aggregate is a pure goal (§1.4); in a process, give it a predicate of its own and ask with `once`",
                ));
            }
            SAct::Cmp(op, _, _, pos) => {
                let o = cmp(*op).spelling();
                return Err(Diag::at(
                    *pos,
                    format!(
                        "a comparison is a test and stands where a query stands, not as an action: `once a {o} b`, or `if a {o} b then … else …`"
                    ),
                ));
            }
            SAct::App(f, es, pos, parenthesis) => {
                let is_position =
                    self.lookup(f).is_some() || self.globals.get(f.as_str()) == Some(&Global::Ext);
                if is_position {
                    // A receive `k(x)`.
                    return match es.as_slice() {
                        [SActual::Term(STerm::Ident(x, xpos))] if *parenthesis => Err(Diag::at(
                            *xpos,
                            format!(
                                "a receive binds a variable, which stands without parentheses of its own: `{f}({x})`"
                            ),
                        )),
                        [SActual::Term(STerm::Ident(x, xpos))] => {
                            let k = self.position(f, *pos)?;
                            Ok(Action::Recv(k, self.bind_var(x, *xpos)?, Vec::new()))
                        }
                        _ => Err(Diag::at(
                            *pos,
                            format!("a receive on `{f}` binds exactly one variable: `{f}(x)`"),
                        )),
                    };
                }
                match self.globals.get(f.as_str()) {
                    Some(Global::Proc) => Action::Call(Symbol::new(f), self.actuals(f, es, *pos)?),
                    Some(Global::Pred) => {
                        return Err(Diag::at(
                            *pos,
                            format!(
                                "`{f}` is a pure predicate; effectful code reaches it only through `once`, `if` or an `all` form (§0)"
                            ),
                        ));
                    }
                    _ if is_builtin_symbol(f) => {
                        return Err(Diag::at(
                            *pos,
                            format!(
                                "`{f}` is a built-in pure predicate; use `once`, `if` or an `all` form (§0)"
                            ),
                        ));
                    }
                    Some(Global::Ctor) => {
                        return Err(Diag::at(*pos, format!("`{f}` is a constructor, not an action")));
                    }
                    _ => return Err(Diag::at(*pos, format!("unknown procedure or channel `{f}`"))),
                }
            }
        })
    }

    fn process(&mut self, p: &SProc) -> LResult<Proc> {
        let depth = self.scope.len();
        let result = self.process_inner(p);
        self.scope.truncate(depth);
        result
    }

    fn process_inner(&mut self, p: &SProc) -> LResult<Proc> {
        self.node(p);
        Ok(match p {
            SProc::Nil => Proc::Nil,
            SProc::Seq(act, rest) => {
                let act = self.action(act)?;
                Proc::Act(act, Box::new(self.process_inner(rest)?))
            }
            SProc::If(c, p1, p2) => {
                let q = self.cond(c, Ctx::Process)?;
                Proc::If(q, Box::new(self.process(p1)?), Box::new(self.process(p2)?))
            }
            SProc::Par(p1, p2) => Proc::Par(Box::new(self.process(p1)?), Box::new(self.process(p2)?)),
            // `on k(x ; ȳ) then P else Q`: `x` and `ȳ` are bound in `P` only (§1.7, v0.13).
            SProc::On(k, end, x, ys, p1, p2, pos) => {
                let k = self.position_at(k, *end, *pos)?;
                let depth = self.scope.len();
                let x = self.bind_var(x, *pos)?;
                let ys = ys.iter().map(|y| self.bind_var(y, *pos)).collect::<LResult<Vec<_>>>()?;
                let p1 = self.process(p1)?;
                self.scope.truncate(depth);
                let p2 = self.process(p2)?;
                Proc::On(k, x, ys, Box::new(p1), Box::new(p2))
            }
            SProc::NewChan(c, ty, caps, cap, body, pos) => {
                let value = self.ty(ty)?;
                let caps = caps.iter().map(|t| self.ty(t)).collect::<LResult<Vec<_>>>()?;
                let c = self.bind_name(c, *pos)?;
                Proc::NewChan(c, Msg { value, caps }, *cap, Box::new(self.process_inner(body)?))
            }
            SProc::NewFut(f, ty, body, pos) => {
                let ty = self.ty(ty)?;
                let f = self.bind_name(f, *pos)?;
                Proc::NewFut(f, ty, Box::new(self.process_inner(body)?))
            }
            SProc::Exists(x, ty, body, pos) => {
                let ty = self.ty(ty)?;
                let x = self.bind_var(x, *pos)?;
                Proc::Exists(x, ty, Box::new(self.process_inner(body)?))
            }
        })
    }

    fn head(&mut self, head: &str, params: &[STerm], arity: usize, pos: Pos) -> LResult<Vec<Var>> {
        if params.len() != arity {
            return Err(Diag::at(
                pos,
                format!("`{head}` has {arity} parameter(s), the clause head has {}", params.len()),
            ));
        }
        // `crate::clauses` has turned every pattern into an equation.
        let params = params
            .iter()
            .map(|t| match t {
                STerm::Ident(name, p) => Ok((name.clone(), *p)),
                other => Err(Diag::at(
                    other.pos(),
                    "a pattern stands only in a clause head of a declared predicate or procedure",
                )),
            })
            .collect::<LResult<Vec<_>>>()?;
        let mut vars = Vec::new();
        for (i, (name, ppos)) in params.iter().enumerate() {
            if params[..i].iter().any(|(n, _)| n == name) {
                return Err(Diag::at(
                    *ppos,
                    format!(
                        "clause heads are linear: parameter `{name}` occurs twice in the head of `{head}` (§1.6)"
                    ),
                ));
            }
            vars.push(self.bind_var(name, *ppos)?);
        }
        Ok(vars)
    }

    fn clause(&mut self, head: &str, params: &[STerm], body: &SProc, pos: Pos) -> LResult<()> {
        let sym = Symbol::new(head);
        self.scope.clear();
        match self.globals.get(head) {
            Some(Global::Pred) => {
                let sig = self.prog.preds[&sym].clone();
                if sig.kind == PredKind::Table {
                    return Err(Diag::at(
                        pos,
                        format!(
                            "`{head}` is declared by `table`: its clauses are exactly its rows, and it cannot head a handwritten clause (§1.6)"
                        ),
                    ));
                }
                let params = self.head(head, params, sig.params.len(), pos)?;
                self.spans = Some(Vec::new());
                let body = self.goal(body);
                let spans = self.spans.take().unwrap_or_default();
                let body = body?;
                let clauses = self.prog.clauses.entry(sym).or_default();
                clauses.push(PureClause { params, body });
                self.bodies.insert(format!("clause {} of {head}", clauses.len()), spans);
            }
            Some(Global::Proc) => {
                let arity = self.prog.procs[&sym].params.len();
                let params = self.head(head, params, arity, pos)?;
                self.spans = Some(Vec::new());
                let body = self.process(body);
                let spans = self.spans.take().unwrap_or_default();
                let body = body?;
                self.prog.proc_clauses.entry(sym).or_default().push(ProcClause { params, body });
                self.bodies.insert(format!("clause of {head}"), spans);
            }
            _ if is_builtin_symbol(head) => {
                return Err(Diag::at(pos, builtin_reserved(head)));
            }
            _ => {
                return Err(Diag::at(
                    pos,
                    format!("clause for `{head}`, which is not declared by `pred` or `proc` (§1.6)"),
                ));
            }
        }
        Ok(())
    }
}

fn params(lo: &Lower, ps: &[SParam], what: &str, pos: Pos) -> LResult<Vec<ParamTy>> {
    ps.iter()
        .map(|p| match p {
            SParam::Val(m, t) => {
                Ok(ParamTy::Val(if *m == SMode::In { Mode::In } else { Mode::Out }, lo.ty(t)?))
            }
            SParam::Prom(t) if what == "proc" => Ok(ParamTy::Prom(lo.ty(t)?)),
            SParam::Prom(_) => Err(Diag::at(
                pos,
                "only procedures have promise parameters; pure predicates take terms only (§1.3)",
            )),
        })
        .collect()
}

/// Lowers a surface program to the core language, reporting every error found.
pub fn lower(sp: &SProgram) -> Result<Program, Vec<Diag>> {
    lower_with_warnings(sp).map(|(prog, _)| prog)
}

/// Lowers a surface program, with the warnings about it besides the program: variables that
/// occur only once (`crate::singletons`), in the order of the text.
pub fn lower_with_warnings(sp: &SProgram) -> Result<(Program, Vec<Diag>), Vec<Diag>> {
    let file_rows = sp.items.iter().map(|item| match item {
        SItem::Table { file_rows, .. } => Some(FileRows::clone(file_rows)),
        _ => None,
    });
    lower_with_rows(sp, file_rows.collect())
}

/// Puts the constants of data types into the rows of a file, where the places of their names stand
/// (`crate::facts::Piece`): `constants` has each with a column it occurs in.
fn put_constants(rows: &mut [Vec<Term>], constants: &[(usize, Term)]) {
    let columns: BTreeSet<usize> = constants.iter().map(|(column, _)| *column).collect();
    if columns.is_empty() {
        return;
    }
    fill_parts(rows, |_, rows| {
        for row in rows {
            for &j in &columns {
                let Term::Int(at) = &row[j] else { unreachable!("the reader put a place there") };
                let at = at.small().and_then(|at| usize::try_from(at).ok()).expect("a place in a list");
                row[j] = constants[at].1.clone();
            }
        }
    });
}

/// Takes the rows read from files out of the program, for [`lower_with_rows`]: there may be
/// millions, and they become the rows of the lowered program.
pub(crate) fn take_rows(sp: &mut SProgram) -> Vec<Option<FileRows>> {
    let taken = sp.items.iter_mut().map(|item| match item {
        SItem::Table { file_rows, .. } => Some(Arc::unwrap_or_clone(std::mem::take(file_rows))),
        _ => None,
    });
    taken.collect()
}

/// As [`lower_with_warnings`], with the rows that were read from the file of each item.
pub(crate) fn lower_with_rows(
    sp: &SProgram,
    file_rows: Vec<Option<FileRows>>,
) -> Result<(Program, Vec<Diag>), Vec<Diag>> {
    let mut lo = Lower {
        prog: Program::empty(),
        data_arity: BTreeMap::new(),
        globals: BTreeMap::new(),
        supply: Supply::default(),
        scope: Vec::new(),
        exprs: Cell::new(0),
        spans: None,
        bodies: BTreeMap::new(),
    };
    // The prelude (§1.9): its types and constructors are in every program.
    for decl in &lo.prog.datas {
        lo.data_arity.insert(decl.name.to_string(), decl.params.len());
        for (c, _) in &decl.alts {
            lo.globals.insert(c.to_string(), Global::Ctor);
        }
    }
    let mut diags = Vec::new();
    macro_rules! attempt {
        ($e:expr) => {
            if let Err(d) = $e {
                diags.push(d);
            }
        };
    }

    // Data type names first, so that declarations may refer to one another.
    let mut refused = Vec::new();
    for item in &sp.items {
        if let SItem::Data { name, params, pos, .. } = item {
            if PRELUDE_TYPES.contains(&name.as_str()) {
                diags.push(Diag::at(*pos, prelude_reserved(name)));
            } else if in_reserved_namespace(name) {
                diags.push(Diag::at(*pos, format!("data type `{name}` {}", in_reserved(name))));
            } else if TYPE_NAMES.contains(&name.as_str()) {
                diags.push(Diag::at(
                    *pos,
                    format!(
                        "`{name}` is a built-in type, and its name is reserved: a data type cannot have it (§1.1)"
                    ),
                ));
            } else if RESERVED.contains(&name.as_str()) || is_builtin_symbol(name) {
                diags.push(Diag::at(*pos, format!("data type `{name}` is reserved (§1.1)")));
            } else if lo.data_arity.contains_key(name) {
                diags.push(Diag::at(*pos, format!("data type `{name}` is declared twice")));
            } else {
                lo.data_arity.insert(name.clone(), params.len());
                continue;
            }
            refused.push(*pos);
        }
    }
    for item in &sp.items {
        if let SItem::Data { name, params, alts, pos } = item {
            if refused.contains(pos) {
                continue;
            }
            attempt!((|| -> LResult<()> {
                let mut lowered = Vec::new();
                for (alt, tys) in alts {
                    lo.declare(alt, Global::Ctor, *pos)?;
                    lowered
                        .push((Symbol::new(alt), tys.iter().map(|t| lo.ty(t)).collect::<LResult<Vec<_>>>()?));
                }
                let params = params.iter().map(|(a, nf, _)| (Symbol::new(a), *nf)).collect();
                lo.prog.datas.push(DataDecl { name: Symbol::new(name), params, alts: lowered });
                Ok(())
            })());
        }
    }
    // Signatures.
    let mut undeclared: BTreeSet<&str> = BTreeSet::new();
    for item in &sp.items {
        let told = diags.len();
        match item {
            SItem::Ext { name, ty, pos } => attempt!((|| -> LResult<()> {
                let payload = match lo.ty(ty)? {
                    Ty::Ch(Ends::Both, mut msg) if msg.len() == 1 => msg.pop().expect("one type"),
                    // N66 (v0.13): no ends and no capabilities cross the boundary.
                    Ty::Ch(Ends::Both, _) => {
                        return Err(Diag::at(
                            *pos,
                            format!(
                                "environment channel `{name}` carries values only: its messages carry no capabilities (§1.6)"
                            ),
                        ));
                    }
                    _ => {
                        return Err(Diag::at(
                            *pos,
                            format!("environment channel `{name}` must have a type `ch(τ)` (§1.6)"),
                        ));
                    }
                };
                if namespace(name).is_some() {
                    return Err(Diag::at(*pos, format!("environment channel `{name}`: {NEVER_QUALIFIED}")));
                }
                lo.declare(name, Global::Ext, *pos)?;
                lo.prog.ext.push((Symbol::new(name), payload));
                Ok(())
            })()),
            SItem::Pred { name, params: ps, pos } | SItem::Table { name, params: ps, pos, .. } => {
                attempt!((|| -> LResult<()> {
                    let is_table = matches!(item, SItem::Table { .. });
                    let lowered = params(&lo, ps, "pred", *pos)?;
                    let sig: Vec<(Mode, Ty)> = lowered
                        .into_iter()
                        .map(|p| match p {
                            ParamTy::Val(m, t) => (m, t),
                            ParamTy::Prom(_) => unreachable!("rejected above"),
                        })
                        .collect();
                    if is_table && sig.iter().any(|(m, _)| *m != Mode::Out) {
                        return Err(Diag::at(
                            *pos,
                            format!("every column of table `{name}` has mode `−` (§1.6)"),
                        ));
                    }
                    lo.declare(name, Global::Pred, *pos)?;
                    let kind = if is_table { PredKind::Table } else { PredKind::Pred };
                    lo.prog.preds.insert(Symbol::new(name), PredSig { kind, params: sig });
                    lo.prog.decl_order.push(Symbol::new(name));
                    Ok(())
                })())
            }
            SItem::Proc { name, params: ps, pos } => attempt!((|| -> LResult<()> {
                let lowered = params(&lo, ps, "proc", *pos)?;
                lo.declare(name, Global::Proc, *pos)?;
                lo.prog.procs.insert(Symbol::new(name), ProcSig { params: lowered });
                lo.prog.decl_order.push(Symbol::new(name));
                Ok(())
            })()),
            _ => {}
        }
        if let (SItem::Pred { name, .. } | SItem::Proc { name, .. }, true) = (item, diags.len() > told) {
            undeclared.insert(name);
        }
    }
    // Table rows: constants only (§1.6).
    for (item, file_rows) in sp.items.iter().zip(file_rows) {
        if let SItem::Table { name, rows, pos, .. } = item {
            let sym = Symbol::new(name);
            let Some(arity) = lo.prog.preds.get(&sym).map(|s| s.params.len()) else { continue };
            let mut lowered = Vec::new();
            for row in rows {
                attempt!((|| -> LResult<()> {
                    if row.len() != arity {
                        return Err(Diag::at(
                            *pos,
                            format!("a row of `{name}` has {} column(s), expected {arity}", row.len()),
                        ));
                    }
                    let mut cells = Vec::new();
                    for cell in row {
                        if matches!(cell, STerm::Arith(..) | STerm::Neg(..)) {
                            return Err(no_place(
                                cell.pos(),
                                "a table row, which holds constants",
                                "write the value",
                            ));
                        }
                        let ok = matches!(cell, STerm::Int(..) | STerm::Rat(..) | STerm::Str(..))
                            || matches!(cell, STerm::Ident(c, _) if lo.globals.get(c.as_str()) == Some(&Global::Ctor));
                        if !ok {
                            return Err(Diag::at(
                                cell.pos(),
                                format!(
                                    "rows of `{name}` consist of constants: literals and nullary constructors (§1.6)"
                                ),
                            ));
                        }
                        cells.push(lo.term(cell, Ctx::Pure)?);
                    }
                    lowered.push(cells);
                    Ok(())
                })());
            }
            if let SItem::Table { params, source: Some(source), .. } = item {
                lo.prog.table_files.insert(
                    sym.clone(),
                    TableFile {
                        path: source.path.clone(),
                        encoding: source.encoding.clone(),
                        format: source.format.clone(),
                        written: lowered.clone(),
                    },
                );
                // The rows of the file: the loader read each cell at its column's kind
                // (`crate::facts`), so the constants of data types are all that is left to check.
                // Each name is checked where it stands first, so the first wrong cell stops the
                // table, with its place in the file.
                attempt!((|| -> LResult<()> {
                    for Piece { mut rows, names } in file_rows.into_iter().flat_map(|file| file.pieces) {
                        let mut constants = Vec::with_capacity(names.len());
                        for Named { column, name: c, pos: at } in names {
                            let (SParam::Val(_, ty) | SParam::Prom(ty)) = &params[column];
                            let STy::Named(tname, _, _) = ty else { unreachable!("checked by the loader") };
                            match lo.prog.ctor(&Symbol::new(&c)) {
                                Some((decl, _, [])) if decl.name == Symbol::new(tname) => {}
                                _ => {
                                    return Err(Diag::at(
                                        at,
                                        format!(
                                            "`{c}` is not a constant of the data type {tname}, the type of this column of `{name}`"
                                        ),
                                    ));
                                }
                            }
                            constants.push((column, lo.term(&STerm::Ident(c, at), Ctx::Pure)?));
                        }
                        put_constants(&mut rows, &constants);
                        lowered.append(&mut rows);
                    }
                    Ok(())
                })());
            }
            lo.prog.set_table_rows(sym, lowered);
        }
    }
    // Clauses and the initial process.
    let mut mains = 0;
    for item in &sp.items {
        match item {
            // The clauses of a declaration that was refused: the error is told already.
            SItem::Clause { head, .. }
                if undeclared.contains(head.as_str())
                    && !matches!(lo.globals.get(head), Some(Global::Pred | Global::Proc)) => {}
            SItem::Clause { head, params, body, pos, .. } => attempt!(lo.clause(head, params, body, *pos)),
            SItem::Main { body, pos } => {
                mains += 1;
                if mains > 1 {
                    diags.push(Diag::at(*pos, "a program has one initial process"));
                    continue;
                }
                lo.scope.clear();
                lo.spans = Some(Vec::new());
                let lowered = lo.process(body);
                let spans = lo.spans.take().unwrap_or_default();
                lo.bodies.insert("main".to_string(), spans);
                match lowered {
                    Ok(p) => lo.prog.main = p,
                    Err(d) => diags.push(d),
                }
            }
            _ => {}
        }
    }
    if mains == 0 {
        diags
            .push(Diag::new("the program has no initial process (`main = …`, in a `.kl1` file `main :- …`)"));
    }
    // The clauses as written, for the printers. Their errors are those of the clauses that
    // run, reported above.
    if diags.is_empty() {
        for (head, ws) in &sp.written {
            let pure = lo.prog.preds.contains_key(&Symbol::new(head));
            let mut lowered = Vec::with_capacity(ws.len());
            for w in ws {
                lowered.push(match w {
                    Some(w) => Some(lo.written(w, pure).map_err(|d| vec![d])?),
                    None => None,
                });
            }
            lo.prog.written_clauses.insert(Symbol::new(head), lowered);
        }
    }
    lo.prog.next_id = lo.supply.0;
    if !diags.is_empty() {
        return Err(diags);
    }
    // Ascriptions are removed before the program runs (§1.3); the program as written is
    // kept beside it, for the checker and the printers.
    let warnings = sp.warnings.clone();
    let mut prog = lo.prog;
    // Where a program from several files comes from, for the printers (*Included files*).
    prog.sources.includes = sp
        .includes
        .iter()
        .map(|(target, _)| match target {
            SInclude::File(path) => Include::File(path.clone()),
            SInclude::Module(module) => Include::Module(Symbol::new(module)),
        })
        .collect();
    prog.sources.included =
        sp.included.iter().map(|(name, file)| (Symbol::new(name), file.clone())).collect();
    prog.sources.spots = sp.spots.clone();
    prog.sources.comments = sp.comments.clone();
    let spot = |pos: Pos| streamlog_core::Spot {
        file: if pos.file == 0 {
            String::new()
        } else {
            sp.names.get(pos.file as usize).cloned().unwrap_or_default()
        },
        line: pos.line,
        col: pos.col,
    };
    prog.sources.spans = lo
        .bodies
        .into_iter()
        .map(|(place, spans)| (place, spans.into_iter().map(|p| p.map(spot)).collect()))
        .collect();
    if let Some(mut stripped) = prog.stripped() {
        stripped.annotated = Some(Box::new(prog));
        prog = stripped;
    }
    Ok((prog, warnings))
}

/// Where an action, or an atom standing where an action stands, was written.
fn act_pos(act: &SAct) -> Pos {
    match act {
        SAct::Send(.., pos)
        | SAct::App(_, _, pos, _)
        | SAct::Recv(.., pos)
        | SAct::Unify(.., pos)
        | SAct::Bind(.., pos)
        | SAct::Wait(.., pos)
        | SAct::Spawn(.., pos)
        | SAct::Group(.., pos)
        | SAct::All(.., pos)
        | SAct::Cmp(.., pos)
        | SAct::Not(.., pos) => *pos,
        SAct::Once(c) => c.pos,
        SAct::Agg(a) => a.pos,
    }
}

/// The value of a rational literal `n/d` (§1.2). A literal whose value is an integer is that
/// integer, ascribed `rat`: it has the type `rat` only, and `(x = 4/2)` is rejected for an
/// `x : int` (§2.6, N31).
pub(crate) fn rational(n: &streamlog_core::Integer, d: &streamlog_core::Integer) -> Term {
    match Number::make(n, d) {
        Some(Number::Int(v)) => Term::asc(Term::Int(v), Ty::Rat),
        Some(q) => Term::number(q),
        None => unreachable!("the lexer refuses a zero denominator"),
    }
}

/// Lowers a surface term to a name-free value of the program: literals, constants,
/// constructor terms and set values. Used for inputs, scripts and expected events.
pub fn lower_value(prog: &Program, t: &STerm) -> Result<Term, Diag> {
    Ok(match t {
        STerm::Int(n, _) => Term::Int(n.clone()),
        STerm::Rat(n, d, _) => rational(n, d),
        STerm::Asc(_, _, pos) => {
            return Err(Diag::at(*pos, "a value is written without a type ascription"));
        }
        STerm::Arith(_, _, _, pos) | STerm::Neg(_, pos) => {
            return Err(Diag::at(*pos, "a value is written without operators: an expression is not a value"));
        }
        STerm::List(elems, tail, _) => {
            let tail = match tail {
                Some(t) => lower_value(prog, t)?,
                None => nil(),
            };
            let elems = elems.iter().map(|e| lower_value(prog, e)).collect::<Result<Vec<_>, _>>()?;
            elems.into_iter().rev().fold(tail, |t, h| cons(h, t))
        }
        STerm::Str(s, _) => Term::Str(s.as_str().into()),
        STerm::SetLit(elems, _) => {
            Term::set(elems.iter().map(|e| lower_value(prog, e)).collect::<Result<Vec<_>, _>>()?)
        }
        STerm::End(name, _, pos) => {
            return Err(Diag::at(
                *pos,
                format!("`{name}` is a name, not a value: names do not cross the boundary"),
            ));
        }
        STerm::Ident(name, pos) => match prog.ctor(&Symbol::new(name)) {
            Some((_, ctor, [])) => Term::Ctor(ctor, Vec::new().into()),
            _ => return Err(Diag::at(*pos, format!("`{name}` is not a constant of the program"))),
        },
        STerm::App(name, args, pos) => match prog.ctor(&Symbol::new(name)) {
            Some((_, ctor, tys)) if tys.len() == args.len() => Term::Ctor(
                ctor,
                args.iter().map(|a| lower_value(prog, a)).collect::<Result<Vec<_>, _>>()?.into(),
            ),
            _ => {
                return Err(Diag::at(*pos, format!("`{name}` is not a constructor of arity {}", args.len())));
            }
        },
    })
}

/// Why a name of the prelude cannot be declared (§1.1, §1.9).
pub(crate) fn prelude_reserved(name: &str) -> String {
    format!(
        "`{name}` is a name of the prelude and is reserved: `list`, `option` and `pair` are not names of declared data types, and `nil`, `cons`, `none`, `some` and `pair` are not declared as constants, constructors, predicates or procedures (§1.1, §1.9)"
    )
}

/// Why a built-in symbol cannot be declared, bound or given clauses (§1.1, §1.6).
fn builtin_reserved(name: &str) -> String {
    if builtin(name).is_some() {
        format!("`{name}` is built in: a built-in cannot be declared and cannot head a clause (§1.6)")
    } else {
        format!("`{name}` is not built in, and it {}", in_reserved(name))
    }
}

/// Why a qualified name in a reserved namespace that is not built in cannot be declared.
fn in_reserved(name: &str) -> String {
    let ns = namespace(name).unwrap_or(name);
    format!(
        "is in the reserved namespace `{ns}`, where nothing can be declared, bound or given clauses (§1.1)"
    )
}

/// Only symbols may be qualified (§1.1).
const NEVER_QUALIFIED: &str =
    "variables, type parameters, channel names and future names are never qualified names `ns::name` (§1.1)";

/// A constructor whose data declaration was refused: its name is declared, but its type is
/// not. The declaration's own diagnostic says why.
fn refused_ctor(name: &str, pos: Pos) -> Diag {
    Diag::at(pos, format!("constructor `{name}` belongs to a data declaration that has an error"))
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::data::{JSON_DEPTH, MAX_EXPONENT};
    use crate::parser::MAX_NESTING;
    use std::collections::BTreeSet;
    use streamlog_core::RESERVED_NAMESPACES;

    /// `docs/language/syntax.md` in one line; a checkout on Windows may end its lines with CR LF.
    fn document() -> String {
        include_str!("../../../docs/language/syntax.md").split_whitespace().collect::<Vec<_>>().join(" ")
    }

    /// The words between backquotes in the text between `from` and `to`.
    fn listed(document: &str, from: &str, to: &str) -> BTreeSet<String> {
        let rest =
            document.split_once(from).unwrap_or_else(|| panic!("no {from:?} in docs/language/syntax.md")).1;
        let text = rest.split_once(to).unwrap_or_else(|| panic!("no {to:?} after {from:?}")).0;
        text.split('`').skip(1).step_by(2).map(str::to_string).collect()
    }

    fn set(words: &[&str]) -> BTreeSet<String> {
        words.iter().map(|w| w.to_string()).collect()
    }

    #[test]
    fn the_document_lists_the_reserved_words() {
        let document = document();
        let words = listed(&document, "**Reserved words.**", "The specification reserves eight");
        assert_eq!(words, set(RESERVED), "docs/language/syntax.md, *Restrictions of the concrete syntax*");
        let types = listed(&document, "reserved as names of data types**", "Everything else may have them");
        assert_eq!(types, set(TYPE_NAMES), "docs/language/syntax.md, *Restrictions of the concrete syntax*");
        let namespaces = listed(&document, "names in the **reserved namespaces**", "(§1.1, §1.8)");
        assert_eq!(namespaces, set(RESERVED_NAMESPACES), "docs/language/syntax.md, *Lexical rules*");
    }

    #[test]
    fn the_document_states_the_limits() {
        let limits = document();
        let limits = limits.split_once("### Limits").expect("docs/language/syntax.md, *Limits*").1;
        let grouped = |n: u64| {
            let digits = n.to_string();
            let mut text = String::new();
            for (i, d) in digits.chars().enumerate() {
                if i > 0 && (digits.len() - i) % 3 == 0 {
                    text.push(',');
                }
                text.push(d);
            }
            text
        };
        for (what, limit) in [
            ("levels of nesting in a program", grouped(MAX_NESTING.into())),
            ("levels of nesting in JSON", grouped(JSON_DEPTH as u64)),
            ("exponent of a decimal", format!("−{0} to {0}", grouped(MAX_EXPONENT.unsigned_abs()))),
            ("capacity of a channel", format!("1 to {}", grouped(u32::MAX.into()))),
        ] {
            let row = limits.split_once(&format!("| {what}")).unwrap_or_else(|| panic!("no row {what:?}")).1;
            let cell = row.split('|').nth(1).unwrap_or_default().trim();
            assert_eq!(cell, limit, "docs/language/syntax.md, *Limits*: {what}");
        }
    }
}
