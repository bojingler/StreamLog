//! The static semantics of specification §2: term typing, query checking, pure goal typing
//! and process typing, with groundness modes and linear write capabilities.
//!
//! The judgments are implemented once and used twice: on source clauses, with moded
//! contexts and obligations, and on the processes of running tasks (§4.1), where every
//! variable has mode `ᵘ` and "ground" therefore means variable-free.
//!
//! The linear context `Π` is *inferred*: `proc` returns the capabilities the process
//! consumes. This is equivalent to the declarative rules, because a process must use
//! every capability of its `Π` exactly once on every path ((end) requires `Π = ∅`), so
//! the only `Π` under which it is typable is the set of capabilities it uses.
//!
//! **Instances** (§1.9, §2.7). The rules ask that *some* instance type each constant,
//! constructor, set value, literal and call. A *unit* (one clause, or the initial process)
//! is checked with unknowns for every choice the rules leave open, which unification
//! solves ([`streamlog_core::Infer`]). At the end of a unit the integer literals still open
//! are read at `int`, and every occurrence of a term with several types, and every call,
//! must have a determined type: otherwise the unit has an open instance and is rejected.
//! The types written in a clause may mention the parameters of its signature, which are
//! types of their own there. The validator of the reference machine types the states of a
//! run, which have closed types; there any instance will do, as in §2.2 to §2.5.

use crate::eligible::gpu_eligible;
use std::cell::{Cell, RefCell};
use std::collections::{BTreeMap, BTreeSet};
use streamlog_core::notation::{self, Arith, Cmp};
use streamlog_core::{
    Action, Actual, AllKind, Cap, Clash, DataDecl, Ends, Goal, Infer, Mode, Name, ParamTy, Parts, Proc,
    Program, Query, Symbol, Term, Ty, Var, builtin, is_builtin_symbol,
};

/// `Γ`: value variables with their type and groundness mode (`true` is `ᵍ`).
pub type Gamma = BTreeMap<Var, (Ty, bool)>;
/// `Δ`: names with their type, `ch(τ)` or `fut(τ)`.
pub type Delta = BTreeMap<Name, Ty>;
/// A linear context `Π`: each write capability with the payload type `τ` of its `prom(τ)`.
pub type Caps = BTreeMap<Cap, Ty>;
/// `O`: the output variables that must be ground when the body finishes.
pub type Obligations = BTreeSet<Var>;

pub type TResult<T> = Result<T, String>;

/// An instance substitution: each type parameter of a declaration with its type (§1.9).
pub type Sigma = Vec<((Symbol, bool), Ty)>;

/// A call of a declared predicate or procedure in a unit, at the instance that type
/// checking found for it: what the rule on recursive groups of §1.9 is applied to.
#[derive(Clone, Debug)]
pub struct CallInstance {
    pub callee: Symbol,
    pub sigma: Sigma,
}

/// A term or a call whose type §2.7 requires to be determined.
struct Occurrence {
    what: String,
    ty: Ty,
    /// A term, which an ascription can fix, rather than a call.
    term: bool,
}

/// The unknowns of the unit being checked, and what is to be determined at its end.
struct Unit<'a> {
    inf: Infer<'a>,
    /// Source checking records occurrences and calls; the validator does not.
    record: bool,
    occurrences: Vec<Occurrence>,
    calls: Vec<CallInstance>,
    /// The expressions of operator notation met, by occurrence, with their type `ν`.
    exprs: Vec<(u32, Ty)>,
    /// The conditions written with notation met, with the context before each.
    conds: Vec<(usize, Gamma)>,
}

/// What checking a program as written with operator notation finds for its elaboration
/// (`crate::elaborate`): the type of every expression, `int` or `rat`, by occurrence, and
/// the context before every condition, by its index in [`Program::conds`].
#[derive(Clone, Default, Debug)]
pub struct Notes {
    pub exprs: BTreeMap<u32, Ty>,
    pub conds: BTreeMap<usize, Gamma>,
}

pub struct Checker<'a> {
    pub prog: &'a Program,
    unit: RefCell<Unit<'a>>,
    /// What the units checked so far found for the elaboration of operator notation.
    pub notes: RefCell<Notes>,
    /// Whether the program is checked as written with operator notation, before its
    /// elaboration: GPU eligibility is then judged on the expansion, where the generated
    /// predicates exist.
    pub notation: bool,
    /// The output parameters of the clause being checked that stand for patterns of its
    /// head as written, with the patterns (docs/syntax.md, *Patterns*): an output that is
    /// not ground at the end is reported as its pattern.
    pub patterns: RefCell<BTreeMap<Var, Term>>,
    /// The number of nodes of the unit visited so far, in the order of
    /// `streamlog_core::Sources::spans`.
    node: Cell<usize>,
    /// The node whose check failed, if the failure belongs to one.
    at: Cell<Option<usize>>,
}

fn show(t: &Term) -> String {
    match t {
        // The anonymous variable, as the program spells it (docs/syntax.md).
        Term::Var(v) if v.base.as_str() == streamlog_core::ANONYMOUS => streamlog_core::ANONYMOUS.to_string(),
        _ => t.to_string(),
    }
}

/// Why a literal cannot have a type parameter's type, if the type is one (§1.9).
fn param_note(ty: &Ty) -> &'static str {
    if matches!(ty, Ty::Param(..)) {
        ": inside its clause a type parameter is a type of its own, equal to itself only (§1.9)"
    } else {
        ""
    }
}

/// How to repair an unrestricted parameter where a name-free type is needed (§1.9).
pub fn mark_note(ty: &Ty) -> String {
    match ty {
        Ty::Param(a, false) => format!(
            "; if the code only compares, collects or passes on values of {ty}, mark the parameter `{}` in the signature, since the mark propagates",
            Ty::Param(a.clone(), true)
        ),
        _ => String::new(),
    }
}

/// `gr_Γ(t)`: every variable of `t` is `ᵍ` in `Γ`.
pub fn ground(g: &Gamma, t: &Term) -> bool {
    t.all_vars(|x| g.get(x).is_some_and(|(_, gr)| *gr))
}

/// `Γ ⊕ g(t̄)`: marks every variable of `t̄` as ground.
pub fn mark_ground<'t>(g: &Gamma, ts: impl IntoIterator<Item = &'t Term>) -> Gamma {
    let mut out = g.clone();
    for t in ts {
        for x in t.vars() {
            if let Some(entry) = out.get_mut(&x) {
                entry.1 = true;
            }
        }
    }
    out
}

/// `Γ ⊕ [t₁ = t₂]`: both sides become ground if one of them is; otherwise `Γ`. The
/// analysis is conservative and tracks no aliasing (§2.1).
pub fn mark_unify(g: &Gamma, t1: &Term, t2: &Term) -> Gamma {
    if ground(g, t1) || ground(g, t2) { mark_ground(g, [t1, t2]) } else { g.clone() }
}

fn disjoint_union(mut a: Caps, b: Caps, what: &str) -> TResult<Caps> {
    for (cap, ty) in b {
        if a.insert(cap.clone(), ty).is_some() {
            return Err(format!(
                "the write capability `{}` is used more than once {what}: a promise is kept exactly once (`Π` is linear and has no contraction, §2.1)",
                cap_name(&cap)
            ));
        }
    }
    Ok(a)
}

pub fn cap_name(c: &Cap) -> String {
    match c {
        Cap::Fut(n) => format!("{n}!"),
        Cap::Var(y) => y.to_string(),
    }
}

/// The type parameters of a signature, in order of first occurrence (§1.9: they are not
/// listed; they are those that occur in it).
pub fn sig_params<'t>(tys: impl IntoIterator<Item = &'t Ty>) -> Vec<(Symbol, bool)> {
    let mut out = Vec::new();
    for t in tys {
        t.params_into(&mut out);
    }
    out
}

fn param_tys(sig: &[ParamTy]) -> impl Iterator<Item = &Ty> {
    sig.iter().map(|p| match p {
        ParamTy::Val(_, t) | ParamTy::Prom(t) => t,
    })
}

impl<'a> Checker<'a> {
    pub fn new(prog: &'a Program) -> Checker<'a> {
        Checker {
            prog,
            unit: RefCell::new(Unit::new(&prog.datas, false)),
            notes: RefCell::new(Notes::default()),
            notation: false,
            patterns: RefCell::new(BTreeMap::new()),
            node: Cell::new(0),
            at: Cell::new(None),
        }
    }

    /// Starts a unit: new unknowns, nothing recorded, no node visited.
    fn begin(&self, record: bool) {
        *self.unit.borrow_mut() = Unit::new(&self.prog.datas, record);
        self.node.set(0);
        self.at.set(None);
    }

    /// The node of the last unit whose check failed, counted in the order of
    /// `streamlog_core::Sources::spans`, if the failure belongs to one node.
    pub fn failed_at(&self) -> Option<usize> {
        self.at.get()
    }

    /// Visits the next node: a failure from here on belongs to it.
    fn enter(&self) -> usize {
        let n = self.node.get();
        self.node.set(n + 1);
        self.at.set(Some(n));
        n
    }

    /// A check made after the nodes below `node` were visited belongs to `node` again.
    fn after<T>(&self, node: usize, r: TResult<T>) -> TResult<T> {
        if r.is_err() {
            self.at.set(Some(node));
        }
        r
    }

    fn with<R>(&self, f: impl FnOnce(&mut Unit<'a>) -> R) -> R {
        f(&mut self.unit.borrow_mut())
    }

    fn fresh(&self, name_free: bool, numeric: bool) -> Ty {
        self.with(|u| u.inf.fresh(name_free, numeric))
    }

    fn resolve(&self, t: &Ty) -> Ty {
        self.with(|u| u.inf.resolve(t))
    }

    fn shallow(&self, t: &Ty) -> Ty {
        self.with(|u| u.inf.shallow(t))
    }

    /// The term has type `found`, and must have type `expected`.
    fn expect(&self, found: &Ty, expected: &Ty, t: &Term) -> TResult<()> {
        let r = self.with(|u| u.inf.unify(found, expected));
        r.map_err(|clash| self.clash(clash, t, found, expected))
    }

    fn clash(&self, clash: Clash, t: &Term, found: &Ty, expected: &Ty) -> String {
        match clash {
            Clash::NotNameFree(ty) => format!(
                "`{}` has type {ty}, which is not name-free, where a name-free type is required: channels, futures and unrestricted type parameters are not (§1.2, §1.9){}",
                show(t),
                mark_note(&ty)
            ),
            Clash::NotNumeric(ty) => format!(
                "`{}` holds an integer literal, which has the type int or rat and not {ty} (lit){}",
                show(t),
                param_note(&ty)
            ),
            Clash::Mismatch(..) => {
                let (found, expected) = (self.resolve(found), self.resolve(expected));
                // v0.13: `ch`, `snd` and `rcv` are three types, with no subtyping between them.
                let ends = match (&found, &expected) {
                    (Ty::Ch(Ends::Both, a), Ty::Ch(Ends::Send | Ends::Recv, b)) if a == b => {
                        let mark = if matches!(expected, Ty::Ch(Ends::Send, _)) { "⁺" } else { "⁻" };
                        format!(
                            "; there is no subtyping between channel types: write the end, `{}{mark}` (§2.2)",
                            show(t)
                        )
                    }
                    _ => String::new(),
                };
                format!("`{}` has type {found}, expected {expected}{ends}", show(t))
            }
        }
    }

    /// `what` is written out only if the unit records: a value of a run can be long.
    fn note(&self, what: impl FnOnce() -> String, ty: Ty, term: bool) {
        self.with(|u| {
            if u.record {
                u.occurrences.push(Occurrence { what: what(), ty, term });
            }
        });
    }

    // -- §2.2 term typing ---------------------------------------------------------------

    /// `Γ;Δ ⊢ t : τ`, as a judgment of its own: for a value of a run or a table row, where
    /// any instance will do.
    pub fn check(&self, g: &Gamma, d: &Delta, t: &Term, ty: &Ty) -> TResult<()> {
        self.begin(false);
        self.term(g, d, t, ty)
    }

    /// The type of a term, with unknowns for what the term leaves open.
    fn infer(&self, g: &Gamma, d: &Delta, t: &Term) -> TResult<Ty> {
        let ty = self.fresh(false, false);
        self.term(g, d, t, &ty)?;
        Ok(ty)
    }

    /// `Γ;Δ ⊢ t : τ` inside the current unit. The validator of the reference machine types
    /// the values of a run, which may be deeper than the thread's stack: term typing keeps
    /// its obligations on a stack in the heap, in the order a recursive reading of §2.2
    /// meets them. Such a value may also hold one part many times: at one type, a part is
    /// typed once (`Parts`).
    fn term(&self, g: &Gamma, d: &Delta, t: &Term, ty: &Ty) -> TResult<()> {
        let empty = Gamma::new();
        let mut parts: Parts<(Ty, bool)> = Parts::default();
        let mut stack: Vec<(&Term, Ty, bool)> = vec![(t, ty.clone(), false)];
        while let Some((t, ty, in_set)) = stack.pop() {
            let g = if in_set { &empty } else { g };
            if !t.subterms().is_empty() && !parts.enter_with(t, || (ty.clone(), in_set)) {
                continue;
            }
            match t {
                Term::Var(x) => match g.get(x) {
                    Some((xt, _)) => self.expect(xt, &ty, t)?,
                    None => return Err(format!("`{x}` is not a value variable in scope (var)")),
                },
                Term::Int(_) => {
                    let r = self.with(|u| u.inf.require_numeric(&ty));
                    if let Err(clash) = r {
                        return Err(self.clash(clash, t, &ty, &ty));
                    }
                }
                Term::Rat(_) => self.expect(&Ty::Rat, &ty, t)?,
                Term::Str(_) => self.expect(&Ty::Str, &ty, t)?,
                Term::Name(n) => match d.get(n) {
                    Some(nt) => self.expect(nt, &ty, t)?,
                    None => return Err(format!("the name `{n}` is not typed by `Δ` (chan/fut)")),
                },
                // (snd) and (rcv), v0.13: an end of a channel `c ∉ Ext` has the end type of
                // its channel's message type.
                Term::End(n, pole) => match (n, d.get(n)) {
                    (Name::Ext(_), _) => {
                        return Err(format!("`{}`: a channel of `Ext` has no ends (snd, rcv)", show(t)));
                    }
                    (_, Some(Ty::Ch(Ends::Both, msg))) => {
                        self.expect(&Ty::Ch(pole.ends(), msg.clone()), &ty, t)?
                    }
                    (_, Some(other)) => {
                        return Err(format!(
                            "`{}`: `{n}` has the type {other}, not a channel (snd, rcv)",
                            show(t)
                        ));
                    }
                    (_, None) => return Err(format!("the name `{n}` is not typed by `Δ` (snd, rcv)")),
                },
                Term::Ctor(..) if notation::expr(t).is_some() => self.expression(g, d, t, &ty)?,
                Term::Ctor(c, args) => {
                    let Some((decl, _, tys)) = self.prog.ctor(&c.name) else {
                        return Err(format!(
                            "`{}` is not a declared constant or constructor (const/con)",
                            c.name
                        ));
                    };
                    if tys.len() != args.len() {
                        return Err(format!(
                            "`{}` takes {} argument(s), {} given (con)",
                            c.name,
                            tys.len(),
                            args.len()
                        ));
                    }
                    let sigma = self.instance_of_data(decl, &ty, t)?;
                    stack.extend(
                        args.iter().zip(tys).rev().map(|(a, aty)| (a, aty.instantiate(&sigma), in_set)),
                    );
                }
                Term::Set(elems) => {
                    if !t.is_name_free_value() {
                        return Err(format!("the set value {} contains a name or a variable (set)", show(t)));
                    }
                    let elem = match self.shallow(&ty) {
                        Ty::Set(e) => *e,
                        _ => {
                            let e = self.fresh(true, false);
                            self.expect(&Ty::set(e.clone()), &ty, t)?;
                            e
                        }
                    };
                    let r = self.with(|u| u.inf.require_name_free(&elem));
                    if let Err(Clash::NotNameFree(et)) = r {
                        return Err(format!(
                            "the set value {} would have elements of type {et}, which is not name-free (set)",
                            show(t)
                        ));
                    }
                    self.note(|| show(t), Ty::set(elem.clone()), true);
                    stack.extend(elems.iter().rev().map(|e| (e, elem.clone(), true)));
                }
                Term::Asc(b) => {
                    self.expect(&b.1, &ty, t)?;
                    stack.push((&b.0, b.1.clone(), in_set));
                }
                Term::Tup(_) => {
                    return Err("`tup` is internal to search and is not a term of the language".into());
                }
            }
        }
        Ok(())
    }

    /// An expression of operator notation (`streamlog_core::notation`), typed like the
    /// built-in it stands for at an instance, `+ν × +ν × −ν`, with `ν` `int` or `rat`: `/` at
    /// `rat` only, `div` and `mod` at `int` only. Integer literals are read at `int` where
    /// they can be (§2.7), and only then is `ν` known. The operands must be ground where the
    /// calls of the expression stand, which is before the atom or the action that contains
    /// it. Expressions are nested no deeper than the parsers allow, so this recursion is
    /// bounded.
    fn expression(&self, g: &Gamma, d: &Delta, e: &Term, ty: &Ty) -> TResult<()> {
        let Some((op, id, args)) = notation::expr(e) else {
            return Err(format!("`{}` is not an expression", show(e)));
        };
        let nu = match op {
            Arith::Div => Ty::Rat,
            Arith::IntDiv | Arith::Mod => Ty::Int,
            _ => self.fresh(false, true),
        };
        for a in args {
            let at = self.infer(g, d, a)?;
            if self.with(|u| u.inf.unify(&at, &nu)).is_err() {
                return Err(self.operand_clash(op, e, a, &at, &nu));
            }
        }
        self.expect(&nu, ty, e)?;
        if let Some(x) = e.vars().into_iter().find(|x| !g.get(x).is_some_and(|(_, gr)| *gr)) {
            return Err(format!(
                "the expression `{}` needs its operands ground where its calls stand, before the atom or action that contains it, and `{x}` is not known to be ground there (query)",
                show(e)
            ));
        }
        self.with(|u| {
            if u.record {
                u.exprs.push((id, nu.clone()));
            }
        });
        Ok(())
    }

    /// Why an operand does not fit its operator, in the terms of the source.
    fn operand_clash(&self, op: Arith, e: &Term, a: &Term, at: &Ty, nu: &Ty) -> String {
        let (at, nu) = (self.resolve(at), self.resolve(nu));
        let (e, a) = (show(e), show(a));
        match (op, &at, &nu) {
            (Arith::Div, Ty::Int, _) => format!(
                "in `{e}`, `/` divides rationals, and `{a}` has type int: divide integers with `div`, or convert with `rat::of_int(n, r)` first (operators)"
            ),
            (Arith::IntDiv | Arith::Mod, Ty::Rat, _) => format!(
                "in `{e}`, `{}` works on int, and `{a}` has type rat: divide rationals with `/` (operators)",
                op.spelling()
            ),
            (_, Ty::Int, Ty::Rat) | (_, Ty::Rat, Ty::Int) => format!(
                "`{e}` mixes int and rat: `{a}` has type {at} where {nu} is needed; convert an int `n` to a rat `r` with `rat::of_int(n, r)` first (operators)"
            ),
            _ => format!(
                "`{e}` is arithmetic on int or rat, and `{a}` has type {at} (operators){}",
                param_note(&at)
            ),
        }
    }

    /// The instance substitution at which a constant or constructor of `decl` is typed when
    /// it must have type `expected` (const, con).
    fn instance_of_data(&self, decl: &DataDecl, expected: &Ty, t: &Term) -> TResult<Sigma> {
        if decl.params.is_empty() {
            self.expect(&Ty::Data(decl.name.clone(), Vec::new()), expected, t)?;
            return Ok(Vec::new());
        }
        let sigma = match self.shallow(expected) {
            Ty::Data(e, args) if e == decl.name && args.len() == decl.params.len() => decl.sigma(&args),
            _ => {
                let sigma = self.with(|u| u.inf.fresh_instance(&decl.params));
                let own = Ty::Data(decl.name.clone(), sigma.iter().map(|(_, t)| t.clone()).collect());
                self.expect(&own, expected, t)?;
                sigma
            }
        };
        if self.with(|u| u.record) {
            let own = Ty::Data(decl.name.clone(), sigma.iter().map(|(_, t)| t.clone()).collect());
            let what = match t {
                Term::Ctor(c, args) if !args.is_empty() => format!("{}(…)", c.name),
                _ => show(t),
            };
            self.note(|| what, own, true);
        }
        Ok(sigma)
    }

    /// The type of a channel or future position.
    fn position(&self, g: &Gamma, d: &Delta, k: &Term, rule: &str) -> TResult<Ty> {
        let ty = self.infer(g, d, k)?;
        if !ground(g, k) {
            return Err(format!("the position `{}` is not known to be ground ({rule})", show(k)));
        }
        Ok(self.shallow(&ty))
    }

    /// Types both sides of an equation at one common type.
    fn equation(&self, g: &Gamma, d: &Delta, t1: &Term, t2: &Term) -> TResult<()> {
        let a = self.infer(g, d, t1)?;
        let b = self.infer(g, d, t2)?;
        let r = self.with(|u| u.inf.unify(&a, &b));
        r.map_err(|clash| match clash {
            Clash::NotNumeric(ty) => format!(
                "the two sides of `{} = {}` have different types: an integer literal has the type int or rat and not {ty} (lit, unify){}",
                show(t1),
                show(t2),
                param_note(&ty)
            ),
            _ => format!(
                "the two sides of `{} = {}` have different types, {} and {} (unify)",
                show(t1),
                show(t2),
                self.resolve(&a),
                self.resolve(&b)
            ),
        })
    }

    // -- §2.3 query checking ------------------------------------------------------------

    /// The instance of the signature of a pure predicate at a call, as moded parameter
    /// types, with unknowns for its parameters; and whether a failure to type an argument
    /// means that the call has no instance.
    fn pred_instance(&self, q: &Query) -> TResult<(Vec<(Mode, Ty)>, bool)> {
        if is_builtin_symbol(q.pred.as_str()) {
            let Some(b) = builtin(q.pred.as_str()) else {
                return Err(format!(
                    "`{}` is in a reserved namespace and is not a built-in: the table of §1.8 has no such name, and nothing can be declared there (§1.1; query)",
                    q.pred
                ));
            };
            if b.arity() != q.args.len() {
                return Err(format!(
                    "`{}` takes {} argument(s), {} given (query)",
                    q.pred,
                    b.arity(),
                    q.args.len()
                ));
            }
            let alpha = self.fresh(true, false);
            if b.is_generic() {
                self.note(|| format!("{}(…)", b.name), alpha.clone(), false);
            }
            return Ok((b.instance(&alpha), b.is_generic()));
        }
        let Some(sig) = self.prog.preds.get(&q.pred) else {
            return Err(format!("`{}` is not a declared pure predicate (query)", q.pred));
        };
        if sig.params.len() != q.args.len() {
            return Err(format!(
                "`{}` takes {} argument(s), {} given (query)",
                q.pred,
                sig.params.len(),
                q.args.len()
            ));
        }
        let sigma = self.call_instance(&q.pred, &sig_params(sig.params.iter().map(|(_, t)| t)));
        let generic = !sigma.is_empty();
        Ok((sig.params.iter().map(|(m, t)| (*m, t.instantiate(&sigma))).collect(), generic))
    }

    /// A fresh instance of a callee's parameters, recorded for §2.7 and the group rule.
    fn call_instance(&self, callee: &Symbol, params: &[(Symbol, bool)]) -> Sigma {
        if params.is_empty() {
            return Vec::new();
        }
        let sigma = self.with(|u| u.inf.fresh_instance(params));
        self.with(|u| {
            if u.record {
                for (_, ty) in &sigma {
                    u.occurrences.push(Occurrence {
                        what: format!("{callee}(…)"),
                        ty: ty.clone(),
                        term: false,
                    });
                }
                u.calls.push(CallInstance { callee: callee.clone(), sigma: sigma.clone() });
            }
        });
        sigma
    }

    /// `Γ;Δ ⊢q p(ū) ⇒ Γ₁`: checks the arguments and the input modes, and returns the
    /// context that holds if the query succeeds.
    pub fn query(&self, g: &Gamma, d: &Delta, q: &Query) -> TResult<Gamma> {
        if let Some(k) = notation::cond_index(q) {
            return self.condition(g, d, k, "once");
        }
        if let (Some(c), [a, b]) = (Cmp::of(q.pred.as_str()), q.args.as_slice()) {
            self.comparison(g, d, c, a, b)?;
            return Ok(g.clone());
        }
        let (sig, generic) = self.pred_instance(q)?;
        let mut outs = Vec::new();
        for (u, (mode, ty)) in q.args.iter().zip(&sig) {
            if let Err(why) = self.term(g, d, u, ty) {
                return Err(if generic {
                    format!("`{}` has no instance at these arguments: {why} (query, §1.8, §1.9)", q.pred)
                } else {
                    why
                });
            }
            match mode {
                Mode::In if !ground(g, u) => {
                    return Err(format!(
                        "the input argument `{}` of `{}` is not known to be ground (query)",
                        show(u),
                        q.pred
                    ));
                }
                Mode::In => {}
                Mode::Out => outs.push(u),
            }
        }
        Ok(mark_ground(g, outs))
    }

    /// The query of an `if`, a `once` or an all form (`form`): a condition written with
    /// notation is checked as the sequence of its atoms.
    fn form_query(&self, g: &Gamma, d: &Delta, q: &Query, form: &str) -> TResult<Gamma> {
        match notation::cond_index(q) {
            Some(k) => self.condition(g, d, k, form),
            None => self.query(g, d, q),
        }
    }

    /// A comparison of the notation, `a < b` and the others: the test `ord::…` of §1.8 at an
    /// instance, both operands of one name-free type and ground.
    fn comparison(&self, g: &Gamma, d: &Delta, c: Cmp, a: &Term, b: &Term) -> TResult<()> {
        let text = format!("{} {} {}", show(a), c.spelling(), show(b));
        let Some(test) = builtin(c.builtin().0) else {
            return Err(format!("`{}` is not a built-in (query)", c.builtin().0));
        };
        let alpha = self.fresh(true, false);
        self.note(|| text.clone(), alpha.clone(), false);
        for (x, (_, ty)) in [a, b].into_iter().zip(test.instance(&alpha)) {
            self.term(g, d, x, &ty).map_err(|why| format!("in the comparison `{text}`: {why}"))?;
        }
        for (x, other) in [(a, b), (b, a)] {
            if !ground(g, x) {
                let hint = if c == Cmp::Eq {
                    format!("; to bind it, write the equation `{} = {}`", show(x), show(other))
                } else {
                    String::new()
                };
                return Err(format!(
                    "the operand `{}` of `{text}` is not known to be ground: a comparison tests two values and binds nothing{hint} (query)",
                    show(x)
                ));
            }
        }
        Ok(())
    }

    /// A condition, or the query of `once` or of an all form, written as a sequence of
    /// atoms: calls, comparisons and equations, checked in order. Like every query it must
    /// leave ground every variable it binds, because the elaboration makes it a call of a
    /// generated predicate whose `−` parameters are those variables (§2.4).
    fn condition(&self, g: &Gamma, d: &Delta, k: usize, form: &str) -> TResult<Gamma> {
        let Some(goal) = self.prog.conds.get(k) else {
            return Err(format!("the condition {k} is missing from the program"));
        };
        self.with(|u| {
            if u.record {
                u.conds.push((k, g.clone()));
            }
        });
        let mut cur = g.clone();
        let mut equations = Vec::new();
        let mut at = goal;
        loop {
            match at {
                Goal::True => break,
                Goal::Call(q, rest) => {
                    cur = self.query(&cur, d, q)?;
                    at = rest;
                }
                Goal::Unify(a, b, rest) => {
                    self.equation(&cur, d, a, b)?;
                    cur = mark_unify(&cur, a, b);
                    equations.push((a, b));
                    at = rest;
                }
                Goal::Exists(_, _, rest) => at = rest,
                // A condition is written as atoms (calls, comparisons, equations) only.
                Goal::Not(..) | Goal::Agg(..) => {
                    return Err(format!(
                        "a negated call or an aggregate is a goal of a pure clause, not an atom of a condition; give the {form} a predicate of its own"
                    ));
                }
            }
        }
        let mut unbound: Vec<Var> = Vec::new();
        for (a, b) in &equations {
            for x in a.vars().into_iter().chain(b.vars()) {
                if !cur.get(&x).is_some_and(|(_, gr)| *gr) && !unbound.contains(&x) {
                    unbound.push(x);
                }
            }
        }
        if let Some(x) = unbound.first() {
            let (a, b) =
                equations.iter().find(|(a, b)| a.vars().contains(x) || b.vars().contains(x)).unwrap();
            let names: Vec<String> = unbound.iter().map(|x| format!("`{x}`")).collect();
            let bound = match names.as_slice() {
                [one] => format!("binds {one} to no value"),
                [one, two] => format!("binds neither {one} nor {two} to a value"),
                _ => format!("binds none of {} to a value", names.join(", ")),
            };
            let (what, of, before) = match form {
                "if" => ("the condition", "", "the `if`"),
                "all" => ("the query", " of the all form", "the all form"),
                _ => ("the query", " of `once`", "the `once`"),
            };
            return Err(format!(
                "{what} `{}`{of} {bound}; a condition, like every query, leaves the variables it binds ground; to link two unbound variables, write `{} = {}` as an action before {before} (query)",
                streamlog_core::atoms_to_string(goal),
                show(a),
                show(b)
            ));
        }
        Ok(cur)
    }

    // -- §2.4 pure goal typing ----------------------------------------------------------

    /// `O;Γ;Δ ⊢ₚ G`.
    pub fn goal(&self, o: &Obligations, g: &Gamma, d: &Delta, goal: &Goal) -> TResult<()> {
        self.enter();
        match goal {
            Goal::True => self.end(o, g, "p-end"),
            Goal::Unify(t1, t2, rest) => {
                self.equation(g, d, t1, t2)?;
                self.goal(o, &mark_unify(g, t1, t2), d, rest)
            }
            Goal::Call(q, rest) => {
                let g1 = self.query(g, d, q)?;
                self.goal(o, &g1, d, rest)
            }
            Goal::Exists(x, ty, rest) => {
                if g.contains_key(x) {
                    return Err(format!("the binder `∃{x}` is not fresh for `Γ` (p-exists)"));
                }
                let mut g1 = g.clone();
                g1.insert(x.clone(), (ty.clone(), false));
                let mut o1 = o.clone();
                // Local variables must be grounded: the new variable becomes an obligation.
                o1.insert(x.clone());
                self.goal(&o1, &g1, d, rest)
            }
            Goal::Not(q, rest) => {
                // (p-not): the call is checked as a query, every argument is ground, and the
                // continuation is typed under `Γ`: a negated call binds nothing.
                let text = streamlog_core::Printer::new(streamlog_core::Style::Unicode).not(q);
                self.query(g, d, q).map_err(|why| format!("in the negated call `{text}`: {why}"))?;
                if let Some(u) = q.args.iter().find(|u| !ground(g, u)) {
                    let shown = show(u);
                    // "No fact with any value there" is what `_` is meant to say.
                    let help = if shown == streamlog_core::ANONYMOUS {
                        "; to say that there is no answer for any value, define a predicate without this parameter and negate that"
                    } else {
                        ""
                    };
                    return Err(format!(
                        "the argument `{shown}` of the negated call `{text}` is not known to be ground: a negated call binds nothing and asks a closed question, so every argument is bound before it (p-not){help}"
                    ));
                }
                self.goal(o, g, d, rest)
            }
            Goal::Agg(a, rest) => {
                // (p-agg): the atom under `Γ` and the tuple, unground; the group ground; the
                // destination at the result type, ground afterwards.
                let text = streamlog_core::Printer::new(streamlog_core::Style::Unicode).aggregate(a);
                for (z, _) in &a.tuple {
                    if g.contains_key(z) {
                        return Err(format!(
                            "the tuple variable `{z}` of `{text}` is not fresh for `Γ` (p-agg)"
                        ));
                    }
                }
                let mut gz = g.clone();
                for (z, ty) in &a.tuple {
                    gz.insert(z.clone(), (ty.clone(), false));
                }
                let g1 =
                    self.query(&gz, d, &a.atom).map_err(|why| format!("in the aggregate `{text}`: {why}"))?;
                // Every answer of the atom must give each tuple variable a value, or the set
                // aggregated over is not that of the answers (spec/ERRATA.md, E2).
                if let Some((z, _)) = a.tuple.iter().find(|(z, _)| !matches!(g1.get(z), Some((_, true)))) {
                    return Err(format!(
                        "the tuple variable `{z}` of `{text}` is not bound by the atom: a tuple variable stands at an output position of the atom, so that each answer gives it a value (p-agg)"
                    ));
                }
                if let Some(x) = a.group().into_iter().find(|x| !matches!(g.get(x), Some((_, true)))) {
                    return Err(format!(
                        "`{x}` is in the group of the aggregate `{text}` and is not known to be ground: an aggregate is evaluated for the group the clause has reached and does not enumerate the groups (p-agg)"
                    ));
                }
                let res = self.agg_result(a, &text)?;
                self.term(g, d, &a.dest, &res)
                    .map_err(|why| format!("the destination of `{text}`: {why}"))?;
                let mut g1 = g.clone();
                for x in a.dest.vars() {
                    if let Some(entry) = g1.get_mut(&x) {
                        entry.1 = true;
                    }
                }
                self.goal(o, &g1, d, rest)
            }
        }
    }

    /// `res(agg, τ̄)` (§2.4): `int` for `count`; for `sum` the aggregated type if it is `int`
    /// or `rat`; for `min` and `max` the aggregated type if it is name-free.
    fn agg_result(&self, a: &streamlog_core::Aggregate, text: &str) -> TResult<Ty> {
        use streamlog_core::AggKind;
        let first = a.tuple.first().map(|(_, ty)| ty.clone());
        match (a.kind, first) {
            (AggKind::Count, _) => Ok(Ty::Int),
            (AggKind::Sum, Some(ty @ (Ty::Int | Ty::Rat))) => Ok(ty),
            (AggKind::Sum, Some(ty)) => Err(format!(
                "`sum` adds numbers: the aggregated variable of `{text}` has the type `{}`, not `int` or `rat` (p-agg)",
                streamlog_core::Printer::new(streamlog_core::Style::Unicode).ty(&ty)
            )),
            (AggKind::Min | AggKind::Max, Some(ty)) if self.name_free(&ty) => Ok(ty),
            (AggKind::Min | AggKind::Max, Some(ty)) => Err(format!(
                "`{}` selects by the canonical order, which is defined on name-free types: the aggregated variable of `{text}` has the type `{}` (p-agg)",
                a.kind.word(),
                streamlog_core::Printer::new(streamlog_core::Style::Unicode).ty(&ty)
            )),
            (_, None) => Err(format!("`{}` needs an aggregated variable: `{text}` (p-agg)", a.kind.word())),
        }
    }

    /// Whether a type of a clause is name-free (§1.2, §1.9): no `ch` or `fut` in it, only
    /// declarations whose instances at name-free arguments are name-free, and type
    /// parameters only if they are marked `⋄`.
    fn name_free(&self, ty: &Ty) -> bool {
        let decls = streamlog_core::name_free_decls(&self.prog.datas);
        !ty.any(&mut |t| match t {
            Ty::Ch(..) | Ty::Fut(_) => true,
            Ty::Param(_, nf) => !nf,
            Ty::Data(d, _) => !decls.contains(d),
            _ => false,
        })
    }

    fn end(&self, o: &Obligations, g: &Gamma, rule: &str) -> TResult<()> {
        for x in o {
            match g.get(x) {
                Some((_, true)) => {}
                Some((_, false)) => {
                    if let Some(pattern) = self.patterns.borrow().get(x) {
                        let open: Vec<String> = pattern
                            .vars()
                            .into_iter()
                            .filter(|v| !matches!(g.get(v), Some((_, true))))
                            .map(|v| format!("`{v}`"))
                            .collect();
                        let mut p = streamlog_core::Printer::new(streamlog_core::Style::Unicode);
                        p.lists = true;
                        return Err(format!(
                            "the output pattern `{}` leaves {} unbound: an output must be ground when the body finishes ({rule})",
                            p.term(pattern),
                            open.join(", ")
                        ));
                    }
                    return Err(format!(
                        "`{x}` must be ground when the body finishes and is not known to be ({rule})"
                    ));
                }
                None => return Err(format!("the obligation `{x}` is not in scope: `O ⊆ dom Γ` (§2.1)")),
            }
        }
        Ok(())
    }

    // -- §2.5 process typing ------------------------------------------------------------

    fn cap_ty(&self, d: &Delta, pv: &BTreeMap<Var, Ty>, w: &Cap, rule: &str) -> TResult<Ty> {
        match w {
            Cap::Fut(n) => match d.get(n) {
                Some(Ty::Fut(ty)) => Ok((**ty).clone()),
                Some(other) => Err(format!("`{n}!`: `{n}` has type {other}, not a future ({rule})")),
                None => Err(format!("`{n}!`: the future `{n}` is not typed by `Δ` ({rule})")),
            },
            Cap::Var(y) => pv.get(y).cloned().ok_or_else(|| {
                format!("`{y}` is not a write capability: it is not a promise variable of `Π` ({rule})")
            }),
        }
    }

    fn fresh_var(&self, g: &Gamma, pv: &BTreeMap<Var, Ty>, x: &Var, rule: &str) -> TResult<()> {
        if g.contains_key(x) || pv.contains_key(x) {
            return Err(format!("the binder `{x}` is not fresh for `dom Γ ∪ pv(Π)` ({rule})"));
        }
        Ok(())
    }

    /// The message type `μ = τ ; prom(σ̄)` of the channel position of a receive, which takes
    /// `ch(μ)` or `rcv(μ)` (recv, on): the value type and the capability types, one for each
    /// of the `n` binders of the received capabilities.
    fn receive_end(&self, g: &Gamma, d: &Delta, k: &Term, n: usize, rule: &str) -> TResult<(Ty, Vec<Ty>)> {
        let (value, caps) = match self.position(g, d, k, rule)? {
            Ty::Ch(Ends::Both | Ends::Recv, msg) if !msg.is_empty() => (msg[0].clone(), msg[1..].to_vec()),
            ty @ Ty::Ch(Ends::Send, _) => {
                return Err(format!(
                    "`{}` is a send end, of the type {}; a receive takes `ch(μ)` or `rcv(μ)` ({rule})",
                    show(k),
                    self.resolve(&ty)
                ));
            }
            _ => return Err(format!("`{}` is not a channel ({rule})", show(k))),
        };
        if n != caps.len() {
            return Err(format!(
                "the messages of `{}` carry {} capabilit{}, and the receive binds {n} ({rule})",
                show(k),
                caps.len(),
                if caps.len() == 1 { "y" } else { "ies" },
            ));
        }
        Ok((value, caps))
    }

    /// The binders of the received message, `x ; y₁, …, yₙ`, added to `Γ` and to the
    /// promise variables (recv, on): `x : τᵍ` and `yᵢ : prom(σᵢ)`, each fresh.
    fn receive_binders(
        &self,
        g: &Gamma,
        pv: &BTreeMap<Var, Ty>,
        x: &Var,
        ys: &[Var],
        (value, caps): (Ty, Vec<Ty>),
        rule: &str,
    ) -> TResult<(Gamma, BTreeMap<Var, Ty>)> {
        self.fresh_var(g, pv, x, rule)?;
        let mut g1 = g.clone();
        g1.insert(x.clone(), (self.resolve(&value), true));
        let mut pv1 = pv.clone();
        for (y, sigma) in ys.iter().zip(caps) {
            self.fresh_var(&g1, &pv1, y, rule)?;
            pv1.insert(y.clone(), self.resolve(&sigma));
        }
        Ok((g1, pv1))
    }

    /// The `Π` a continuation consumed, without the capabilities it received under `ȳ`, each
    /// of which it must have used exactly once (recv, on; and (end): no weakening).
    fn received(&self, me: usize, mut caps: Caps, ys: &[Var], rule: &str) -> TResult<Caps> {
        for y in ys {
            if caps.remove(&Cap::Var(y.clone())).is_none() {
                self.at.set(Some(me));
                return Err(format!(
                    "the received capability `{y}` is never used: `Π` must be empty at `0`, and there is no weakening ({rule}, end)"
                ));
            }
        }
        Ok(caps)
    }

    /// The value and promise positions of a call, checked against an instance of the
    /// signature of `q`. Returns `Π_args` and the terms at the `−` value positions.
    fn call_args<'t>(
        &self,
        g: &Gamma,
        d: &Delta,
        pv: &BTreeMap<Var, Ty>,
        q: &Symbol,
        es: &'t [Actual],
        rule: &str,
    ) -> TResult<(Caps, Vec<&'t Term>)> {
        let Some(sig) = self.prog.procs.get(q) else {
            return Err(format!("`{q}` is not a declared procedure ({rule})"));
        };
        if sig.params.len() != es.len() {
            return Err(format!("`{q}` takes {} argument(s), {} given ({rule})", sig.params.len(), es.len()));
        }
        let sigma = self.call_instance(q, &sig_params(param_tys(&sig.params)));
        let no_instance = |why: String| {
            if sigma.is_empty() {
                why
            } else {
                format!("`{q}` has no instance at these arguments: {why} ({rule}, §1.9)")
            }
        };
        let mut caps = Caps::new();
        let mut outs = Vec::new();
        for (i, (param, e)) in sig.params.iter().zip(es).enumerate() {
            match (param, e) {
                (ParamTy::Val(mode, ty), Actual::Term(t)) => {
                    self.term(g, d, t, &ty.instantiate(&sigma)).map_err(no_instance)?;
                    match mode {
                        Mode::In if !ground(g, t) => {
                            return Err(format!(
                                "argument {} of `{q}`, `{}`, is not known to be ground ({rule})",
                                i + 1,
                                show(t)
                            ));
                        }
                        Mode::In => {}
                        Mode::Out if rule == "spawn" => {
                            return Err(format!(
                                "`{q}` has a `−` value parameter and cannot be spawned: a binding made by the new task would never reach the spawner (spawn)"
                            ));
                        }
                        Mode::Out if rule == "group" => {
                            return Err(format!(
                                "`{q}` has a `−` value parameter and cannot start a group: a binding made by the new task would never reach the maker (group)"
                            ));
                        }
                        Mode::Out => outs.push(t),
                    }
                }
                (ParamTy::Prom(ty), Actual::Cap(w)) => {
                    let found = self.cap_ty(d, pv, w, rule)?;
                    let want = ty.instantiate(&sigma);
                    if self.with(|u| u.inf.unify(&found, &want)).is_err() {
                        return Err(no_instance(format!(
                            "`{}` is a capability for {found}, argument {} of `{q}` expects prom({}) ({rule})",
                            cap_name(w),
                            i + 1,
                            self.resolve(&want)
                        )));
                    }
                    if caps.insert(w.clone(), found).is_some() {
                        return Err(format!(
                            "the promise actuals of `{q}` are not pairwise distinct: `{}` occurs twice ({rule})",
                            cap_name(w)
                        ));
                    }
                }
                (ParamTy::Val(..), Actual::Cap(w)) => {
                    return Err(format!(
                        "argument {} of `{q}` takes a term, not the capability `{}` (§1.3)",
                        i + 1,
                        cap_name(w)
                    ));
                }
                (ParamTy::Prom(_), Actual::Term(t)) => {
                    return Err(format!(
                        "argument {} of `{q}` takes a write capability, not the term `{}` (§1.3)",
                        i + 1,
                        show(t)
                    ));
                }
            }
        }
        Ok((caps, outs))
    }

    /// `O;Γ;Δ;Π ⊢ P` as a judgment of its own, returning the `Π` that `P` consumes: for the
    /// process of a running task, where any instance will do. `pv` gives the promise
    /// variables in scope with their payload types.
    pub fn proc(
        &self,
        o: &Obligations,
        g: &Gamma,
        d: &Delta,
        pv: &BTreeMap<Var, Ty>,
        p: &Proc,
    ) -> TResult<Caps> {
        self.begin(false);
        self.process(o, g, d, pv, p)
    }

    fn process(
        &self,
        o: &Obligations,
        g: &Gamma,
        d: &Delta,
        pv: &BTreeMap<Var, Ty>,
        p: &Proc,
    ) -> TResult<Caps> {
        let me = self.enter();
        match p {
            Proc::Nil => {
                self.end(o, g, "end")?;
                Ok(Caps::new())
            }
            Proc::Act(act, rest) => self.action(o, g, d, pv, act, rest),
            Proc::If(q, p1, p2) => {
                let g1 = self.form_query(g, d, q, "if")?;
                let c1 = self.process(o, &g1, d, pv, p1)?;
                let c2 = self.process(o, g, d, pv, p2)?;
                if c1.keys().ne(c2.keys()) {
                    self.at.set(Some(me));
                    let differ: Vec<String> = c1
                        .keys()
                        .filter(|k| !c2.contains_key(*k))
                        .chain(c2.keys().filter(|k| !c1.contains_key(*k)))
                        .map(cap_name)
                        .collect();
                    return Err(format!(
                        "the branches of `if` do not use the same write capabilities ({}): every promise is used exactly once on each path (if)",
                        differ.join(", ")
                    ));
                }
                Ok(c1)
            }
            Proc::Par(p1, p2) => {
                let c1 = self.process(o, g, d, pv, p1)?;
                let c2 = self.process(o, g, d, pv, p2)?;
                self.after(me, disjoint_union(c1, c2, "by both components of `|` (par)"))
            }
            Proc::On(k, x, ys, p1, p2) => {
                let msg = self.receive_end(g, d, k, ys.len(), "on")?;
                let (g1, pv1) = self.receive_binders(g, pv, x, ys, msg, "on")?;
                let c1 = self.process(o, &g1, d, &pv1, p1)?;
                let c1 = self.received(me, c1, ys, "on")?;
                // At the end of the stream nothing was received: the else-branch has `Π` alone.
                let c2 = self.process(o, g, d, pv, p2)?;
                if c1.keys().ne(c2.keys()) {
                    self.at.set(Some(me));
                    let differ: Vec<String> = c1
                        .keys()
                        .filter(|k| !c2.contains_key(*k))
                        .chain(c2.keys().filter(|k| !c1.contains_key(*k)))
                        .map(cap_name)
                        .collect();
                    return Err(format!(
                        "the branches of `on` do not use the same write capabilities ({}): every promise is used exactly once on each path (on)",
                        differ.join(", ")
                    ));
                }
                Ok(c1)
            }
            Proc::NewChan(c, ty, capacity, rest) => {
                if d.contains_key(c) {
                    return Err(format!("the binder `ν{c}` is not fresh for `Δ` (newc)"));
                }
                if *capacity == 0 {
                    return Err(
                        "a mailbox capacity must be at least 1: rendezvous channels are not supported (§1.1)"
                            .into(),
                    );
                }
                let mut d1 = d.clone();
                d1.insert(c.clone(), ty.chan(Ends::Both));
                self.process(o, g, &d1, pv, rest)
            }
            Proc::NewFut(f, ty, rest) => {
                if d.contains_key(f) {
                    return Err(format!("the binder `ν{f}` is not fresh for `Δ` (newf)"));
                }
                let mut d1 = d.clone();
                d1.insert(f.clone(), Ty::fut(ty.clone()));
                let mut caps = self.process(o, g, &d1, pv, rest)?;
                if caps.remove(&Cap::Fut(f.clone())).is_none() {
                    self.at.set(Some(me));
                    return Err(format!(
                        "the write capability `{f}!` is never used: `Π` must be empty at `0`, and there is no weakening (newf, end)"
                    ));
                }
                Ok(caps)
            }
            Proc::Exists(x, ty, rest) => {
                self.fresh_var(g, pv, x, "exists")?;
                let mut g1 = g.clone();
                g1.insert(x.clone(), (ty.clone(), false));
                self.process(o, &g1, d, pv, rest)
            }
        }
    }

    fn action(
        &self,
        o: &Obligations,
        g: &Gamma,
        d: &Delta,
        pv: &BTreeMap<Var, Ty>,
        act: &Action,
        rest: &Proc,
    ) -> TResult<Caps> {
        // The node of the action, which `process` has just entered.
        let me = self.node.get() - 1;
        match act {
            Action::Send(k, t, ws) => {
                let (payload, caps) = match self.position(g, d, k, "send")? {
                    Ty::Ch(Ends::Both | Ends::Send, msg) if !msg.is_empty() => {
                        (msg[0].clone(), msg[1..].to_vec())
                    }
                    ty @ Ty::Ch(Ends::Recv, _) => {
                        return Err(format!(
                            "`{}` is a receive end, of the type {}; a send takes `ch(μ)` or `snd(μ)` (send)",
                            show(k),
                            self.resolve(&ty)
                        ));
                    }
                    _ => return Err(format!("`{}` is not a channel (send)", show(k))),
                };
                self.term(g, d, t, &payload)?;
                if !ground(g, t) {
                    return Err(format!("the message `{}` is not known to be ground (send)", show(t)));
                }
                if ws.len() != caps.len() {
                    return Err(format!(
                        "the messages of `{}` carry {} capabilit{}, and the send gives {} (send)",
                        show(k),
                        caps.len(),
                        if caps.len() == 1 { "y" } else { "ies" },
                        ws.len()
                    ));
                }
                // `Π_msg`: the capabilities move with the message (v0.13).
                let mut moved = Caps::new();
                for (w, sigma) in ws.iter().zip(&caps) {
                    let found = self.cap_ty(d, pv, w, "send")?;
                    if self.with(|u| u.inf.unify(&found, sigma)).is_err() {
                        return Err(format!(
                            "`{}` is a capability for {found}, and the messages of `{}` carry prom({}) (send)",
                            cap_name(w),
                            show(k),
                            self.resolve(sigma)
                        ));
                    }
                    if moved.insert(w.clone(), found).is_some() {
                        return Err(format!(
                            "the capabilities of a message are pairwise distinct: `{}` occurs twice (send)",
                            cap_name(w)
                        ));
                    }
                }
                let caps = self.process(o, g, d, pv, rest)?;
                self.after(me, disjoint_union(moved, caps, "after it was moved into a message (send)"))
            }
            Action::Recv(k, x, ys) => {
                let msg = self.receive_end(g, d, k, ys.len(), "recv")?;
                let (g1, pv1) = self.receive_binders(g, pv, x, ys, msg, "recv")?;
                let caps = self.process(o, &g1, d, &pv1, rest)?;
                self.received(me, caps, ys, "recv")
            }
            Action::Unify(t1, t2) => {
                self.equation(g, d, t1, t2)?;
                self.process(o, &mark_unify(g, t1, t2), d, pv, rest)
            }
            Action::Bind(w, t) => {
                let ty = self.cap_ty(d, pv, w, "bind")?;
                self.term(g, d, t, &ty)?;
                if !ground(g, t) {
                    return Err(format!(
                        "the value `{}` bound to `{}` is not known to be ground (bind)",
                        show(t),
                        cap_name(w)
                    ));
                }
                let caps = self.process(o, g, d, pv, rest)?;
                self.after(me, disjoint_union(Caps::from([(w.clone(), ty)]), caps, "(bind)"))
            }
            Action::Wait(k, x) => {
                let Ty::Fut(payload) = self.position(g, d, k, "wait")? else {
                    return Err(format!("`{}` is not a future (wait)", show(k)));
                };
                self.fresh_var(g, pv, x, "wait")?;
                let mut g1 = g.clone();
                g1.insert(x.clone(), (self.resolve(&payload), true));
                self.process(o, &g1, d, pv, rest)
            }
            Action::Call(q, es) => {
                let (args, outs) = self.call_args(g, d, pv, q, es, "proc")?;
                let caps = self.process(o, &mark_ground(g, outs), d, pv, rest)?;
                self.after(me, disjoint_union(args, caps, "(proc)"))
            }
            Action::Spawn(q, es) => {
                let (args, _) = self.call_args(g, d, pv, q, es, "spawn")?;
                // The continuation is typed under the same Γ, without the moved capabilities.
                let caps = self.process(o, g, d, pv, rest)?;
                self.after(me, disjoint_union(args, caps, "after it was moved to a spawned task (spawn)"))
            }
            Action::Group(w, q, es) => {
                let (args, _) = self.call_args(g, d, pv, q, es, "group")?;
                let found = self.cap_ty(d, pv, w, "group")?;
                if self.with(|u| u.inf.unify(&found, &Ty::outcome())).is_err() {
                    return Err(format!(
                        "`{}` is a capability for {found}; a group resolves a promise of std::outcome (group)",
                        cap_name(w)
                    ));
                }
                if args.contains_key(w) {
                    return Err(format!(
                        "`{}` is moved to the group and cannot be passed to `{q}` as well (group)",
                        cap_name(w)
                    ));
                }
                let caps = self.process(o, g, d, pv, rest)?;
                let moved = disjoint_union(args, Caps::from([(w.clone(), found)]), "(group)")?;
                self.after(me, disjoint_union(moved, caps, "after it was moved to a group (group)"))
            }
            Action::Once(q) => {
                let g1 = self.form_query(g, d, q, "once")?;
                self.process(o, &g1, d, pv, rest)
            }
            Action::All(kind, dest, template, q) => {
                let rule = if *kind == AllKind::Dfs { "all" } else { "gpu" };
                let g1 = self.form_query(g, d, q, "all")?;
                if !ground(&g1, template) {
                    return Err(format!(
                        "the template `{}` is not ground within each answer ({rule})",
                        show(template)
                    ));
                }
                let elem = self.infer(&g1, d, template)?;
                let r = self.with(|u| u.inf.require_name_free(&elem));
                if let Err(Clash::NotNameFree(et)) = r {
                    return Err(format!(
                        "the template `{}` has type {et}, which is not name-free, so its answers cannot be collected in a set ({rule})",
                        show(template)
                    ));
                }
                self.term(g, d, dest, &Ty::set(elem.clone())).map_err(|why| {
                    format!(
                        "the destination `{}` does not hold a set of {}: {why} ({rule})",
                        show(dest),
                        self.resolve(&elem)
                    )
                })?;
                // A query written with notation is judged eligible in the elaboration, where
                // its predicate exists.
                if *kind != AllKind::Dfs && !self.notation {
                    gpu_eligible(self.prog, &q.pred).map_err(|why| {
                        format!("`{}` is not GPU-eligible, as `tabled all` and `@gpu all` require: {why} (gpu, §3.6)", q.pred)
                    })?;
                }
                // The continuation sees the context before the query plus groundness of the
                // destination; no answer binding escapes.
                self.process(o, &mark_ground(g, [dest]), d, pv, rest)
            }
        }
    }

    // -- Units (§2.7) -------------------------------------------------------------------

    /// Checks a pure clause body as one unit: `O;Γ;Δ ⊢ₚ G`, then §2.7. Returns the calls of
    /// declared predicates with their instances.
    pub fn unit_goal(
        &self,
        o: &Obligations,
        g: &Gamma,
        d: &Delta,
        goal: &Goal,
    ) -> TResult<Vec<CallInstance>> {
        self.begin(true);
        self.goal(o, g, d, goal)?;
        self.at.set(None);
        self.finish()
    }

    /// Checks a procedure clause body or the initial process as one unit, then §2.7.
    pub fn unit_proc(
        &self,
        o: &Obligations,
        g: &Gamma,
        d: &Delta,
        pv: &BTreeMap<Var, Ty>,
        p: &Proc,
    ) -> TResult<(Caps, Vec<CallInstance>)> {
        self.begin(true);
        let caps = self.process(o, g, d, pv, p)?;
        self.at.set(None);
        Ok((caps, self.finish()?))
    }

    /// The end of a unit: integer literals still open are read at `int`, and every recorded
    /// occurrence must have a determined type (§2.7).
    fn finish(&self) -> TResult<Vec<CallInstance>> {
        self.with(|u| u.inf.read_literals());
        let (exprs, conds) = self.with(|u| {
            let exprs: Vec<(u32, Ty)> = u.exprs.iter().map(|(id, t)| (*id, u.inf.resolve(t))).collect();
            (exprs, std::mem::take(&mut u.conds))
        });
        {
            let mut notes = self.notes.borrow_mut();
            notes.exprs.extend(exprs);
            notes.conds.extend(conds);
        }
        let open = self.with(|u| {
            let first = |term: bool| {
                u.occurrences
                    .iter()
                    .find(|o| o.term == term && u.inf.is_open(&o.ty))
                    .map(|o| (o.what.clone(), u.inf.resolve(&o.ty)))
            };
            first(true).map(|o| (o, true)).or_else(|| first(false).map(|o| (o, false)))
        });
        if let Some(((what, ty), term)) = open {
            return Err(if term {
                format!(
                    "open instance: the type of `{what}` here is {ty} for any type in place of `?`, and nothing determines it (§2.7); write a type ascription `({what} : τ)`, or use a variable with a declared type"
                )
            } else {
                format!(
                    "open instance: the instance of `{}` at this call is not determined (§2.7); write a type ascription on one of its arguments",
                    what.trim_end_matches("(…)")
                )
            });
        }
        Ok(self.with(|u| {
            u.calls
                .iter()
                .map(|c| CallInstance {
                    callee: c.callee.clone(),
                    sigma: c.sigma.iter().map(|(p, t)| (p.clone(), u.inf.resolve(t))).collect(),
                })
                .collect()
        }))
    }
}

impl<'a> Unit<'a> {
    fn new(datas: &'a [DataDecl], record: bool) -> Unit<'a> {
        Unit {
            inf: Infer::new(datas),
            record,
            occurrences: Vec::new(),
            calls: Vec::new(),
            exprs: Vec::new(),
            conds: Vec::new(),
        }
    }
}
