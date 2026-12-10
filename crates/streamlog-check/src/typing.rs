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

use crate::eligible::gpu_eligible;
use crate::name_free;
use std::collections::{BTreeMap, BTreeSet};
use streamlog_core::{
    Action, Actual, AllKind, Builtin, Cap, Goal, Mode, Name, ParamTy, Proc, Program, Query, Slot, Symbol,
    Term, Ty, Var, builtin, is_builtin_symbol,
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

pub struct Checker<'a> {
    pub prog: &'a Program,
}

/// An obligation of term typing (§2.2) still to be met.
enum Pending<'t> {
    /// `Γ;Δ ⊢ t : τ`; inside a set value (`true`) with the empty `Γ`.
    Check(&'t Term, Ty, bool),
    /// The term was found to have the type (`None`: the empty set value); it must have the
    /// second.
    Compare(&'t Term, Option<Ty>, Ty),
}

fn show(t: &Term) -> String {
    t.to_string()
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
                "the write capability `{}` is used more than once {what}; `Π` is linear and has no contraction (§2.1)",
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

impl<'a> Checker<'a> {
    pub fn new(prog: &'a Program) -> Checker<'a> {
        Checker { prog }
    }

    // -- §2.2 term typing ---------------------------------------------------------------

    /// Infers the type of a term. `None` means the empty set value, whose element type is
    /// not determined by the term.
    ///
    /// The validator of the reference machine types the values of a run, which may be deeper
    /// than the thread's stack: term typing keeps its obligations on a stack in the heap and
    /// meets them in the order a recursive reading of §2.2 would, so the first error found
    /// is the same.
    pub fn infer(&self, g: &Gamma, d: &Delta, t: &Term) -> TResult<Option<Ty>> {
        let mut pending = Vec::new();
        let ty = self.infer_head(g, d, t, false, &mut pending)?;
        self.meet(g, d, pending)?;
        Ok(ty)
    }

    /// `Γ;Δ ⊢ t : τ`.
    pub fn check(&self, g: &Gamma, d: &Delta, t: &Term, ty: &Ty) -> TResult<()> {
        self.meet(g, d, vec![Pending::Check(t, ty.clone(), false)])
    }

    /// The type of a term as far as it follows without its arguments; the typing of the
    /// arguments, and of the elements of a set value, is pushed to `pending`, the first on
    /// top. Inside a set value (`in_set`) the context is empty.
    fn infer_head<'t>(
        &self,
        g: &Gamma,
        d: &Delta,
        t: &'t Term,
        in_set: bool,
        pending: &mut Vec<Pending<'t>>,
    ) -> TResult<Option<Ty>> {
        Ok(Some(match t {
            Term::Var(x) => match g.get(x) {
                Some((ty, _)) => ty.clone(),
                None => return Err(format!("`{x}` is not a value variable in scope (var)")),
            },
            Term::Int(_) => Ty::Int,
            Term::Str(_) => Ty::Str,
            Term::Ctor(c, args) => {
                let Some((data, _, tys)) = self.prog.ctor(&c.name) else {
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
                pending
                    .extend(args.iter().zip(tys).rev().map(|(a, ty)| Pending::Check(a, ty.clone(), in_set)));
                Ty::Data(data.name.clone())
            }
            Term::Name(n) => match d.get(n) {
                Some(ty) => ty.clone(),
                None => return Err(format!("the name `{n}` is not typed by `Δ` (chan/fut)")),
            },
            Term::Set(elems) => {
                if !t.is_name_free_value() {
                    return Err(format!("the set value {} contains a name or a variable (set)", show(t)));
                }
                let Some(first) = elems.first() else { return Ok(None) };
                // This recursion is as deep as set types are nested in the program, not as
                // deep as the value.
                let Some(ty) = self.infer(&Gamma::new(), d, first)? else {
                    // A set of empty sets: the element type is a set type we cannot name.
                    return Ok(None);
                };
                pending.extend(elems.iter().rev().map(|e| Pending::Check(e, ty.clone(), true)));
                Ty::set(ty)
            }
            Term::Tup(_) => {
                return Err("`tup` is internal to search and is not a term of the language".into());
            }
        }))
    }

    /// Meets the obligations of term typing, the top one first.
    fn meet<'t>(&self, g: &Gamma, d: &Delta, mut pending: Vec<Pending<'t>>) -> TResult<()> {
        let empty = Gamma::new();
        while let Some(next) = pending.pop() {
            match next {
                Pending::Compare(t, found, expected) => match found {
                    Some(found) if found == expected => {}
                    Some(found) => {
                        return Err(format!("`{}` has type {found}, expected {expected}", show(t)));
                    }
                    None => return Err(format!("`{}` is a set value, expected {expected}", show(t))),
                },
                Pending::Check(t, ty, in_set) => {
                    let g = if in_set { &empty } else { g };
                    if let (Term::Set(elems), Ty::Set(elem_ty)) = (t, &ty) {
                        if !t.is_name_free_value() {
                            return Err(format!(
                                "the set value {} contains a name or a variable (set)",
                                show(t)
                            ));
                        }
                        pending
                            .extend(elems.iter().rev().map(|e| Pending::Check(e, (**elem_ty).clone(), true)));
                        continue;
                    }
                    // The arguments are typed before the type found is compared.
                    let mark = pending.len();
                    let found = self.infer_head(g, d, t, in_set, &mut pending)?;
                    pending.insert(mark, Pending::Compare(t, found, ty));
                }
            }
        }
        Ok(())
    }

    /// The type of a channel or future position.
    fn position(&self, g: &Gamma, d: &Delta, k: &Term, rule: &str) -> TResult<Ty> {
        let ty = self
            .infer(g, d, k)?
            .ok_or_else(|| format!("`{}` is not a channel or a future ({rule})", show(k)))?;
        if !ground(g, k) {
            return Err(format!("the position `{}` is not known to be ground ({rule})", show(k)));
        }
        Ok(ty)
    }

    /// Types both sides of an equation at one common type.
    fn equation(&self, g: &Gamma, d: &Delta, t1: &Term, t2: &Term) -> TResult<()> {
        match (self.infer(g, d, t1)?, self.infer(g, d, t2)?) {
            (Some(a), Some(b)) if a == b => Ok(()),
            (Some(a), Some(b)) => Err(format!(
                "the two sides of `{} = {}` have different types, {a} and {b} (unify)",
                show(t1),
                show(t2)
            )),
            (Some(a), None) => self.check(g, d, t2, &a),
            (None, Some(b)) => self.check(g, d, t1, &b),
            (None, None) => Ok(()),
        }
    }

    // -- §2.3 query checking ------------------------------------------------------------

    /// The signature of a pure predicate as moded parameter types. A built-in is
    /// instantiated at the type that its arguments give its type variable (query, §1.8).
    fn pred_sig(&self, g: &Gamma, d: &Delta, q: &Query) -> TResult<Vec<(Mode, Ty)>> {
        if is_builtin_symbol(q.pred.as_str()) {
            let Some(b) = builtin(q.pred.as_str()) else {
                return Err(format!(
                    "`{}` is not a built-in: the table of §1.8 has no such name (query)",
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
            return Ok(b.instance(&self.instance_of(g, d, b, &q.args)?));
        }
        match self.prog.preds.get(&q.pred) {
            Some(sig) if sig.params.len() == q.args.len() => Ok(sig.params.clone()),
            Some(sig) => Err(format!(
                "`{}` takes {} argument(s), {} given (query)",
                q.pred,
                sig.params.len(),
                q.args.len()
            )),
            None => Err(format!("`{}` is not a declared pure predicate (query)", q.pred)),
        }
    }

    /// The type for `α` under which the arguments of a call of `b` are typed by one instance
    /// of its schema. `α` ranges over the name-free value types (B1), and every argument at
    /// `α` or `set(α)` must give it the same type. An argument that fixes nothing (the empty
    /// set value) leaves the choice free; then any instance will do, since by (B4) the
    /// completions do not depend on it (§2.3, §4.5 R23), and a type is chosen that types
    /// the arguments. The arguments themselves are checked against the instance afterwards.
    fn instance_of(&self, g: &Gamma, d: &Delta, b: &Builtin, args: &[Term]) -> TResult<Ty> {
        if !b.is_generic() {
            return Ok(Ty::Int);
        }
        let mut alpha: Option<Ty> = None;
        let mut free_set: Option<&Term> = None;
        for ((_, slot), arg) in b.params.iter().zip(args) {
            let found = match (slot, self.infer(g, d, arg)?) {
                (Slot::Alpha, Some(t)) => t,
                (Slot::SetOfAlpha, Some(Ty::Set(t))) => *t,
                (Slot::SetOfAlpha, Some(other)) => {
                    return Err(format!(
                        "`{}` has no instance at these arguments: `{}` has type {other}, where the schema has a set (query, §1.8)",
                        b.name,
                        show(arg)
                    ));
                }
                (Slot::Alpha, None) => {
                    free_set.get_or_insert(arg);
                    continue;
                }
                (_, None) => continue,
                (Slot::Int | Slot::Str, Some(_)) => continue,
            };
            match &alpha {
                Some(a) if *a != found => {
                    return Err(format!(
                        "`{}` has no instance at these arguments: its type variable would have to be both {a} and {found} (query, §1.8)",
                        b.name
                    ));
                }
                Some(_) => {}
                None => alpha = Some(found),
            }
        }
        let alpha = match (alpha, free_set) {
            (Some(a), _) => a,
            // A set value whose element type no argument fixes: some set type, nested as
            // deep as the value's first elements are.
            (None, Some(set)) => {
                let mut ty = Ty::set(Ty::Int);
                let mut t = set;
                while let Term::Set(elems) = t {
                    match elems.first() {
                        Some(first @ Term::Set(_)) => {
                            ty = Ty::set(ty);
                            t = first;
                        }
                        _ => break,
                    }
                }
                ty
            }
            (None, None) => Ty::Int,
        };
        if !name_free(self.prog, &alpha) {
            return Err(format!(
                "`{}` has no instance at these arguments: its type variable stands for a name-free type, and {alpha} is not one; channels and futures are not ordered (query, §1.8 B1)",
                b.name
            ));
        }
        Ok(alpha)
    }

    /// `Γ;Δ ⊢q p(ū) ⇒ Γ₁`: checks the arguments and the input modes, and returns the
    /// context that holds if the query succeeds.
    pub fn query(&self, g: &Gamma, d: &Delta, q: &Query) -> TResult<Gamma> {
        let sig = self.pred_sig(g, d, q)?;
        let mut outs = Vec::new();
        for (u, (mode, ty)) in q.args.iter().zip(&sig) {
            self.check(g, d, u, ty)?;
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

    // -- §2.4 pure goal typing ----------------------------------------------------------

    /// `O;Γ;Δ ⊢ₚ G`.
    pub fn goal(&self, o: &Obligations, g: &Gamma, d: &Delta, goal: &Goal) -> TResult<()> {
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
        }
    }

    fn end(&self, o: &Obligations, g: &Gamma, rule: &str) -> TResult<()> {
        for x in o {
            match g.get(x) {
                Some((_, true)) => {}
                Some((_, false)) => {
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

    /// The value and promise positions of a call, checked against the signature of `q`.
    /// Returns `Π_args` and the terms at the `−` value positions.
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
        let mut caps = Caps::new();
        let mut outs = Vec::new();
        for (i, (param, e)) in sig.params.iter().zip(es).enumerate() {
            match (param, e) {
                (ParamTy::Val(mode, ty), Actual::Term(t)) => {
                    self.check(g, d, t, ty)?;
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
                        Mode::Out => outs.push(t),
                    }
                }
                (ParamTy::Prom(ty), Actual::Cap(w)) => {
                    let found = self.cap_ty(d, pv, w, rule)?;
                    if &found != ty {
                        return Err(format!(
                            "`{}` is a capability for {found}, argument {} of `{q}` expects prom({ty}) ({rule})",
                            cap_name(w),
                            i + 1
                        ));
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

    /// `O;Γ;Δ;Π ⊢ P`, returning the `Π` that `P` consumes. `pv` gives the promise
    /// variables in scope with their payload types.
    pub fn proc(
        &self,
        o: &Obligations,
        g: &Gamma,
        d: &Delta,
        pv: &BTreeMap<Var, Ty>,
        p: &Proc,
    ) -> TResult<Caps> {
        match p {
            Proc::Nil => {
                self.end(o, g, "end")?;
                Ok(Caps::new())
            }
            Proc::Act(act, rest) => self.action(o, g, d, pv, act, rest),
            Proc::If(q, p1, p2) => {
                let g1 = self.query(g, d, q)?;
                let c1 = self.proc(o, &g1, d, pv, p1)?;
                let c2 = self.proc(o, g, d, pv, p2)?;
                if c1 != c2 {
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
                let c1 = self.proc(o, g, d, pv, p1)?;
                let c2 = self.proc(o, g, d, pv, p2)?;
                disjoint_union(c1, c2, "by both components of `|` (par)")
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
                d1.insert(c.clone(), Ty::ch(ty.clone()));
                self.proc(o, g, &d1, pv, rest)
            }
            Proc::NewFut(f, ty, rest) => {
                if d.contains_key(f) {
                    return Err(format!("the binder `ν{f}` is not fresh for `Δ` (newf)"));
                }
                let mut d1 = d.clone();
                d1.insert(f.clone(), Ty::fut(ty.clone()));
                let mut caps = self.proc(o, g, &d1, pv, rest)?;
                if caps.remove(&Cap::Fut(f.clone())).is_none() {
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
                self.proc(o, &g1, d, pv, rest)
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
        match act {
            Action::Send(k, t) => {
                let Ty::Ch(payload) = self.position(g, d, k, "send")? else {
                    return Err(format!("`{}` is not a channel (send)", show(k)));
                };
                self.check(g, d, t, &payload)?;
                if !ground(g, t) {
                    return Err(format!("the message `{}` is not known to be ground (send)", show(t)));
                }
                self.proc(o, g, d, pv, rest)
            }
            Action::Recv(k, x) => {
                let Ty::Ch(payload) = self.position(g, d, k, "recv")? else {
                    return Err(format!("`{}` is not a channel (recv)", show(k)));
                };
                self.fresh_var(g, pv, x, "recv")?;
                let mut g1 = g.clone();
                g1.insert(x.clone(), (*payload, true));
                self.proc(o, &g1, d, pv, rest)
            }
            Action::Unify(t1, t2) => {
                self.equation(g, d, t1, t2)?;
                self.proc(o, &mark_unify(g, t1, t2), d, pv, rest)
            }
            Action::Bind(w, t) => {
                let ty = self.cap_ty(d, pv, w, "bind")?;
                self.check(g, d, t, &ty)?;
                if !ground(g, t) {
                    return Err(format!(
                        "the value `{}` bound to `{}` is not known to be ground (bind)",
                        show(t),
                        cap_name(w)
                    ));
                }
                let caps = self.proc(o, g, d, pv, rest)?;
                disjoint_union(Caps::from([(w.clone(), ty)]), caps, "(bind)")
            }
            Action::Wait(k, x) => {
                let Ty::Fut(payload) = self.position(g, d, k, "wait")? else {
                    return Err(format!("`{}` is not a future (wait)", show(k)));
                };
                self.fresh_var(g, pv, x, "wait")?;
                let mut g1 = g.clone();
                g1.insert(x.clone(), (*payload, true));
                self.proc(o, &g1, d, pv, rest)
            }
            Action::Call(q, es) => {
                let (args, outs) = self.call_args(g, d, pv, q, es, "proc")?;
                let caps = self.proc(o, &mark_ground(g, outs), d, pv, rest)?;
                disjoint_union(args, caps, "(proc)")
            }
            Action::Spawn(q, es) => {
                let (args, _) = self.call_args(g, d, pv, q, es, "spawn")?;
                // The continuation is typed under the same Γ, without the moved capabilities.
                let caps = self.proc(o, g, d, pv, rest)?;
                disjoint_union(args, caps, "after it was moved to a spawned task (spawn)")
            }
            Action::Once(q) => {
                let g1 = self.query(g, d, q)?;
                self.proc(o, &g1, d, pv, rest)
            }
            Action::All(kind, dest, template, q) => {
                let rule = if *kind == AllKind::Dfs { "all" } else { "gpu" };
                let g1 = self.query(g, d, q)?;
                if !ground(&g1, template) {
                    return Err(format!(
                        "the template `{}` is not ground within each answer ({rule})",
                        show(template)
                    ));
                }
                match self.infer(&g1, d, template)? {
                    Some(elem) => self.check(g, d, dest, &Ty::set(elem))?,
                    None => match self.infer(g, d, dest)? {
                        Some(Ty::Set(elem)) => self.check(&g1, d, template, &elem)?,
                        Some(other) => {
                            return Err(format!(
                                "the destination `{}` has type {other}, not a set ({rule})",
                                show(dest)
                            ));
                        }
                        None => {}
                    },
                }
                if *kind != AllKind::Dfs {
                    gpu_eligible(self.prog, &q.pred).map_err(|why| {
                        format!("`{}` is not GPU-eligible, as `tabled all` and `@gpu all` require: {why} (gpu, §3.6)", q.pred)
                    })?;
                }
                // The continuation sees the context before the query plus groundness of the
                // destination; no answer binding escapes.
                self.proc(o, &mark_ground(g, [dest]), d, pv, rest)
            }
        }
    }
}
