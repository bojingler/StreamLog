//! Substitutions, most general unifiers with occurs check, and fresh variants
//! (spec §1.7, §3.3, §3.4, §4.2).

use crate::ids::{Name, Supply, Var};
use crate::proc::{Cap, Goal, Mapper, Proc, Query};
use crate::program::{ProcClause, PureClause};
use crate::term::Term;
use std::collections::BTreeMap;

/// An idempotent substitution on value variables.
#[derive(Clone, Default, PartialEq, Eq, Debug)]
pub struct Subst(pub BTreeMap<Var, Term>);

impl Subst {
    pub fn new() -> Subst {
        Subst(BTreeMap::new())
    }
    pub fn single(x: Var, t: Term) -> Subst {
        Subst(BTreeMap::from([(x, t)]))
    }
    pub fn is_empty(&self) -> bool {
        self.0.is_empty()
    }
    pub fn apply(&self, t: &Term) -> Term {
        if self.0.is_empty() {
            return t.clone();
        }
        t.map_vars(&mut |x| self.0.get(x).cloned().unwrap_or_else(|| Term::Var(x.clone())))
    }
    pub fn apply_query(&self, q: &Query) -> Query {
        q.map(&mut SubstMapper(self))
    }
    pub fn apply_goal(&self, g: &Goal) -> Goal {
        if self.0.is_empty() { g.clone() } else { g.map(&mut SubstMapper(self)) }
    }
    /// Applies the substitution to a process. The binders of the process must be apart
    /// from the domain and the image of the substitution, which holds for every process
    /// of a task because binder identifiers are unique within the task.
    pub fn apply_proc(&self, p: &Proc) -> Proc {
        if self.0.is_empty() { p.clone() } else { p.map(&mut SubstMapper(self)) }
    }
    /// The restriction to a set of variables.
    pub fn restrict(&self, vars: &std::collections::BTreeSet<Var>) -> Subst {
        Subst(self.0.iter().filter(|(x, _)| vars.contains(*x)).map(|(x, t)| (x.clone(), t.clone())).collect())
    }
}

struct SubstMapper<'a>(&'a Subst);

impl Mapper for SubstMapper<'_> {
    fn term(&mut self, t: &Term) -> Term {
        self.0.apply(t)
    }
}

/// The substitution `[ȳ ↦ ē]` of R-PROC: terms for value parameters, write capabilities
/// for promise parameters.
#[derive(Clone, Default, Debug)]
pub struct ParamSubst {
    pub vals: Subst,
    pub caps: BTreeMap<Var, Cap>,
}

impl Mapper for ParamSubst {
    fn term(&mut self, t: &Term) -> Term {
        self.vals.apply(t)
    }
    fn cap(&mut self, c: &Cap) -> Cap {
        match c {
            Cap::Var(y) => self.caps.get(y).cloned().unwrap_or_else(|| c.clone()),
            Cap::Fut(_) => c.clone(),
        }
    }
}

impl ParamSubst {
    pub fn apply_proc(&mut self, p: &Proc) -> Proc {
        p.map(self)
    }
}

// ---------------------------------------------------------------------------------------
// Unification

fn walk<'a>(t: &'a Term, bindings: &'a BTreeMap<Var, Term>) -> &'a Term {
    let mut t = t;
    while let Term::Var(x) = t {
        match bindings.get(x) {
            Some(u) => t = u,
            None => break,
        }
    }
    t
}

fn occurs(x: &Var, t: &Term, bindings: &BTreeMap<Var, Term>) -> bool {
    match walk(t, bindings) {
        Term::Var(y) => x == y,
        Term::Ctor(_, args) | Term::Tup(args) => args.iter().any(|a| occurs(x, a, bindings)),
        Term::Int(_) | Term::Str(_) | Term::Name(_) | Term::Set(_) => false,
    }
}

fn unify(a: &Term, b: &Term, bindings: &mut BTreeMap<Var, Term>) -> bool {
    let a = walk(a, bindings).clone();
    let b = walk(b, bindings).clone();
    match (&a, &b) {
        (Term::Var(x), Term::Var(y)) if x == y => true,
        (Term::Var(x), _) => {
            if occurs(x, &b, bindings) {
                return false;
            }
            bindings.insert(x.clone(), b);
            true
        }
        (_, Term::Var(y)) => {
            if occurs(y, &a, bindings) {
                return false;
            }
            bindings.insert(y.clone(), a);
            true
        }
        (Term::Int(x), Term::Int(y)) => x == y,
        (Term::Str(x), Term::Str(y)) => x == y,
        (Term::Name(x), Term::Name(y)) => x == y,
        // A set value is an atomic constant for unification (§1.3): equal iff same elements,
        // which for canonical sets is structural equality.
        (Term::Set(x), Term::Set(y)) => x == y,
        (Term::Ctor(c, xs), Term::Ctor(d, ys)) => {
            c.name == d.name && xs.len() == ys.len() && xs.iter().zip(ys).all(|(x, y)| unify(x, y, bindings))
        }
        (Term::Tup(xs), Term::Tup(ys)) => {
            xs.len() == ys.len() && xs.iter().zip(ys).all(|(x, y)| unify(x, y, bindings))
        }
        _ => false,
    }
}

fn resolve(t: &Term, bindings: &BTreeMap<Var, Term>) -> Term {
    match walk(t, bindings) {
        Term::Ctor(c, args) => Term::Ctor(c.clone(), args.iter().map(|a| resolve(a, bindings)).collect()),
        Term::Tup(args) => Term::Tup(args.iter().map(|a| resolve(a, bindings)).collect()),
        other => other.clone(),
    }
}

/// `mgu(t₁, t₂)`: an idempotent most general unifier whose variables are among those of
/// the two terms (§4.2), computed with the occurs check; `None` if they do not unify.
pub fn mgu(a: &Term, b: &Term) -> Option<Subst> {
    let mut bindings = BTreeMap::new();
    if !unify(a, b, &mut bindings) {
        return None;
    }
    let resolved = bindings.keys().map(|x| (x.clone(), resolve(&Term::Var(x.clone()), &bindings))).collect();
    Some(Subst(resolved))
}

// ---------------------------------------------------------------------------------------
// Fresh variants

/// Renames every binder it meets to a fresh identifier and rewrites its occurrences.
struct Renamer<'a> {
    supply: &'a mut Supply,
    vars: BTreeMap<Var, Var>,
    names: BTreeMap<Name, Name>,
}

impl Mapper for Renamer<'_> {
    fn term(&mut self, t: &Term) -> Term {
        let t = if self.vars.is_empty() {
            t.clone()
        } else {
            t.map_vars(&mut |x| Term::Var(self.vars.get(x).cloned().unwrap_or_else(|| x.clone())))
        };
        if self.names.is_empty() {
            t
        } else {
            t.map_names(&mut |n| self.names.get(n).cloned().unwrap_or_else(|| n.clone()))
        }
    }
    fn cap(&mut self, c: &Cap) -> Cap {
        match c {
            Cap::Var(y) => Cap::Var(self.vars.get(y).cloned().unwrap_or_else(|| y.clone())),
            Cap::Fut(n) => Cap::Fut(self.names.get(n).cloned().unwrap_or_else(|| n.clone())),
        }
    }
    fn bind_var(&mut self, x: &Var) -> Var {
        let fresh = Var { base: x.base.clone(), id: self.supply.fresh() };
        self.vars.insert(x.clone(), fresh.clone());
        fresh
    }
    fn bind_name(&mut self, n: &Name) -> Name {
        let fresh = Name::Bound(n.base().clone(), self.supply.fresh());
        self.names.insert(n.clone(), fresh.clone());
        fresh
    }
}

/// A fresh variant of a procedure clause: its parameters, bound variables and bound names
/// are all renamed to identifiers drawn from `supply` (R-PROC, §1.7).
pub fn variant_proc_clause(c: &ProcClause, supply: &mut Supply) -> ProcClause {
    let mut r = Renamer { supply, vars: BTreeMap::new(), names: BTreeMap::new() };
    let params = c.params.iter().map(|y| r.bind_var(y)).collect();
    let body = c.body.map(&mut r);
    ProcClause { params, body }
}

/// A fresh variant of a pure clause (S-CALL, §3.4).
pub fn variant_pure_clause(c: &PureClause, supply: &mut Supply) -> PureClause {
    let mut r = Renamer { supply, vars: BTreeMap::new(), names: BTreeMap::new() };
    let params = c.params.iter().map(|y| r.bind_var(y)).collect();
    let body = c.body.map(&mut r);
    PureClause { params, body }
}

/// Renames every binder of a process to a fresh identifier (used for `P₀`-like processes
/// that are instantiated more than once, and by tests).
pub fn freshen_proc(p: &Proc, supply: &mut Supply) -> Proc {
    let mut r = Renamer { supply, vars: BTreeMap::new(), names: BTreeMap::new() };
    p.map(&mut r)
}

#[cfg(test)]
mod tests {
    use super::*;

    fn v(name: &str, id: u32) -> Term {
        Term::Var(Var::new(name, id))
    }

    #[test]
    fn occurs_check_rejects_cyclic_terms() {
        let x = v("x", 0);
        let sx = Term::Ctor(crate::term::Ctor { name: "s".into(), idx: 1 }, vec![x.clone()]);
        assert!(mgu(&x, &sx).is_none());
    }

    #[test]
    fn mgu_is_idempotent() {
        // tup(x, y) = tup(y, 1) binds both to 1
        let a = Term::Tup(vec![v("x", 0), v("y", 1)]);
        let b = Term::Tup(vec![v("y", 1), Term::Int(1)]);
        let s = mgu(&a, &b).unwrap();
        assert_eq!(s.apply(&a), Term::Tup(vec![Term::Int(1), Term::Int(1)]));
        for t in s.0.values() {
            assert!(t.is_ground());
        }
    }

    #[test]
    fn sets_unify_as_atoms() {
        let s1 = Term::set(vec![Term::Int(1), Term::Int(2)]);
        let s2 = Term::set(vec![Term::Int(2), Term::Int(1)]);
        let s3 = Term::set(vec![Term::Int(1)]);
        assert!(mgu(&s1, &s2).unwrap().is_empty());
        assert!(mgu(&s1, &s3).is_none());
    }
}
