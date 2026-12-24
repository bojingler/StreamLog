//! Substitutions, most general unifiers with occurs check, and fresh variants
//! (spec §1.7, §3.3, §3.4, §4.2).

use crate::Integer;
use crate::ids::{Name, Supply, Var};
use crate::proc::{Cap, Goal, Mapper, Proc, Query};
use crate::program::{ProcClause, PureClause};
use crate::term::{Parts, Term};
use std::collections::{BTreeMap, HashMap};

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
    /// Applies the substitution to a term in place: the same result as [`Subst::apply`], but
    /// only the occurrences of variables of the domain are replaced, so nothing is
    /// allocated where nothing changes.
    pub fn apply_mut(&self, t: &mut Term) {
        if !self.0.is_empty() {
            self.replace(vec![t]);
        }
    }
    /// Applies the substitution to a goal in place, as [`Subst::apply_mut`] does to a term:
    /// the same result as [`Subst::apply_goal`]. A step of the reference machine's search
    /// substitutes into the whole goal of a branch, most of which an equation leaves as it
    /// is; building it anew at every step was most of the time of a search.
    pub fn apply_goal_mut(&self, g: &mut Goal) {
        if self.0.is_empty() {
            return;
        }
        let mut terms: Vec<&mut Term> = Vec::new();
        let mut g = g;
        loop {
            match g {
                Goal::True => break,
                Goal::Unify(a, b, rest) => {
                    terms.push(a);
                    terms.push(b);
                    g = rest;
                }
                Goal::Call(q, rest) => {
                    terms.extend(q.args.iter_mut());
                    g = rest;
                }
                Goal::Exists(_, _, rest) => g = rest,
                Goal::Not(q, rest) => {
                    terms.extend(q.args.iter_mut());
                    g = rest;
                }
                Goal::Agg(a, rest) => {
                    // The tuple variables are bound in the atom and are apart from the
                    // domain of a substitution applied to the clause.
                    let a = &mut **a;
                    terms.push(&mut a.dest);
                    terms.extend(a.atom.args.iter_mut());
                    g = rest;
                }
            }
        }
        self.replace(terms);
    }
    /// Replaces the variables of the domain in these terms by their images. An image is not
    /// looked into: the substitution is idempotent. A term without a variable of the domain
    /// stays as it is.
    fn replace(&self, terms: Vec<&mut Term>) {
        for t in terms {
            if !t.all_vars(|x| !self.0.contains_key(x)) {
                *t = self.apply(t);
            }
        }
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

// None of the three functions below recurses: a term may be deeper than the thread's
// stack (see `Term`). And none goes twice into a part that occurs again, once it has gone
// into many: with `x ↦ node(y, y)`, `y ↦ node(z, z)` and so on, a few bindings are a term that
// nobody can write out (see `Parts`).

fn occurs(x: &Var, t: &Term, bindings: &BTreeMap<Var, Term>) -> bool {
    let mut parts: Parts = Parts::default();
    let mut stack = vec![t];
    while let Some(t) = stack.pop() {
        match walk(t, bindings) {
            Term::Var(y) => {
                if x == y {
                    return true;
                }
            }
            t if t.is_ground() || !parts.enter_bound(t, || ()) => {}
            Term::Ctor(_, args) | Term::Tup(args) => stack.extend(args.iter().rev()),
            Term::Asc(b) => stack.push(&b.0),
            Term::Int(_) | Term::Rat(_) | Term::Str(_) | Term::Name(_) | Term::End(..) | Term::Set(_) => {}
        }
    }
    false
}

/// The term, or the term a bound variable stands for, as an owned term.
fn walked(t: Term, bindings: &BTreeMap<Var, Term>) -> Term {
    if matches!(t, Term::Var(_)) { walk(&t, bindings).clone() } else { t }
}

/// Unifies the pairs of terms from left to right, depth first, binding a variable to the
/// other term as soon as it meets one.
fn unify(a: &Term, b: &Term, bindings: &mut BTreeMap<Var, Term>) -> bool {
    // The terms that `pairs` knows by their place in memory stay there: they are parts of `a`
    // and `b` or of a binding, and no binding is taken back.
    let mut pairs: Parts<usize> = Parts::default();
    let mut stack = vec![(a.clone(), b.clone())];
    while let Some((a, b)) = stack.pop() {
        let mut a = walked(a, bindings);
        let mut b = walked(b, bindings);
        if let (Term::Var(x), Term::Var(y)) = (&a, &b) {
            if x == y {
                continue;
            }
        }
        if let Term::Var(x) = &a {
            let x = x.clone();
            if occurs(&x, &b, bindings) {
                return false;
            }
            bindings.insert(x, b);
            continue;
        }
        if let Term::Var(y) = &b {
            let y = y.clone();
            if occurs(&y, &a, bindings) {
                return false;
            }
            bindings.insert(y, a);
            continue;
        }
        if !a.subterms().is_empty() {
            let below = b.subterms().as_ptr() as usize;
            if below == a.subterms().as_ptr() as usize && a.subterms().len() == b.subterms().len() {
                continue;
            }
            if !pairs.enter_bound(&a, || below) {
                continue;
            }
        }
        match (&mut a, &mut b) {
            (Term::Int(x), Term::Int(y)) => {
                if x != y {
                    return false;
                }
            }
            (Term::Str(x), Term::Str(y)) => {
                if x != y {
                    return false;
                }
            }
            (Term::Rat(x), Term::Rat(y)) => {
                if x != y {
                    return false;
                }
            }
            (Term::Name(x), Term::Name(y)) => {
                if x != y {
                    return false;
                }
            }
            // An end is a name of its own (§1.3, v0.13): equal only to the same end.
            (Term::End(x, p), Term::End(y, q)) => {
                if x != y || p != q {
                    return false;
                }
            }
            // A set value is an atomic constant for unification (§1.3): equal iff same elements,
            // which for canonical sets is structural equality.
            (Term::Set(x), Term::Set(y)) => {
                if x != y {
                    return false;
                }
            }
            (Term::Ctor(c, xs), Term::Ctor(d, ys)) => {
                if c.name != d.name || xs.len() != ys.len() {
                    return false;
                }
                stack.extend(xs.iter().cloned().zip(ys.iter().cloned()).rev());
            }
            (Term::Tup(xs), Term::Tup(ys)) => {
                if xs.len() != ys.len() {
                    return false;
                }
                stack.extend(xs.iter().cloned().zip(ys.iter().cloned()).rev());
            }
            _ => return false,
        }
    }
    true
}

fn resolve(t: &Term, bindings: &BTreeMap<Var, Term>) -> Term {
    enum Step<'a> {
        Visit(&'a Term),
        Build(&'a Term),
    }
    let mut parts: Parts = Parts::default();
    let mut known: HashMap<usize, Term> = HashMap::new();
    let mut steps = vec![Step::Visit(t)];
    let mut built: Vec<Term> = Vec::new();
    while let Some(step) = steps.pop() {
        match step {
            Step::Visit(t) => match walk(t, bindings) {
                t @ (Term::Ctor(_, args) | Term::Tup(args)) if !t.is_ground() => {
                    if !parts.enter_bound(t, || ()) {
                        if let Some(v) = known.get(&(args.as_ptr() as usize)) {
                            built.push(v.clone());
                            continue;
                        }
                    }
                    steps.push(Step::Build(t));
                    steps.extend(args.iter().rev().map(Step::Visit));
                }
                other => built.push(other.clone()),
            },
            Step::Build(t) => {
                let args = built.split_off(built.len() - t.subterms().len());
                let v = match t {
                    Term::Ctor(c, _) => Term::Ctor(c.clone(), args.into()),
                    _ => Term::Tup(args.into()),
                };
                if parts.is_long() {
                    known.insert(t.subterms().as_ptr() as usize, v.clone());
                }
                built.push(v);
            }
        }
    }
    built.pop().unwrap_or(Term::Int(Integer::ZERO))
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
        let sx = Term::Ctor(crate::term::Ctor { name: "s".into(), idx: 1 }, vec![x.clone()].into());
        assert!(mgu(&x, &sx).is_none());
    }

    #[test]
    fn mgu_is_idempotent() {
        // tup(x, y) = tup(y, 1) binds both to 1
        let a = Term::Tup(vec![v("x", 0), v("y", 1)].into());
        let b = Term::Tup(vec![v("y", 1), Term::int(1)].into());
        let s = mgu(&a, &b).unwrap();
        assert_eq!(s.apply(&a), Term::Tup(vec![Term::int(1), Term::int(1)].into()));
        for t in s.0.values() {
            assert!(t.is_ground());
        }
    }

    #[test]
    fn sets_unify_as_atoms() {
        let s1 = Term::set(vec![Term::int(1), Term::int(2)]);
        let s2 = Term::set(vec![Term::int(2), Term::int(1)]);
        let s3 = Term::set(vec![Term::int(1)]);
        assert!(mgu(&s1, &s2).unwrap().is_empty());
        assert!(mgu(&s1, &s3).is_none());
    }
}
