//! Type inference with unknowns (specification v0.10, §1.9, §2.2, §2.7).
//!
//! A term can have several types: `nil` has the type `list(τ)` for every `τ`, `{}` the type
//! `set(τ)` for every name-free `τ`, and an integer literal the types `int` and `rat`. A
//! call of a predicate with type parameters, or of a built-in, is typed at an instance of
//! its signature. The checker and the KL1 front-end find these types and instances by
//! unification: every choice the rules leave open starts as an unknown ([`Ty::Meta`]), and
//! the rules relate types by equations only (§2.7), so a most general solution exists and
//! unification finds it.
//!
//! Two kinds of unknowns carry a constraint. An unknown that stands for a name-free type
//! (the element type of a set, a name-free parameter `⋄α` of a callee) may only be bound to
//! a name-free type. An unknown that stands for the type of an integer literal may only be
//! bound to `int` or `rat`. [`Infer::read_literals`] binds the literal unknowns that are
//! still open to `int`: the one convention of §2.7.

use crate::ids::Symbol;
use crate::program::DataDecl;
use crate::term::Ty;
use std::collections::BTreeSet;

/// Why two types could not be made equal, or a constraint not met.
#[derive(Clone, PartialEq, Eq, Debug)]
pub enum Clash {
    /// The two types differ.
    Mismatch(Ty, Ty),
    /// The type must be name-free and is not (§1.2).
    NotNameFree(Ty),
    /// The type of an integer literal is neither `int` nor `rat` (§2.2, (lit)).
    NotNumeric(Ty),
}

#[derive(Clone, Debug)]
enum Slot {
    Free { name_free: bool, numeric: bool },
    Bound(Ty),
}

/// The unknowns of one unit (§2.7) and the solution found so far.
pub struct Infer<'p> {
    datas: &'p [DataDecl],
    /// The data declarations whose constructor argument types are name-free whenever the
    /// type arguments are (§1.2).
    nf_decls: BTreeSet<Symbol>,
    slots: Vec<Slot>,
}

/// The data declarations whose instances at name-free arguments are name-free: the greatest
/// set such that no constructor argument type contains `ch`, `fut`, or an instance of a
/// declaration outside the set. The parameters of the declaration count as name-free, since
/// they stand for the arguments.
pub fn name_free_decls(datas: &[DataDecl]) -> BTreeSet<Symbol> {
    fn ok(t: &Ty, set: &BTreeSet<Symbol>) -> bool {
        match t {
            Ty::Int | Ty::Rat | Ty::Str | Ty::Param(..) | Ty::Meta(_) => true,
            Ty::Ch(..) | Ty::Fut(_) => false,
            Ty::Set(t) => ok(t, set),
            Ty::Data(d, args) => set.contains(d) && args.iter().all(|t| ok(t, set)),
        }
    }
    let mut set: BTreeSet<Symbol> = datas.iter().map(|d| d.name.clone()).collect();
    loop {
        let before = set.len();
        for d in datas {
            if set.contains(&d.name) && !d.alts.iter().all(|(_, tys)| tys.iter().all(|t| ok(t, &set))) {
                set.remove(&d.name);
            }
        }
        if set.len() == before {
            return set;
        }
    }
}

impl<'p> Infer<'p> {
    pub fn new(datas: &'p [DataDecl]) -> Infer<'p> {
        Infer { datas, nf_decls: name_free_decls(datas), slots: Vec::new() }
    }

    pub fn datas(&self) -> &'p [DataDecl] {
        self.datas
    }

    /// A new unknown.
    pub fn fresh(&mut self, name_free: bool, numeric: bool) -> Ty {
        self.slots.push(Slot::Free { name_free: name_free || numeric, numeric });
        Ty::Meta(self.slots.len() as u32 - 1)
    }

    /// The type with the bound unknowns at its top replaced.
    pub fn shallow(&self, t: &Ty) -> Ty {
        let mut t = t.clone();
        while let Ty::Meta(m) = t {
            match &self.slots[m as usize] {
                Slot::Bound(u) => t = u.clone(),
                Slot::Free { .. } => break,
            }
        }
        t
    }

    /// The type with every bound unknown replaced.
    pub fn resolve(&self, t: &Ty) -> Ty {
        t.map(&mut |u| match u {
            Ty::Meta(_) => match self.shallow(u) {
                Ty::Meta(m) => Some(Ty::Meta(m)),
                v => Some(self.resolve(&v)),
            },
            _ => None,
        })
    }

    /// Whether an unknown is left in the type.
    pub fn is_open(&self, t: &Ty) -> bool {
        self.resolve(t).any(&mut |u| matches!(u, Ty::Meta(_)))
    }

    /// Whether the unknown is constrained to the types of an integer literal.
    pub fn is_numeric(&self, t: &Ty) -> bool {
        matches!(self.shallow(t), Ty::Meta(m) if matches!(self.slots[m as usize], Slot::Free { numeric: true, .. }))
    }

    fn occurs(&self, m: u32, t: &Ty) -> bool {
        self.resolve(t).any(&mut |u| *u == Ty::Meta(m))
    }

    fn bind(&mut self, m: u32, t: Ty) -> Result<(), Clash> {
        let Slot::Free { name_free, numeric } = self.slots[m as usize] else {
            unreachable!("only a free unknown is bound")
        };
        if let Ty::Meta(n) = t {
            if let Slot::Free { name_free: nf, numeric: num } = &mut self.slots[n as usize] {
                *nf |= name_free;
                *num |= numeric;
            }
            self.slots[m as usize] = Slot::Bound(t);
            return Ok(());
        }
        if self.occurs(m, &t) {
            return Err(Clash::Mismatch(Ty::Meta(m), self.resolve(&t)));
        }
        self.slots[m as usize] = Slot::Bound(t.clone());
        if numeric && !matches!(t, Ty::Int | Ty::Rat) {
            return Err(Clash::NotNumeric(self.resolve(&t)));
        }
        if name_free {
            self.require_name_free(&t)?;
        }
        Ok(())
    }

    /// Makes the two types equal.
    pub fn unify(&mut self, a: &Ty, b: &Ty) -> Result<(), Clash> {
        let mismatch = |me: &Infer<'_>| Clash::Mismatch(me.resolve(a), me.resolve(b));
        let (x, y) = (self.shallow(a), self.shallow(b));
        match (&x, &y) {
            (Ty::Meta(m), Ty::Meta(n)) if m == n => Ok(()),
            (Ty::Meta(m), _) => self.bind(*m, y),
            (_, Ty::Meta(n)) => self.bind(*n, x),
            (Ty::Int, Ty::Int) | (Ty::Rat, Ty::Rat) | (Ty::Str, Ty::Str) => Ok(()),
            (Ty::Param(p, i), Ty::Param(q, j)) if p == q && i == j => Ok(()),
            (Ty::Ch(e, xs), Ty::Ch(f, ys)) if e == f && xs.len() == ys.len() => {
                for (s, t) in xs.iter().zip(ys) {
                    self.unify(s, t).map_err(|e| match e {
                        Clash::Mismatch(..) => mismatch(self),
                        other => other,
                    })?;
                }
                Ok(())
            }
            (Ty::Fut(s), Ty::Fut(t)) | (Ty::Set(s), Ty::Set(t)) => self.unify(s, t).map_err(|e| match e {
                Clash::Mismatch(..) => mismatch(self),
                other => other,
            }),
            (Ty::Data(d, xs), Ty::Data(e, ys)) if d == e && xs.len() == ys.len() => {
                for (s, t) in xs.iter().zip(ys) {
                    self.unify(s, t).map_err(|e| match e {
                        Clash::Mismatch(..) => mismatch(self),
                        other => other,
                    })?;
                }
                Ok(())
            }
            _ => Err(mismatch(self)),
        }
    }

    /// Requires the type to be name-free (§1.2): an unknown in it is constrained to
    /// name-free types.
    pub fn require_name_free(&mut self, t: &Ty) -> Result<(), Clash> {
        let top = t.clone();
        self.name_free_inner(t).map_err(|()| Clash::NotNameFree(self.resolve(&top)))
    }

    fn name_free_inner(&mut self, t: &Ty) -> Result<(), ()> {
        match self.shallow(t) {
            Ty::Meta(m) => {
                if let Slot::Free { name_free, .. } = &mut self.slots[m as usize] {
                    *name_free = true;
                }
                Ok(())
            }
            Ty::Int | Ty::Rat | Ty::Str | Ty::Param(_, true) => Ok(()),
            Ty::Param(_, false) | Ty::Ch(..) | Ty::Fut(_) => Err(()),
            Ty::Set(e) => self.name_free_inner(&e),
            Ty::Data(d, args) => {
                if !self.nf_decls.contains(&d) {
                    return Err(());
                }
                args.iter().try_for_each(|a| self.name_free_inner(a))
            }
        }
    }

    /// Requires the type to be one of an integer literal: `int` or `rat`.
    pub fn require_numeric(&mut self, t: &Ty) -> Result<(), Clash> {
        match self.shallow(t) {
            Ty::Meta(m) => {
                if let Slot::Free { name_free, numeric } = &mut self.slots[m as usize] {
                    *name_free = true;
                    *numeric = true;
                }
                Ok(())
            }
            Ty::Int | Ty::Rat => Ok(()),
            other => Err(Clash::NotNumeric(self.resolve(&other))),
        }
    }

    /// Reads the integer literals whose type is still open at `int` (§2.7, the one
    /// convention): every unknown constrained to the types of a literal is bound to `int`.
    pub fn read_literals(&mut self) {
        for slot in &mut self.slots {
            if let Slot::Free { numeric: true, .. } = slot {
                *slot = Slot::Bound(Ty::Int);
            }
        }
    }

    /// Binds every unknown that is still open to `int`. Used where any instance will do
    /// (Lemma 10(b)): `int` is name-free, so it meets every constraint.
    pub fn close_with_int(&mut self) {
        for slot in &mut self.slots {
            if let Slot::Free { .. } = slot {
                *slot = Slot::Bound(Ty::Int);
            }
        }
    }

    /// Whether the type is name-free (§1.2), for a type without unknowns; an open unknown
    /// counts as name-free if it is constrained to be.
    pub fn name_free(&self, t: &Ty) -> bool {
        match self.shallow(t) {
            Ty::Meta(m) => matches!(self.slots[m as usize], Slot::Free { name_free: true, .. }),
            Ty::Int | Ty::Rat | Ty::Str => true,
            Ty::Param(_, nf) => nf,
            Ty::Ch(..) | Ty::Fut(_) => false,
            Ty::Set(e) => self.name_free(&e),
            Ty::Data(d, args) => self.nf_decls.contains(&d) && args.iter().all(|a| self.name_free(a)),
        }
    }

    /// The data declaration of a name.
    pub fn data(&self, d: &Symbol) -> Option<&'p DataDecl> {
        self.datas.iter().find(|decl| &decl.name == d)
    }

    /// A fresh instance of a declaration's parameters: one unknown per parameter, constrained
    /// to name-free types for a marked one (§1.9).
    pub fn fresh_instance(&mut self, params: &[(Symbol, bool)]) -> Vec<((Symbol, bool), Ty)> {
        params.iter().map(|p| (p.clone(), self.fresh(p.1, false))).collect()
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::program::prelude;

    #[test]
    fn literals_are_read_at_int_unless_rat_is_forced() {
        let datas = prelude();
        let mut inf = Infer::new(&datas);
        let lit = inf.fresh(false, true);
        let elem = inf.fresh(true, false);
        inf.unify(&elem, &lit).unwrap();
        inf.read_literals();
        assert_eq!(inf.resolve(&elem), Ty::Int);

        let mut inf = Infer::new(&datas);
        let lit = inf.fresh(false, true);
        inf.unify(&lit, &Ty::Rat).unwrap();
        inf.read_literals();
        assert_eq!(inf.resolve(&lit), Ty::Rat);

        let mut inf = Infer::new(&datas);
        let lit = inf.fresh(false, true);
        assert!(matches!(inf.unify(&lit, &Ty::Str), Err(Clash::NotNumeric(_))));
        let lit = inf.fresh(false, true);
        let param = Ty::Param(Symbol::new("α"), true);
        assert!(matches!(inf.unify(&lit, &param), Err(Clash::NotNumeric(_)))); // N37
    }

    #[test]
    fn name_free_unknowns_reject_channels_and_unmarked_parameters() {
        let datas = prelude();
        let mut inf = Infer::new(&datas);
        let m = inf.fresh(true, false);
        assert!(matches!(inf.unify(&m, &Ty::ch(Ty::Int)), Err(Clash::NotNameFree(_)))); // N14
        let m = inf.fresh(true, false);
        assert!(inf.unify(&m, &Ty::list(Ty::Param(Symbol::new("α"), false))).is_err()); // N26
        let m = inf.fresh(true, false);
        assert!(inf.unify(&m, &Ty::list(Ty::Param(Symbol::new("α"), true))).is_ok()); // N27
        let n = inf.fresh(false, false);
        let m = inf.fresh(true, false);
        inf.unify(&m, &Ty::list(n.clone())).unwrap();
        assert!(inf.unify(&n, &Ty::fut(Ty::Int)).is_err(), "the constraint reaches the argument");
    }
}
