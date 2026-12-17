//! The instance of a call in a state (§1.7, §1.9, Lemma 10(b)).
//!
//! R-PROC and S-CALL take a fresh variant of a clause, and the types written in its binders
//! are those of the clause at the instance of the call. For a call in a state that instance
//! is closed (v0.10.1, erratum E1): the call is typed under closed contexts, so the types of
//! its arguments fix the instance. Types do not exist at run time, so the reference machine
//! keeps them beside the state: the types of a task's variables (`Task::var_types`), and,
//! during a search, those of the variables its branches bind ([`SearchTypes`]). No rule of
//! §3 reads them; the validator checks that they stay closed (§4.1).

use std::collections::BTreeMap;
use streamlog_core::{Infer, Name, Program, Symbol, Term, Ty, Var};

/// The types of the variables and names that the goals of one search may mention: those of
/// its query, from the task and the world, and those that S-EXISTS binds on the way.
#[derive(Clone, PartialEq, Eq, Hash, Debug, Default)]
pub struct SearchTypes {
    pub vars: BTreeMap<Var, Ty>,
    pub names: BTreeMap<Name, Ty>,
}

/// An instance substitution: each type parameter with its type.
pub type Sigma = Vec<((Symbol, bool), Ty)>;

/// The instance at which a call with the type parameters `params` is typed, found from its
/// arguments: each term with the parameter type it meets as written, and each future
/// capability with its payload type in the world. An instance the arguments leave open is
/// closed with `int`, which is name-free and so meets every constraint: any closed instance
/// types the step (Lemma 10(b)).
pub fn instance(
    prog: &Program,
    params: &[(Symbol, bool)],
    terms: &[(&Term, &Ty)],
    futs: &[(Ty, &Ty)],
    var_types: &BTreeMap<Var, Ty>,
    name_type: &dyn Fn(&Name) -> Option<Ty>,
) -> Sigma {
    let mut inf = Infer::new(&prog.datas);
    let sigma = inf.fresh_instance(params);
    // Pairs of a term and the type it must have, on a stack: a value may be deeper than the
    // thread's stack. A clash cannot happen in a well-typed state, and the validator would
    // report the state if it did.
    let mut work: Vec<(&Term, Ty)> = terms.iter().map(|(t, ty)| (*t, ty.instantiate(&sigma))).collect();
    for (payload, ty) in futs {
        let _ = inf.unify(payload, &ty.instantiate(&sigma));
    }
    while let Some((t, expected)) = work.pop() {
        match t {
            Term::Var(x) => {
                if let Some(ty) = var_types.get(x) {
                    let _ = inf.unify(ty, &expected);
                }
            }
            Term::Int(_) => {
                let _ = inf.require_numeric(&expected);
            }
            Term::Rat(_) => {
                let _ = inf.unify(&expected, &Ty::Rat);
            }
            Term::Str(_) => {
                let _ = inf.unify(&expected, &Ty::Str);
            }
            Term::Name(n) => {
                let ty = match n {
                    Name::Ext(c) => prog.ext_payload(c).map(|p| Ty::ch(p.clone())),
                    _ => name_type(n),
                };
                if let Some(ty) = ty {
                    let _ = inf.unify(&ty, &expected);
                }
            }
            Term::End(n, pole) => {
                if let Some(Ty::Ch(_, msg)) = name_type(n) {
                    let _ = inf.unify(&Ty::Ch(pole.ends(), msg), &expected);
                }
            }
            Term::Ctor(c, args) => {
                if let Some((decl, _, arg_tys)) = prog.ctor(&c.name) {
                    let inner = inf.fresh_instance(&decl.params);
                    let own = Ty::Data(decl.name.clone(), inner.iter().map(|(_, t)| t.clone()).collect());
                    let _ = inf.unify(&own, &expected);
                    work.extend(args.iter().zip(arg_tys.iter().map(|t| t.instantiate(&inner))));
                }
            }
            Term::Set(elems) => {
                let elem = inf.fresh(true, false);
                let _ = inf.unify(&Ty::set(elem.clone()), &expected);
                work.extend(elems.iter().map(|e| (e, elem.clone())));
            }
            Term::Asc(b) => {
                let _ = inf.unify(&b.1, &expected);
                work.push((&b.0, b.1.clone()));
            }
            Term::Tup(_) => {}
        }
    }
    inf.read_literals();
    inf.close_with_int();
    sigma.into_iter().map(|(p, t)| (p, inf.resolve(&t))).collect()
}
