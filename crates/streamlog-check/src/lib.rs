//! Well-formedness and the static semantics of StreamLog (specification §1.2, §1.6, §2,
//! §3.6): a program that passes [`check_program`] satisfies the standing hypotheses of §4.

mod eligible;
mod typing;

pub use eligible::{gpu_eligible, reach};
pub use typing::{Caps, Checker, Delta, Gamma, Obligations, cap_name, ground, mark_ground, mark_unify};

use std::collections::{BTreeMap, BTreeSet};
use std::fmt;
use streamlog_core::{Cap, Mode, ParamTy, Program, Symbol, Term, Ty};

/// A rejection of a program: where it was found and why.
#[derive(Clone, PartialEq, Eq, Debug)]
pub struct CheckError {
    pub place: String,
    pub msg: String,
}

impl fmt::Display for CheckError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "{}: {}", self.place, self.msg)
    }
}

impl std::error::Error for CheckError {}

/// Name-free types (§1.2): neither `ch(·)` nor `fut(·)` occurs in the type or in the
/// constructor signatures of any data type reachable from it.
pub fn name_free(prog: &Program, ty: &Ty) -> bool {
    fn go(prog: &Program, ty: &Ty, seen: &mut BTreeSet<Symbol>) -> bool {
        match ty {
            Ty::Int | Ty::Str => true,
            Ty::Ch(_) | Ty::Fut(_) => false,
            Ty::Set(t) => go(prog, t, seen),
            Ty::Data(d) => {
                if !seen.insert(d.clone()) {
                    return true;
                }
                match prog.data(d) {
                    Some(decl) => decl.alts.iter().all(|(_, tys)| tys.iter().all(|t| go(prog, t, seen))),
                    None => false,
                }
            }
        }
    }
    go(prog, ty, &mut BTreeSet::new())
}

/// The inhabited data types (§1.2): the least set such that `δ` is inhabited if it has a
/// constant, or a constructor all of whose argument types are inhabited. Base types and
/// set types are always inhabited. The definition is applied to name-free types; channel
/// and future types are treated as uninhabited, since no name exists in the empty world.
fn inhabited_datas(prog: &Program) -> BTreeSet<Symbol> {
    fn inhabited(ty: &Ty, known: &BTreeSet<Symbol>) -> bool {
        match ty {
            Ty::Int | Ty::Str | Ty::Set(_) => true,
            Ty::Ch(_) | Ty::Fut(_) => false,
            Ty::Data(d) => known.contains(d),
        }
    }
    let mut known = BTreeSet::new();
    loop {
        let before = known.len();
        for decl in &prog.datas {
            if decl.alts.iter().any(|(_, tys)| tys.iter().all(|t| inhabited(t, &known))) {
                known.insert(decl.name.clone());
            }
        }
        if known.len() == before {
            return known;
        }
    }
}

/// External types (§1.2): name-free and inhabited. Every value of an external type is
/// typable in the empty world, and at least one exists.
pub fn external(prog: &Program, ty: &Ty) -> bool {
    let known = inhabited_datas(prog);
    let inhabited = match ty {
        Ty::Int | Ty::Str | Ty::Set(_) => true,
        Ty::Ch(_) | Ty::Fut(_) => false,
        Ty::Data(d) => known.contains(d),
    };
    name_free(prog, ty) && inhabited
}

/// Every type written in the program is well-formed: data types are declared and set
/// element types are name-free (§1.2).
fn type_ok(prog: &Program, ty: &Ty) -> Result<(), String> {
    match ty {
        Ty::Int | Ty::Str => Ok(()),
        Ty::Data(d) if prog.data(d).is_some() => Ok(()),
        Ty::Data(d) => Err(format!("the data type `{d}` is not declared")),
        Ty::Ch(t) | Ty::Fut(t) => type_ok(prog, t),
        Ty::Set(t) => {
            type_ok(prog, t)?;
            if name_free(prog, t) {
                Ok(())
            } else {
                Err(format!(
                    "`set({t})`: the element type of a set must be name-free (§1.2); use a data type such as a list for channels or futures"
                ))
            }
        }
    }
}

fn types_in_proc(p: &streamlog_core::Proc, out: &mut Vec<Ty>) {
    use streamlog_core::Proc;
    match p {
        Proc::Nil => {}
        Proc::Act(_, rest) => types_in_proc(rest, out),
        Proc::If(_, a, b) | Proc::Par(a, b) => {
            types_in_proc(a, out);
            types_in_proc(b, out);
        }
        Proc::NewChan(_, ty, _, rest) | Proc::NewFut(_, ty, rest) | Proc::Exists(_, ty, rest) => {
            out.push(ty.clone());
            types_in_proc(rest, out);
        }
    }
}

fn types_in_goal(g: &streamlog_core::Goal, out: &mut Vec<Ty>) {
    use streamlog_core::Goal;
    match g {
        Goal::True => {}
        Goal::Unify(_, _, rest) | Goal::Call(_, rest) => types_in_goal(rest, out),
        Goal::Exists(_, ty, rest) => {
            out.push(ty.clone());
            types_in_goal(rest, out);
        }
    }
}

/// Checks that a program is well-formed and well-typed (§1.6, §2): the standing hypotheses
/// of §4. Every error found is reported. Runs on a stack that holds the deepest program
/// the parsers accept (`streamlog_core::deep`).
pub fn check_program(prog: &Program) -> Result<(), Vec<CheckError>> {
    streamlog_core::deep(|| check(prog))
}

fn check(prog: &Program) -> Result<(), Vec<CheckError>> {
    let mut errors = Vec::new();
    let mut fail = |place: String, msg: String| errors.push(CheckError { place, msg });
    let checker = Checker::new(prog);
    let delta0 = prog.delta0();

    // Declarations.
    let mut ctors = BTreeSet::new();
    for decl in &prog.datas {
        for (alt, tys) in &decl.alts {
            if !ctors.insert(alt.clone()) {
                fail(
                    format!("data {}", decl.name),
                    format!("the constructor `{alt}` is declared more than once"),
                );
            }
            for ty in tys {
                if let Err(msg) = type_ok(prog, ty) {
                    fail(format!("data {}", decl.name), msg);
                }
            }
        }
    }
    for (c, payload) in &prog.ext {
        if let Err(msg) = type_ok(prog, payload) {
            fail(format!("ext {c}"), msg);
        } else if !external(prog, payload) {
            fail(
                format!("ext {c}"),
                format!(
                    "the payload type {payload} of an environment channel must be external: name-free and inhabited (§1.2, §1.6)"
                ),
            );
        }
    }
    for (p, sig) in &prog.preds {
        for (_, ty) in &sig.params {
            if let Err(msg) = type_ok(prog, ty) {
                fail(format!("signature of {p}"), msg);
            }
        }
        if sig.params.is_empty() {
            fail(format!("signature of {p}"), "a predicate has at least one parameter".into());
        }
    }
    for (q, sig) in &prog.procs {
        for param in &sig.params {
            let (ParamTy::Val(_, ty) | ParamTy::Prom(ty)) = param;
            if let Err(msg) = type_ok(prog, ty) {
                fail(format!("signature of {q}"), msg);
            }
        }
        if sig.params.is_empty() {
            fail(format!("signature of {q}"), "a procedure has at least one parameter".into());
        }
    }

    // Tables: rows of constants of the declared column types (§1.6).
    for (p, rows) in &prog.tables {
        let Some(sig) = prog.preds.get(p) else { continue };
        for row in rows {
            let place = format!("table {p}");
            if row.len() != sig.params.len() {
                fail(place, format!("a row has {} column(s), expected {}", row.len(), sig.params.len()));
                continue;
            }
            for (cell, (_, ty)) in row.iter().zip(&sig.params) {
                let constant = matches!(cell, Term::Int(_) | Term::Str(_))
                    || matches!(cell, Term::Ctor(_, args) if args.is_empty());
                if !constant {
                    fail(
                        place.clone(),
                        format!(
                            "`{cell}` is not a constant: rows consist of literals and nullary constructors (§1.6)"
                        ),
                    );
                } else if let Err(msg) = checker.check(&Gamma::new(), &Delta::new(), cell, ty) {
                    fail(place.clone(), msg);
                }
            }
        }
    }

    // Pure clauses: well-typed and well-moded (§2.4), under the empty `Δ`.
    for (p, clauses) in &prog.clauses {
        let Some(sig) = prog.preds.get(p) else {
            fail(format!("clause of {p}"), "the head symbol is not declared by `pred` (§1.6)".into());
            continue;
        };
        for (i, clause) in clauses.iter().enumerate() {
            let place = format!("clause {} of {p}", i + 1);
            if clause.params.len() != sig.params.len()
                || clause.params.iter().collect::<BTreeSet<_>>().len() != clause.params.len()
            {
                fail(
                    place,
                    "the head is not a linear list of the declared number of parameters (§1.6)".into(),
                );
                continue;
            }
            let mut body_types = Vec::new();
            types_in_goal(&clause.body, &mut body_types);
            if let Some(msg) = body_types.iter().find_map(|t| type_ok(prog, t).err()) {
                fail(place, msg);
                continue;
            }
            let mut gamma = Gamma::new();
            let mut obligations = Obligations::new();
            for (y, (mode, ty)) in clause.params.iter().zip(&sig.params) {
                gamma.insert(y.clone(), (ty.clone(), *mode == Mode::In));
                if *mode == Mode::Out {
                    obligations.insert(y.clone());
                }
            }
            if let Err(msg) = checker.goal(&obligations, &gamma, &Delta::new(), &clause.body) {
                fail(place, msg);
            }
        }
    }

    // Procedures: exactly one clause, sequential, well-typed under `Δ₀` (§1.6, §2.5).
    for (q, sig) in &prog.procs {
        let clauses = prog.proc_clauses.get(q).map(Vec::as_slice).unwrap_or(&[]);
        let [clause] = clauses else {
            fail(
                format!("procedure {q}"),
                format!("a procedure has exactly one clause; `{q}` has {} (§1.6)", clauses.len()),
            );
            continue;
        };
        let place = format!("clause of {q}");
        if clause.params.len() != sig.params.len()
            || clause.params.iter().collect::<BTreeSet<_>>().len() != clause.params.len()
        {
            fail(place, "the head is not a linear list of the declared number of parameters (§1.6)".into());
            continue;
        }
        if !clause.body.is_sequential() {
            fail(place, "a procedure body is a sequential process: it contains no `|` (§1.6)".into());
            continue;
        }
        let mut body_types = Vec::new();
        types_in_proc(&clause.body, &mut body_types);
        if let Some(msg) = body_types.iter().find_map(|t| type_ok(prog, t).err()) {
            fail(place, msg);
            continue;
        }
        let mut gamma = Gamma::new();
        let mut obligations = Obligations::new();
        let mut pv = BTreeMap::new();
        for (y, param) in clause.params.iter().zip(&sig.params) {
            match param {
                ParamTy::Val(mode, ty) => {
                    gamma.insert(y.clone(), (ty.clone(), *mode == Mode::In));
                    if *mode == Mode::Out {
                        obligations.insert(y.clone());
                    }
                }
                ParamTy::Prom(ty) => {
                    pv.insert(y.clone(), ty.clone());
                }
            }
        }
        match checker.proc(&obligations, &gamma, &delta0, &pv, &clause.body) {
            Err(msg) => fail(place, msg),
            Ok(used) => {
                // Π₀ is exactly the promise parameters: none may be left over.
                for y in pv.keys() {
                    if !used.contains_key(&Cap::Var(y.clone())) {
                        fail(
                            place.clone(),
                            format!(
                                "the promise parameter `{y}` is never bound or passed on: `Π` must be empty at `0` (end)"
                            ),
                        );
                    }
                }
            }
        }
    }

    // The initial process: ∅;·;Δ₀;∅ ⊢ P₀.
    let mut main_types = Vec::new();
    types_in_proc(&prog.main, &mut main_types);
    if let Some(msg) = main_types.iter().find_map(|t| type_ok(prog, t).err()) {
        fail("main".into(), msg);
    } else {
        match checker.proc(&Obligations::new(), &Gamma::new(), &delta0, &BTreeMap::new(), &prog.main) {
            Err(msg) => fail("main".into(), msg),
            Ok(used) if !used.is_empty() => {
                let names: Vec<String> = used.keys().map(cap_name).collect();
                fail(
                    "main".into(),
                    format!(
                        "the initial process uses write capabilities it does not own: {}",
                        names.join(", ")
                    ),
                );
            }
            Ok(_) => {}
        }
    }

    if errors.is_empty() { Ok(()) } else { Err(errors) }
}
