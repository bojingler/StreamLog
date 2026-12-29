//! Which sets a pure clause may hand over to a built-in that changes them (`streamlog_core::Builtin::changes`).
//!
//! `set::insert(X, A, B)` copies `A` if anything can still read it, and otherwise makes `B` of its elements. A
//! value stands at a place of the table of the store (`store`), and cells and registers name the place. The search may
//! take the value out of it if nothing it will still do reads one that does. Two things have to be known:
//!
//! - *What comes back.* Backtracking returns to a choice point, and that sees the values that were there when it was
//!   made and no others: the table is cut back to what it was. So a value that is newer than the newest choice point is
//!   seen by nobody but the branch at hand. The search looks at that when it is there (`Search::floor`).
//! - *What goes on.* That is what this module finds out before the program runs. A variable is *sole* if, where it
//!   is read, no other variable, no term and no argument of the branch names the place of its value.
//!
//! A variable is sole if its value was made for it alone, and it is read once in its clause:
//!
//! - the value of a built-in, a row of a table and an element that `member` gives stand at a new place;
//! - a `−` argument of a call is as good as what each clause of the predicate binds it to: the value of a
//!   built-in, a variable that is sole, or a `−` argument of another call, each time the only occurrence of the parameter;
//! - a `+` parameter is as good as the arguments of all calls in the program: each a variable that is sole, or a
//!   term of the clause. (The values of a query of a process are older than every choice point.)
//!
//! What was a part of a term is never sole, since a term names the cells of its variables, and may itself be named anywhere.
//! These conditions refer to each other, as do the predicates of a recursion: all parameters are taken to be sole at first,
//! and those that are not are struck out until nothing changes. What is left is the greatest solution, and it is right
//! by induction over the steps of a search: the first place named twice would have been so by one of these uses.
//!
//! That a value is not named twice in the store does not say that nobody else holds the set: another task, a message or the
//! bulk engine may. That is for the count of its references to say, when the elements are taken.
//!
//! The implementations of KL1 had the same aim with a mark on every reference, kept while the program ran (Chikayama and Kimura,
//! *Multiple Reference Management in Flat GHC*, 1987); `docs/credits.md` has the references.

use crate::code::PredIx;
use crate::ops::{Asked, Callee, Operand, Step, each_operand};
use streamlog_core::Kind;

/// Where the value of a variable comes from.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum Origin {
    /// Made for it.
    New,
    /// This parameter of the predicate, `+` in a clause of it, `−` where it is called.
    Of(PredIx, usize),
    /// Something else may name it.
    Other,
}

/// What a clause does with its variables.
struct Uses {
    /// How often each occurs in the steps, where it gets its value included.
    count: Vec<u32>,
    origin: Vec<Origin>,
}

/// A clause of a predicate: which parameters are `+`, and the steps.
#[derive(Clone, Copy)]
pub struct Clause<'c> {
    pub pred: PredIx,
    pub ins: &'c [bool],
    pub steps: &'c [Step],
    pub vars: usize,
}

/// For every parameter of every predicate, whether it is sole.
pub struct Sole(Vec<Vec<bool>>);

impl Uses {
    fn new(clause: Clause) -> Uses {
        let mut count = vec![0u32; clause.vars];
        for step in clause.steps {
            each_operand(step, &mut |v, _| count[v] += 1);
        }
        let mut origin = vec![Origin::Other; clause.vars];
        for (i, _) in clause.ins.iter().enumerate().filter(|(_, is_in)| **is_in) {
            origin[i] = Origin::Of(clause.pred, i);
        }
        let mut uses = Uses { count, origin };
        for step in clause.steps {
            match step {
                Step::Builtin(_, _, Some(v)) => uses.origin[*v] = Origin::New,
                // The other name of a variable that is not read again.
                Step::Move(v, Operand::Var(w)) => uses.origin[*v] = uses.of(*w, clause.ins.len()),
                // A term of the code stands at no place.
                Step::Move(v, Operand::Tree(..)) => uses.origin[*v] = Origin::New,
                Step::Call(asked) => {
                    for (i, arg) in asked.args.iter().enumerate() {
                        if let Operand::New(v) = arg {
                            uses.origin[*v] = result(asked, i);
                        }
                    }
                }
                _ => {}
            }
        }
        uses
    }

    /// Where the value comes from that is read at the one place where the variable is read; [`Origin::Other`] if there are more.
    /// The first `params` variables are the parameters, which have their values from the start.
    fn of(&self, v: usize, params: usize) -> Origin {
        let once = if v < params { 1 } else { 2 };
        if self.count[v] == once { self.origin[v] } else { Origin::Other }
    }
}

/// What a call binds a variable to that is its argument there.
fn result(asked: &Asked, i: usize) -> Origin {
    match asked.callee {
        Callee::Pred(p) => Origin::Of(p, i),
        // An element of a set (`member`).
        Callee::Builtin(_) => Origin::New,
    }
}

/// What the `−` parameter `v` of a clause is bound to by a step, the only one in which it occurs.
fn bound(uses: &Uses, params: usize, step: &Step, v: usize) -> Origin {
    let is_v = |o: &Operand| matches!(o, Operand::Var(w) if *w == v);
    match step {
        Step::Builtin(b, args, None) if b.kind == Kind::Functional && args.last().is_some_and(is_v) => {
            Origin::New
        }
        Step::Call(asked) => asked.args.iter().position(is_v).map_or(Origin::Other, |i| result(asked, i)),
        Step::Unify(x, y) => match if is_v(x) { y } else { x } {
            Operand::Var(w) => uses.of(*w, params),
            Operand::Tree(..) => Origin::New,
            _ => Origin::Other,
        },
        _ => Origin::Other,
    }
}

impl Sole {
    /// `ins`: of all predicates which parameters are `+`. One without clauses is a table: every row gives new values.
    pub fn new(clauses: &[Clause], ins: &[Vec<bool>]) -> Sole {
        let mut sole = Sole(ins.iter().map(|ins| vec![true; ins.len()]).collect());
        // Which parameter is no better than what: found once, then struck out until nothing changes.
        let mut needs: Vec<((PredIx, usize), Origin)> = Vec::new();
        for clause in clauses {
            let (uses, params) = (Uses::new(*clause), clause.ins.len());
            for v in (0..params).filter(|v| !clause.ins[*v]) {
                let of = |step: &Step| {
                    let mut occurs = false;
                    each_operand(step, &mut |w, _| occurs |= w == v);
                    occurs.then(|| bound(&uses, params, step, v))
                };
                let once = uses.count[v] == 1;
                let origin = once.then(|| clause.steps.iter().find_map(of)).flatten();
                needs.push(((clause.pred, v), origin.unwrap_or(Origin::Other)));
            }
            for step in clause.steps {
                let (Step::Call(asked) | Step::Not(asked) | Step::Agg { atom: asked, .. }) = step else {
                    continue;
                };
                let Callee::Pred(q) = asked.callee else { continue };
                // What it binds is as good as the clauses of `q` make it, and a term of the code stands at no place.
                for (i, arg) in asked.args.iter().enumerate().filter(|(i, _)| ins[q as usize][*i]) {
                    match arg {
                        Operand::Var(v) => needs.push(((q, i), uses.of(*v, params))),
                        Operand::New(_) => needs.push(((q, i), Origin::Other)),
                        Operand::Tree(..) => {}
                    }
                }
            }
        }
        // By what they need: each parameter that is struck out is looked at once.
        let mut struck: Vec<(PredIx, usize)> = Vec::new();
        let mut needed_by = std::collections::HashMap::<_, Vec<_>>::new();
        for (param, origin) in needs {
            match origin {
                Origin::New => {}
                Origin::Of(p, i) => needed_by.entry((p, i)).or_default().push(param),
                Origin::Other => struck.push(param),
            }
        }
        while let Some((p, i)) = struck.pop() {
            if std::mem::replace(&mut sole.0[p as usize][i], false) {
                struck.extend(needed_by.remove(&(p, i)).unwrap_or_default());
            }
        }
        sole
    }

    /// For each step of the clause the arguments whose values it may take, a bit for each.
    pub fn spent(&self, clause: Clause) -> Vec<u8> {
        let mut spent = vec![0; clause.steps.len()];
        let changes = |step: &Step| if let Step::Builtin(b, ..) = step { b.changes() } else { 0 };
        if clause.steps.iter().all(|step| changes(step) == 0) {
            return spent;
        }
        let uses = Uses::new(clause);
        for (spent, step) in spent.iter_mut().zip(clause.steps) {
            let Step::Builtin(_, args, _) = step else { continue };
            for (i, arg) in args.iter().enumerate().filter(|(i, _)| changes(step) >> i & 1 == 1) {
                let Operand::Var(v) = arg else { continue };
                let sole = match uses.of(*v, clause.ins.len()) {
                    Origin::New => true,
                    Origin::Of(p, i) => self.0[p as usize][i],
                    Origin::Other => false,
                };
                *spent |= u8::from(sole) << i;
            }
        }
        spent
    }
}
