//! The core language of StreamLog: the abstract syntax of specification v0.8, §1, with the
//! operations every later stage shares: the canonical order `≺`, substitution, unification
//! with occurs check, fresh variants and continuation threading `▹`.
//!
//! Both concrete syntaxes lower into this crate's types; the checker, the reference machine
//! and the runtime consume them.

mod deep;
mod ids;
mod print;
mod proc;
mod program;
mod semantics;
mod subst;
mod term;

pub use deep::{DEEP_STACK, deep};
pub use ids::{Name, Supply, Symbol, TaskId, Var};
pub use print::{Printer, Style, program_to_string, value_to_string};
pub use proc::{Action, Actual, AllKind, Cap, Goal, Mapper, Proc, Query};
pub use program::{DataDecl, MEMBER, PredKind, PredSig, ProcClause, ProcSig, Program, PureClause};
pub use semantics::{ErrorValue, FutState, Label, Outcome};
pub use subst::{ParamSubst, Subst, freshen_proc, mgu, variant_proc_clause, variant_pure_clause};
pub use term::{Ctor, Mode, ParamTy, Term, Ty, canon_cmp};
