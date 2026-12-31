//! The core language of StreamLog: the abstract syntax of specification v0.10, §1, with the
//! operations every later stage shares: the canonical order `≺`, substitution, unification
//! with occurs check, fresh variants and continuation threading `▹`.
//!
//! Both concrete syntaxes lower into this crate's types; the checker, the reference machine
//! and the runtime consume them.

mod builtin;
mod deep;
pub mod hash;
mod ids;
mod infer;
mod int;
pub mod notation;
mod print;
mod proc;
mod program;
pub mod ranks;
mod rat;
mod semantics;
mod sets;
mod subst;
mod table;
mod term;
mod text;
pub mod threads;

pub use builtin::{
    BUILTINS, Builtin, Completions, IntOp, Kind, MEMBER, RESERVED_NAMESPACES, Slot, Small, builtin, cons,
    in_reserved_namespace, is_builtin_symbol, list, namespace, nil, no_such_builtin,
};
pub use deep::{DEEP_STACK, deep};
pub use ids::{Name, Supply, Symbol, TaskId, Var};
pub use infer::{Clash, Infer, name_free_decls};
pub use int::Integer;
pub use print::{
    ANONYMOUS, Printer, Style, atoms_to_string, canonical_to_string, expansion_to_string, param_to_string,
    program_to_string, quoted, value_to_string,
};
pub use proc::{
    Action, Actual, AggKind, Aggregate, AllKind, Cap, Goal, Instantiate, Mapper, Part, Proc, Query, Strip,
};
pub use program::{
    DataDecl, Include, PRELUDE_CTORS, PRELUDE_TYPES, PredKind, PredSig, ProcClause, ProcSig, Program,
    PureClause, Rows, Sources, Spot, TableFile, WrittenBody, WrittenClause, prelude,
};
pub use rat::{Number, Rational, gcd};
pub use semantics::{ErrorValue, FutState, Label, Outcome, interruption};
pub use sets::{Difference, Elems, Terms, WeakElems, changed, difference};
pub use subst::{ParamSubst, Subst, freshen_proc, mgu, variant_proc_clause, variant_pure_clause};
pub use table::{Column, Table};
pub use term::{Ctor, Ends, Mode, Msg, ParamTy, Parts, Pole, Term, Ty, canon_cmp};
pub use text::Text;
