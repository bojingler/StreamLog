//! Queries asked of a program (`streamlog query`; docs/reference/queries.md, *Queries*).
//!
//! A query is a condition, as after `once`: atoms separated by `,` in the KL1-flavoured
//! syntax and by `.` in the formal one, in the syntax of the program's root file. Its
//! variables are those of a clause head: in the KL1-flavoured syntax every capitalised
//! identifier, in the formal syntax every identifier that names nothing declared. Their types
//! are inferred as those of implicit variables are.
//!
//! The query becomes a pure clause of a generated predicate whose parameters are the
//! variables of the query, all of mode `−`, and the initial process asks it:
//!
//! ```text
//! pred query : −τ₁ × … × −τₙ
//! query(x₁, …, xₙ) :- <the query> . 0
//! P₀ = (∃x₁:τ₁) … (∃xₙ:τₙ) once query(x₁, …, xₙ) . 0
//! ```
//!
//! So the query is checked by the rules of every clause (§2): it is well-typed, its
//! instances are determined, and it is well-moded, which here means that every answer gives
//! every variable a ground value. It is elaborated like a clause body, and its answers are
//! those of the call `query(x₁, …, xₙ)`, in the order of the reference traversal.

use crate::Syntax;
use crate::anon::anonymize;
use crate::ast::*;
use crate::clauses::query_vars;
use crate::files::module_source;
use crate::kl1::{Decls, close_binders};
use crate::lexer::{Diag, Tok, lex_file};
use crate::parser::Parser;
use streamlog_core::{is_builtin_symbol, namespace};

/// What the loader makes of a query: the declaration and the clause of the generated
/// predicate, the initial process that asks it, and the variables whose values an answer
/// gives, in order of first occurrence.
pub(crate) struct Asked {
    pub items: Vec<SItem>,
    pub main: SItem,
    pub vars: Vec<String>,
}

/// Reads the query `text` as file `file` of the program, against the declarations of all
/// its files (`context`).
pub(crate) fn ask(text: &str, syntax: Syntax, file: u32, context: &[SItem]) -> Result<Asked, Diag> {
    let kl1 = syntax == Syntax::Kl1;
    let mut p = Parser::new(lex_file(text, file)?);
    if p.peek() == &Tok::Eof {
        return Err(Diag::at(p.pos(), "the query is empty: write a condition, as after `once`"));
    }
    let cond = p.cond(if kl1 { &Tok::Comma } else { &Tok::Dot })?;
    // A full stop ends a query in the KL1-flavoured syntax, as it ends an item.
    if kl1 {
        p.eat(&Tok::Dot);
    }
    if p.peek() != &Tok::Eof {
        return Err(p.error(format!(
            "expected the end of the query, found {}; the atoms of a query are separated by `{}`",
            p.peek(),
            if kl1 { "," } else { "." }
        )));
    }
    let pos = cond.pos;
    for atom in &cond.atoms {
        if let SAtom::Call(q) = atom {
            asks_a_predicate(q, context, kl1)?;
        }
    }
    let ctx = SProgram { items: context.to_vec(), kl1, ..SProgram::default() };
    let vars: Vec<String> = query_vars(&ctx, &cond).into_iter().filter(|v| v != "_").collect();
    let body = cond.atoms.iter().rev().fold(SProc::Nil, |rest, atom| {
        let act = match atom.clone() {
            SAtom::Call(q) => {
                SAct::App(q.pred, q.args.into_iter().map(SActual::Term).collect(), q.pos, false)
            }
            SAtom::Cmp(op, a, b, pos) => SAct::Cmp(op, a, b, pos),
            SAtom::Eq(a, b, pos) => SAct::Unify(a, b, pos),
        };
        SProc::Seq(act, Box::new(rest))
    });
    let name = fresh(context);
    // The types of the variables, inferred from the body with each `_` renamed apart, as
    // the loader will rename it.
    let mut renamed = SProgram {
        items: vec![SItem::Clause {
            head: name.clone(),
            params: Vec::new(),
            guard: None,
            body: body.clone(),
            pos,
        }],
        kl1,
        ..SProgram::default()
    };
    anonymize(&mut renamed)?;
    let Some(SItem::Clause { body: renamed, .. }) = renamed.items.pop() else { unreachable!("one clause") };
    let binders =
        close_binders(&Decls::of(&ctx), &mut Vec::new(), &renamed, !kl1, &vars).map_err(|mut d| {
            // A query has no `exists`: its variables take a type from an ascription.
            if let Some(at) = d.msg.find("; bind it with `exists ") {
                d.msg.truncate(at);
                d.msg.push_str("; give it its type where it occurs, as in `(X : list(int))`");
            }
            d
        })?;
    let mut typed = Vec::with_capacity(vars.len());
    for v in &vars {
        let Some((_, ty, _)) = binders.iter().find(|(name, _, _)| name == v) else {
            return Err(Diag::at(pos, format!("the type of `{v}` cannot be inferred from the declarations")));
        };
        typed.push((v.clone(), ty.clone()));
    }
    // A predicate has at least one parameter (§1.1): a query without variables gets one
    // that no answer shows, bound to `0` after the query, and a spelling no program can
    // write.
    let mut params = vars.clone();
    let mut body = body;
    if typed.is_empty() {
        let hidden = HIDDEN.to_string();
        typed.push((hidden.clone(), STy::Named("int".into(), Vec::new(), pos)));
        params.push(hidden.clone());
        body = append(body, SAct::Unify(STerm::Ident(hidden, pos), STerm::Int(0.into(), pos), pos));
    }
    let decl = SItem::Pred {
        name: name.clone(),
        params: typed.iter().map(|(_, ty)| SParam::Val(SMode::Out, ty.clone())).collect(),
        pos,
    };
    let clause = SItem::Clause {
        head: name.clone(),
        params: params.iter().map(|v| STerm::Ident(v.clone(), pos)).collect(),
        guard: None,
        body,
        pos,
    };
    let call =
        SQuery { pred: name, args: params.iter().map(|v| STerm::Ident(v.clone(), pos)).collect(), pos };
    let once = SProc::Seq(SAct::Once(SCond::single(call)), Box::new(SProc::Nil));
    let body = typed.into_iter().rev().fold(once, |rest, (v, ty)| SProc::Exists(v, ty, Box::new(rest), pos));
    Ok(Asked { items: vec![decl, clause], main: SItem::Main { body, pos }, vars })
}

/// Refuses a call of something that is not a declared predicate or table, or a built-in,
/// before the types are inferred: a call of an undeclared name would otherwise be reported
/// as a variable whose type cannot be inferred. A predicate of a library module that the
/// program does not include is named with the module.
fn asks_a_predicate(q: &SQuery, context: &[SItem], kl1: bool) -> Result<(), Diag> {
    let name = q.pred.as_str();
    let declared = context.iter().find_map(|item| match item {
        SItem::Pred { name: n, .. } | SItem::Table { name: n, .. } if n == name => Some(true),
        SItem::Proc { name: n, .. } if n == name => Some(false),
        _ => None,
    });
    match declared {
        Some(true) => Ok(()),
        _ if is_builtin_symbol(name) => Ok(()),
        Some(false) => Err(Diag::at(
            q.pos,
            format!("`{name}` is a procedure; a query asks pure predicates, tables and built-ins"),
        )),
        None => {
            let module = namespace(name).filter(|ns| module_source(ns).is_some());
            Err(Diag::at(
                q.pos,
                match module {
                    Some(m) => format!(
                        "`{name}` is not a predicate of the program: it is in the module `{m}` of the standard library, which the program does not include (`{}`)",
                        if kl1 { format!(":- include({m}).") } else { format!("include {m}") }
                    ),
                    None => format!("`{name}` is not a declared predicate or table, nor a built-in"),
                },
            ))
        }
    }
}

/// The parameter of the generated predicate of a query without variables.
/// It is a variable in both syntaxes (capitalised, and declared nowhere), and the lexer
/// reads no `#` in a name.
const HIDDEN: &str = "Yes#";

/// The pure body `body` with `act` at its end, before `0`.
fn append(body: SProc, act: SAct) -> SProc {
    match body {
        SProc::Nil => SProc::Seq(act, Box::new(SProc::Nil)),
        SProc::Seq(a, rest) => SProc::Seq(a, Box::new(append(*rest, act))),
        other => other,
    }
}

/// The name of the generated predicate: `query`, or `query_1`, `query_2`, … if the program
/// declares that name.
fn fresh(context: &[SItem]) -> String {
    let taken = |name: &str| {
        context.iter().any(|item| match item {
            SItem::Data { name: n, alts, .. } => n == name || alts.iter().any(|(c, _)| c == name),
            SItem::Ext { name: n, .. }
            | SItem::Pred { name: n, .. }
            | SItem::Table { name: n, .. }
            | SItem::Proc { name: n, .. } => n == name,
            SItem::Clause { .. } | SItem::Main { .. } => false,
        })
    };
    let mut name = "query".to_string();
    let mut n = 0;
    while taken(&name) {
        n += 1;
        name = format!("query_{n}");
    }
    name
}
