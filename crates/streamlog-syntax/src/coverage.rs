//! Whether the clauses of a clause set cover every value of their inputs, and whether each
//! clause can apply (docs/language/syntax.md, *Clause sets*). This is the usefulness check of
//! Maranget, *Warnings for pattern matching* (2007), over the patterns of the `+` value
//! parameters. Values are compared, not spellings: at `rat`, `2/2` is `1`. Integers,
//! rationals, strings and sets have no last value, so only a variable covers them.

use crate::ast::STerm;
use crate::kl1::Decls;
use streamlog_core::{Integer, Term};

/// A pattern as far as coverage is concerned: its variables are all different (a clause that
/// repeats one covers nothing, and is checked as if it did not).
#[derive(Clone, PartialEq, Debug)]
pub(crate) enum Pat {
    Any,
    Ctor(String, Vec<Pat>),
    /// A literal: an integer, a rational, a string, or a set, by its value.
    Lit(Lit),
    /// A case that the open data type of this name may get later. No program writes one: it stands in
    /// the values that `useful` finds.
    Later(String),
}

#[derive(Clone, PartialEq, Debug)]
pub(crate) enum Lit {
    Num(Term),
    Str(String),
    /// A ground set, by its elements in a canonical spelling.
    Set(Vec<String>),
}

/// The pattern a term stands for, or `None` if it is not a well-formed pattern (an unknown
/// constructor, one with the wrong number of arguments): the lowering reports that, and the
/// check is skipped. `is_var` tells a variable from a constant.
pub(crate) fn pat(t: &STerm, decls: &Decls, is_var: &dyn Fn(&str) -> bool) -> Option<Pat> {
    Some(match t {
        STerm::Ident(name, _) if is_var(name) => Pat::Any,
        STerm::End(..) => return None,
        STerm::Ident(name, _) => ctor(name, Vec::new(), decls)?,
        STerm::App(name, args, _) => {
            let args = args.iter().map(|a| pat(a, decls, is_var)).collect::<Option<Vec<_>>>()?;
            ctor(name, args, decls)?
        }
        STerm::List(elems, tail, _) => {
            let mut list = match tail {
                Some(t) => pat(t, decls, is_var)?,
                None => Pat::Ctor("nil".into(), Vec::new()),
            };
            for e in elems.iter().rev() {
                list = Pat::Ctor("cons".into(), vec![pat(e, decls, is_var)?, list]);
            }
            list
        }
        STerm::Int(n, _) => Pat::Lit(Lit::Num(Term::Int(n.clone()))),
        STerm::Rat(n, d, _) => Pat::Lit(Lit::Num(crate::lower::rational(n, d).strip())),
        STerm::Str(s, _) => Pat::Lit(Lit::Str(s.clone())),
        STerm::SetLit(elems, _) => {
            let mut keys: Vec<String> =
                elems.iter().map(|e| pat(e, decls, is_var).map(|p| show(&p))).collect::<Option<_>>()?;
            keys.sort();
            keys.dedup();
            Pat::Lit(Lit::Set(keys))
        }
        STerm::Asc(t, _, _) => pat(t, decls, is_var)?,
        STerm::Arith(..) | STerm::Neg(..) => return None,
    })
}

fn ctor(name: &str, args: Vec<Pat>, decls: &Decls) -> Option<Pat> {
    let (_, tys) = decls.ctors.get(name)?;
    (tys.len() == args.len()).then(|| Pat::Ctor(name.to_string(), args))
}

/// The constructors of the data type of `c`, with their numbers of arguments.
fn siblings(c: &str, decls: &Decls) -> Vec<(String, usize)> {
    match decls.ctors.get(c) {
        Some((i, _)) => decls.datas[*i].alts.iter().map(|(a, tys)| (a.to_string(), tys.len())).collect(),
        None => Vec::new(),
    }
}

/// The data type of `c`, if it may get more cases later.
fn open_type(c: &str, decls: &Decls) -> Option<String> {
    let name = decls.datas[decls.ctors.get(c)?.0].name.to_string();
    decls.open.contains(&name).then_some(name)
}

/// The rows whose first pattern matches every value the constructor `c` with `arity`
/// arguments builds, with that pattern replaced by the patterns of the arguments.
fn specialize(rows: &[Vec<Pat>], c: &str, arity: usize) -> Vec<Vec<Pat>> {
    rows.iter()
        .filter_map(|row| match &row[0] {
            Pat::Any => Some(std::iter::repeat_n(Pat::Any, arity).chain(row[1..].iter().cloned()).collect()),
            Pat::Ctor(d, args) if d == c => Some(args.iter().chain(&row[1..]).cloned().collect()),
            _ => None,
        })
        .collect()
}

fn specialize_lit(rows: &[Vec<Pat>], lit: &Lit) -> Vec<Vec<Pat>> {
    rows.iter()
        .filter_map(|row| match &row[0] {
            Pat::Any => Some(row[1..].to_vec()),
            Pat::Lit(l) if l == lit => Some(row[1..].to_vec()),
            _ => None,
        })
        .collect()
}

/// The rows whose first pattern is a variable, without it.
fn default(rows: &[Vec<Pat>]) -> Vec<Vec<Pat>> {
    rows.iter().filter(|row| row[0] == Pat::Any).map(|row| row[1..].to_vec()).collect()
}

/// Whether the vector `q` matches a value that no row matches; if so, such a value (with
/// `_` for any value).
pub(crate) fn useful(rows: &[Vec<Pat>], q: &[Pat], decls: &Decls) -> Option<Vec<Pat>> {
    let Some((first, rest)) = q.split_first() else {
        return rows.is_empty().then(Vec::new);
    };
    match first {
        Pat::Ctor(c, args) => {
            let rows = specialize(rows, c, args.len());
            let q: Vec<Pat> = args.iter().chain(rest).cloned().collect();
            useful(&rows, &q, decls).map(|w| rebuild(c, args.len(), w))
        }
        Pat::Lit(lit) => {
            let rows = specialize_lit(rows, lit);
            useful(&rows, rest, decls).map(|w| std::iter::once(Pat::Lit(lit.clone())).chain(w).collect())
        }
        Pat::Any | Pat::Later(_) => {
            let heads: Vec<&Pat> = rows.iter().map(|r| &r[0]).filter(|p| **p != Pat::Any).collect();
            // A data type all of whose constructors stand in the column: try each.
            if let Some(Pat::Ctor(c, _)) = heads.first() {
                let all = siblings(c, decls);
                let complete = !all.is_empty()
                    && open_type(c, decls).is_none()
                    && all.iter().all(|(a, _)| heads.iter().any(|h| matches!(h, Pat::Ctor(d, _) if d == a)));
                if complete {
                    for (a, arity) in all {
                        let sub = specialize(rows, &a, arity);
                        let q: Vec<Pat> =
                            std::iter::repeat_n(Pat::Any, arity).chain(rest.iter().cloned()).collect();
                        if let Some(w) = useful(&sub, &q, decls) {
                            return Some(rebuild(&a, arity, w));
                        }
                    }
                    return None;
                }
            }
            let w = useful(&default(rows), rest, decls)?;
            Some(std::iter::once(missing(&heads, decls)).chain(w).collect())
        }
    }
}

fn rebuild(c: &str, arity: usize, mut w: Vec<Pat>) -> Vec<Pat> {
    let rest = w.split_off(arity);
    std::iter::once(Pat::Ctor(c.to_string(), w)).chain(rest).collect()
}

/// A value that none of the patterns `heads` (constructors or literals of one type) matches:
/// a constructor they leave out, the least natural number they leave out, or `_`. For an open data
/// type it is the case that may come later, since only a variable covers that one.
fn missing(heads: &[&Pat], decls: &Decls) -> Pat {
    match heads.first() {
        Some(Pat::Ctor(c, _)) if open_type(c, decls).is_some() => {
            Pat::Later(open_type(c, decls).unwrap_or_default())
        }
        Some(Pat::Ctor(c, _)) => siblings(c, decls)
            .into_iter()
            .find(|(a, _)| !heads.iter().any(|h| matches!(h, Pat::Ctor(d, _) if d == a)))
            .map_or(Pat::Any, |(a, arity)| Pat::Ctor(a, vec![Pat::Any; arity])),
        Some(Pat::Lit(Lit::Num(Term::Int(_)))) => {
            let used = |n: i64| heads.iter().any(|h| **h == Pat::Lit(Lit::Num(Term::Int(Integer::from(n)))));
            let n = (0..).find(|n| !used(*n)).unwrap_or(0);
            Pat::Lit(Lit::Num(Term::Int(Integer::from(n))))
        }
        _ => Pat::Any,
    }
}

/// The open data type whose later cases a value found by `useful` stands for, if there is one in it.
pub(crate) fn later(p: &Pat) -> Option<&str> {
    match p {
        Pat::Later(ty) => Some(ty),
        Pat::Ctor(_, args) => args.iter().find_map(later),
        Pat::Any | Pat::Lit(_) => None,
    }
}

/// A pattern as both syntaxes write it: lists in list notation, `_` for any value.
pub(crate) fn show(p: &Pat) -> String {
    match p {
        Pat::Any | Pat::Later(_) => "_".into(),
        Pat::Ctor(c, args) if c == "nil" && args.is_empty() => "[]".into(),
        Pat::Ctor(c, args) if c == "cons" && args.len() == 2 => {
            let mut elems = vec![show(&args[0])];
            let mut tail = &args[1];
            loop {
                match tail {
                    Pat::Ctor(c, a) if c == "cons" && a.len() == 2 => {
                        elems.push(show(&a[0]));
                        tail = &a[1];
                    }
                    Pat::Ctor(c, a) if c == "nil" && a.is_empty() => {
                        return format!("[{}]", elems.join(", "));
                    }
                    other => return format!("[{} | {}]", elems.join(", "), show(other)),
                }
            }
        }
        Pat::Ctor(c, args) if args.is_empty() => c.clone(),
        Pat::Ctor(c, args) => format!("{c}({})", args.iter().map(show).collect::<Vec<_>>().join(", ")),
        Pat::Lit(Lit::Num(t)) => t.to_string(),
        Pat::Lit(Lit::Str(s)) => format!("{s:?}"),
        Pat::Lit(Lit::Set(keys)) => format!("{{{}}}", keys.join(", ")),
    }
}
