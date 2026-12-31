//! Values read from text, however deep they nest.
//!
//! The one written form of a list is its constructor term, `cons(1,cons(2,nil))` (§1.2), which
//! nests as deep as the list is long. So a value is read in a loop with the parts that are open on
//! a stack of its own, and what a run has written can be read back whatever its length. The grammar is that of
//! `docs/reference/host-protocol.md`, *Values*.

use crate::lexer::{Diag, Pos, Tok, lex};
use crate::lower::{lower_value, rational};
use crate::parser::{MAX_NESTING, Parser, parse_term};
use streamlog_core::{Program, Symbol, Term, cons, nil};

/// A part of a value that has begun and not ended, with what was read of it.
enum Open {
    Ctor(String, Vec<Term>, Pos),
    Set(Vec<Term>),
    List(Vec<Term>),
    /// A list after its `|`.
    Tail(Vec<Term>),
    Parenthesis,
}

/// A constructor term, or a constant without arguments.
fn constructed(prog: &Program, name: &str, args: Vec<Term>, pos: Pos) -> Result<Term, Diag> {
    match prog.ctor(&Symbol::new(name)) {
        Some((_, ctor, tys)) if tys.len() == args.len() => Ok(Term::Ctor(ctor, args.into())),
        _ if args.is_empty() => Err(Diag::at(pos, format!("`{name}` is not a constant of the program"))),
        _ => Err(Diag::at(pos, format!("`{name}` is not a constructor of arity {}", args.len()))),
    }
}

fn list(elems: Vec<Term>, tail: Term) -> Term {
    elems.into_iter().rev().fold(tail, |t, h| cons(h, t))
}

/// Reads the value that `src` is, as it is written ([`crate::parse_written_value`]).
pub(crate) fn read_value(prog: &Program, src: &str) -> Result<Term, Diag> {
    let mut p = Parser::new(lex(src)?);
    let mut open: Vec<Open> = Vec::new();
    let mut deepest = 0;
    // What is no value is read again as a term, for the message that says what is wrong with it: an
    // operator, an ascription, a name. A term has a limit on its nesting, and beyond it there is
    // only the place.
    let refused = |p: &Parser, deepest: usize| -> Result<Term, Diag> {
        if deepest >= MAX_NESTING as usize {
            return Err(p.error(format!("no value has {} here", p.peek())));
        }
        lower_value(prog, &parse_term(src)?)
    };
    loop {
        // A value begins here.
        let pos = p.pos();
        deepest = deepest.max(open.len());
        let mut v = match p.peek().clone() {
            Tok::Int(n) => Term::Int(n),
            Tok::Rat(n, d) => rational(&n, &d),
            Tok::Minus => {
                let v = match p.peek_at(1).clone() {
                    Tok::Int(n) => Term::Int(n.neg()),
                    Tok::Rat(n, d) => rational(&n.neg(), &d),
                    _ => return refused(&p, deepest),
                };
                p.bump();
                v
            }
            Tok::Str(s) => Term::Str(s.as_str().into()),
            Tok::Ident(name) => match p.peek_at(1) {
                Tok::LParen => {
                    p.bump();
                    p.bump();
                    open.push(Open::Ctor(name, Vec::new(), pos));
                    continue;
                }
                Tok::Up(_) => return refused(&p, deepest),
                _ => constructed(prog, &name, Vec::new(), pos)?,
            },
            Tok::LParen => {
                p.bump();
                open.push(Open::Parenthesis);
                continue;
            }
            Tok::LBrace if p.peek_at(1) != &Tok::RBrace => {
                p.bump();
                open.push(Open::Set(Vec::new()));
                continue;
            }
            Tok::LBrace => {
                p.bump();
                Term::set(Vec::new())
            }
            Tok::LBracket if p.peek_at(1) != &Tok::RBracket => {
                p.bump();
                open.push(Open::List(Vec::new()));
                continue;
            }
            Tok::LBracket => {
                p.bump();
                nil()
            }
            _ => return refused(&p, deepest),
        };
        p.bump();
        // It has ended, and with it each part whose last one it is.
        loop {
            let next = p.peek().clone();
            v = match (open.pop(), next) {
                (None, Tok::Eof) => return Ok(v),
                (Some(Open::Ctor(name, mut args, pos)), Tok::Comma) => {
                    args.push(v);
                    open.push(Open::Ctor(name, args, pos));
                    break;
                }
                (Some(Open::Ctor(name, mut args, pos)), Tok::RParen) => {
                    args.push(v);
                    constructed(prog, &name, args, pos)?
                }
                (Some(Open::Set(mut elems)), Tok::Comma) => {
                    elems.push(v);
                    open.push(Open::Set(elems));
                    break;
                }
                (Some(Open::Set(mut elems)), Tok::RBrace) => {
                    elems.push(v);
                    Term::set(elems)
                }
                (Some(Open::List(mut elems)), Tok::Comma) => {
                    elems.push(v);
                    open.push(Open::List(elems));
                    break;
                }
                (Some(Open::List(mut elems)), Tok::Bar) => {
                    elems.push(v);
                    open.push(Open::Tail(elems));
                    break;
                }
                (Some(Open::List(mut elems)), Tok::RBracket) => {
                    elems.push(v);
                    list(elems, nil())
                }
                (Some(Open::Tail(elems)), Tok::RBracket) => list(elems, v),
                (Some(Open::Parenthesis), Tok::RParen) => v,
                _ => return refused(&p, deepest),
            };
            p.bump();
        }
        p.bump();
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::load_formal;

    fn program() -> Program {
        let src = "data tree = leaf | node(tree, int, tree)\ndata col = red | geo::blue\nmain = 0\n";
        load_formal(src).unwrap()
    }

    /// The reader before this one, bounded in its nesting.
    fn by_terms(prog: &Program, src: &str) -> Result<Term, Diag> {
        lower_value(prog, &parse_term(src)?)
    }

    /// Texts made of the pieces of values, right ones and wrong ones, have the same value or the
    /// same message as before.
    #[test]
    fn what_is_read_and_what_is_said_is_as_before() {
        let prog = program();
        let pieces = [
            "1",
            "-2",
            "- 3",
            "4/2",
            "-1/2",
            "007",
            "\"a,b\"",
            "red",
            "geo::blue",
            "leaf",
            "nil",
            "none",
            "x",
            "(",
            ")",
            "[",
            "]",
            "{",
            "}",
            ",",
            "|",
            "cons(",
            "some(",
            "pair(",
            "node(",
            "node(leaf,1,leaf)",
            "[1,2]",
            "{2,1,1}",
            "[1|[2]]",
            "cons(1,nil)",
            "[]",
            "{}",
            "+",
            ":",
            "int",
            "red^+",
            "%",
            " ",
            "(1)",
            "-",
            "/",
        ];
        let mut state = 7u64;
        let mut next = |n: usize| {
            state = state.wrapping_mul(6_364_136_223_846_793_005).wrapping_add(1_442_695_040_888_963_407);
            (state >> 33) as usize % n
        };
        let (mut read, mut refused) = (0, 0);
        for _ in 0..200_000 {
            let mut text = String::new();
            let mut open = Vec::new();
            for _ in 0..1 + next(8) {
                // Mostly what can stand here, so that many texts are values.
                let piece = match next(4) {
                    0 => pieces[next(pieces.len())],
                    1 => ["cons(", "pair(", "[", "{", "("][next(5)],
                    2 => [",", ",", "|"][next(3)],
                    _ => ["1", "red", "nil", "4/2", "[]"][next(5)],
                };
                match piece.chars().last() {
                    Some('(') => open.push(")"),
                    Some('[') => open.push("]"),
                    Some('{') => open.push("}"),
                    _ => {}
                }
                text.push_str(piece);
            }
            if next(8) > 0 {
                text.extend(open.iter().rev().copied());
            }
            let (new, old) = (read_value(&prog, &text), by_terms(&prog, &text));
            match (&new, &old) {
                (Ok(a), Ok(b)) => {
                    assert_eq!(a, b, "{text}");
                    read += 1;
                }
                (Err(a), Err(b)) => {
                    // Of two mistakes in one text the first one is named, which may be another now.
                    assert!(a.pos.is_some() && b.pos.is_some(), "{text}: {a} / {b}");
                    refused += 1;
                }
                _ => panic!("{text}: {new:?} now, {old:?} before"),
            }
        }
        assert!(read > 10_000 && refused > 10_000, "{read} read, {refused} refused");
    }

    #[test]
    fn a_mistake_is_named_as_before() {
        let prog = program();
        for (text, says) in [
            ("1 + 1", "without operators"),
            ("(1 : int)", "without a type ascription"),
            ("cons(1, 2 * 3)", "without operators"),
            ("x", "`x` is not a constant of the program"),
            ("node(leaf, 1)", "`node` is not a constructor of arity 2"),
            ("[007]", "has a leading zero"),
            ("cons(1, nil", "expected"),
            ("red^+", "names do not cross the boundary"),
            ("", "expected a term"),
            ("1 2", "expected"),
        ] {
            let e = read_value(&prog, text).expect_err(text).to_string();
            assert!(e.contains(says), "{text}: {e}");
        }
    }

    /// What a run writes is read, whatever its length; so is a tree that nests to the left.
    #[test]
    fn a_value_nests_as_deep_as_memory_allows() {
        streamlog_core::deep(|| {
            let prog = program();
            let n = 1_000_000;
            let lists = format!("{}nil{}", "cons(1,".repeat(n), ")".repeat(n));
            let brackets = format!("[{}1]", "1,".repeat(n - 1));
            assert!(read_value(&prog, &lists).unwrap() == read_value(&prog, &brackets).unwrap());
            let left = format!("{}leaf{}", "node(".repeat(n), ",1,leaf)".repeat(n));
            assert_eq!(read_value(&prog, &left).unwrap().to_string(), left);
            let round = format!("{}1{}", "(".repeat(n), ")".repeat(n));
            assert_eq!(read_value(&prog, &round).unwrap().to_string(), "1");
            // One that is wrong at its end is refused at its place.
            let open = format!("{}nil{}", "cons(1,".repeat(n), ")".repeat(n - 1));
            let e = read_value(&prog, &open).unwrap_err();
            assert_eq!(e.pos.map(|p| p.col as usize), Some(open.chars().count() + 1), "{e}");
        });
    }
}
