//! Calls of every built-in on random values, with the completions that the program gives, one on a line: to be held against the table that is proven in Lean
//! (`proofs/Run/Table.lean`).
//!
//! A line is the name, the inputs and the completions, apart by tabs. Values are written with their parts after them, apart by spaces:
//! `i 5`, `q 1 2`, `s 2 97 98` (two scalar values), `c cons 2 …`, `c nil 0`, `v 3 …` (a set), `x 4` (a variable).
//!
//! And problems of unification with the unifier that the program finds: `unify`, the two terms, and the pairs of variable and term, or `none`.

use std::fmt::Write as _;
use streamlog_core::*;
use streamlog_gen::edits::EditRng;

fn show(t: &Term, out: &mut String) {
    fn parts<'a>(out: &mut String, items: impl IntoIterator<Item = &'a Term>) {
        for t in items {
            out.push(' ');
            show(t, out);
        }
    }
    match t {
        Term::Int(n) => write!(out, "i {n}").unwrap(),
        Term::Rat(q) => write!(out, "q {} {}", q.num(), q.den()).unwrap(),
        Term::Str(s) => {
            write!(out, "s {}", s.chars().count()).unwrap();
            for c in s.chars() {
                write!(out, " {}", c as u32).unwrap();
            }
        }
        Term::Ctor(g, args) => {
            write!(out, "c {} {}", g.name, args.len()).unwrap();
            parts(out, args.iter());
        }
        Term::Set(vs) => {
            write!(out, "v {}", vs.len()).unwrap();
            parts(out, vs.iter());
        }
        Term::Var(x) => write!(out, "x {}", x.id).unwrap(),
        other => panic!("neither a value without names nor a variable: {other:?}"),
    }
}

/// The types that stand for `⋄α`. `Data` is `a | b(int) | c(τ, τ) | d`, which the order has to tell apart by declaration, then by argument.
#[derive(Clone)]
enum Kind {
    Int,
    Rat,
    Str,
    Data(Box<Kind>),
    Set(Box<Kind>),
    List(Box<Kind>),
}

fn kind(rng: &mut EditRng, depth: usize) -> Kind {
    let inner = |rng: &mut EditRng| Box::new(kind(rng, depth - 1));
    match rng.below(if depth == 0 { 3 } else { 6 }) {
        0 => Kind::Int,
        1 => Kind::Rat,
        2 => Kind::Str,
        3 => Kind::Data(inner(rng)),
        4 => Kind::Set(inner(rng)),
        _ => Kind::List(inner(rng)),
    }
}

/// Small ones often, so that two are the same, and those where the representation of numbers changes.
fn int(rng: &mut EditRng) -> Integer {
    let near = |rng: &mut EditRng, e: u32| {
        let p = (0..e).fold(Integer::from(1i64), |p, _| p.add(&p));
        let d = Integer::from(rng.below(5) as i64 - 2);
        if rng.below(2) == 0 { p.add(&d) } else { p.add(&d).neg() }
    };
    match rng.below(10) {
        0..=5 => Integer::from(rng.below(9) as i64 - 4),
        6 => Integer::from(rng.next_u64() as i64),
        7 => near(rng, 31),
        8 => near(rng, 63),
        _ => near(rng, 64).mul(&Integer::from(rng.next_u64() as i64)),
    }
}

fn string(rng: &mut EditRng) -> String {
    const CHARS: [char; 14] =
        ['a', 'b', '0', '7', '9', '-', '+', ' ', '\u{0}', 'é', '٣', '\u{d7ff}', '\u{e000}', '\u{10ffff}'];
    let digits = rng.below(3) == 0;
    let n = rng.below(5);
    let mut s: String =
        (0..n).map(|_| CHARS[if digits { 2 + rng.below(4) } else { rng.below(CHARS.len()) }]).collect();
    if digits && rng.below(3) == 0 {
        s = format!("{}{}", if rng.below(2) == 0 { "-" } else { "" }, int(rng));
    }
    s
}

fn data(name: &str, idx: u32, args: Vec<Term>) -> Term {
    Term::Ctor(Ctor { name: Symbol::new(name), idx }, args.into())
}

fn value(rng: &mut EditRng, k: &Kind) -> Term {
    match k {
        Kind::Int => Term::Int(int(rng)),
        Kind::Rat => loop {
            if let Some(q) = Number::make(&int(rng), &int(rng)) {
                break Term::number(q);
            }
        },
        Kind::Str => Term::Str(string(rng).as_str().into()),
        Kind::Data(k) => match rng.below(4) {
            0 => data("z", 0, vec![]),
            1 => data("y", 1, vec![Term::Int(int(rng))]),
            2 => data("x", 2, vec![value(rng, k), value(rng, k)]),
            _ => data("w", 3, vec![]),
        },
        Kind::Set(k) => set(rng, k),
        Kind::List(k) => (0..rng.below(4))
            .fold(data("nil", 0, vec![]), |rest, _| data("cons", 1, vec![value(rng, k), rest])),
    }
}

fn set(rng: &mut EditRng, k: &Kind) -> Term {
    let n = rng.below(6);
    Term::set((0..n).map(|_| value(rng, k)).collect())
}

/// Two large sets, which the program keeps in pieces, and which share most of them: the second is the first after a few changes.
fn large(rng: &mut EditRng) -> (Term, Term) {
    let op = |name: &str| BUILTINS.iter().find(|b| b.name == name).unwrap();
    let n = 400 + rng.below(1200);
    let first = Term::set((0..n).map(|_| Term::int(rng.below(20_000) as i64)).collect());
    let mut second = first.clone();
    for _ in 0..rng.below(5) {
        let some = Term::set((0..1 + rng.below(3)).map(|_| Term::int(rng.below(20_000) as i64)).collect());
        let name = ["set::union", "set::diff"][rng.below(2)];
        second = op(name).completions(&[second, some]).unwrap().remove(0).remove(0);
    }
    (first, second)
}

pub fn calls(n: u64, seed: u64) {
    let mut out = String::new();
    for b in BUILTINS {
        for i in 0..n {
            let mut rng = EditRng::new(
                seed.wrapping_add(i).wrapping_mul(0x9e37_79b9).wrapping_add(b.name.len() as u64),
            );
            let k = kind(&mut rng, 2);
            let mut inputs: Vec<Term> = b
                .params
                .iter()
                .filter(|(m, _)| *m == Mode::In)
                .map(|(_, s)| match s {
                    Slot::Alpha => value(&mut rng, &k),
                    Slot::SetOfAlpha => set(&mut rng, &k),
                    Slot::ListOfAlpha => unreachable!("no built-in takes a list"),
                    Slot::Int if b.name == "string::of_code" && rng.below(2) == 0 => {
                        let edges = [0, 0x41, 0xd7ff, 0xd800, 0xdfff, 0xe000, 0x10_ffff, 0x11_0000];
                        Term::int(edges[rng.below(edges.len())])
                    }
                    Slot::Int => Term::Int(int(&mut rng)),
                    Slot::Rat => value(&mut rng, &Kind::Rat),
                    Slot::Str => value(&mut rng, &Kind::Str),
                })
                .collect();
            let sets =
                b.params.iter().filter(|(m, s)| *m == Mode::In && matches!(s, Slot::SetOfAlpha)).count();
            if i % 100 == 99 && sets > 0 {
                let (first, second) = large(&mut rng);
                inputs = match (sets, inputs.len()) {
                    (2, _) => vec![first, second],
                    (_, 1) => vec![second],
                    _ => vec![Term::int(rng.below(20_000) as i64), second],
                };
            }
            let all = b.completions(&inputs).unwrap();
            // The runtime hands its inputs over, and takes a shorter way then.
            let handed = match b.complete_with(&mut inputs.clone()).unwrap() {
                Completions::None => vec![],
                Completions::Holds => vec![vec![]],
                Completions::One(v) => vec![vec![v]],
                Completions::Elements(vs) => vs.iter().map(|v| vec![v.clone()]).collect(),
            };
            assert_eq!(all, handed, "{} gives two answers for {inputs:?}", b.name);
            out.push_str(b.name);
            for (k, t) in inputs.iter().enumerate() {
                out.push(if k == 0 { '\t' } else { ' ' });
                show(t, &mut out);
            }
            write!(out, "\t{}", all.len()).unwrap();
            for tuple in &all {
                for t in tuple {
                    out.push(' ');
                    show(t, &mut out);
                }
            }
            out.push('\n');
        }
    }
    print!("{out}");
}

/// A term with variables, small and with few symbols, so that two have a unifier now and then.
fn open(rng: &mut EditRng, depth: usize) -> Term {
    match rng.below(if depth == 0 { 5 } else { 11 }) {
        0..=2 => Term::Var(Var::new("X", rng.below(6) as u32)),
        3 => Term::int(rng.below(2) as i64),
        4 => match rng.below(3) {
            0 => data("z", 0, vec![]),
            1 => set(rng, &Kind::Int),
            _ => Term::Str("a".into()),
        },
        5 | 6 => data("y", 1, vec![open(rng, depth - 1)]),
        7..=9 => data("x", 2, vec![open(rng, depth - 1), open(rng, depth - 1)]),
        _ => data("t", 3, (0..3).map(|_| open(rng, depth - 1)).collect()),
    }
}

/// The same term with a few parts put in the place of others, which often leaves a unifier.
fn near(rng: &mut EditRng, t: &Term, depth: usize) -> Term {
    if rng.below(7) == 0 {
        return open(rng, depth.min(2));
    }
    match t {
        Term::Ctor(g, args) if !args.is_empty() => {
            let args: Vec<Term> = args.iter().map(|a| near(rng, a, depth.saturating_sub(1))).collect();
            Term::Ctor(g.clone(), args.into())
        }
        t => t.clone(),
    }
}

pub fn problems(n: u64, seed: u64) {
    let mut out = String::new();
    for i in 0..n {
        let mut rng = EditRng::new(seed.wrapping_add(i).wrapping_mul(0x9e37_79b9));
        // Several equations at once, so that a variable that one of them binds stands in the next.
        let side = |rng: &mut EditRng| -> Vec<Term> { (0..5).map(|_| open(rng, 2)).collect() };
        let a = side(&mut rng);
        let other = side(&mut rng);
        let b = a.iter().zip(other).map(|(a, b)| match rng.below(3) {
            0 if matches!(a, Term::Var(_)) => b,
            1 => near(&mut rng, a, 2),
            _ => Term::Var(Var::new("X", rng.below(6) as u32)),
        });
        let (a, b) = (data("e", 4, a.clone()), data("e", 4, b.collect()));
        out.push_str("unify\t");
        show(&a, &mut out);
        out.push(' ');
        show(&b, &mut out);
        out.push('\t');
        match mgu(&a, &b) {
            None => out.push_str("none"),
            Some(s) => {
                write!(out, "{}", s.0.len()).unwrap();
                for (x, t) in &s.0 {
                    write!(out, " x {} ", x.id).unwrap();
                    show(t, &mut out);
                }
            }
        }
        out.push('\n');
    }
    print!("{out}");
}
