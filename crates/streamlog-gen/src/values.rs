//! Programs over random data types: types that hold themselves and each other, with sets,
//! lists, options and pairs in them, and predicates that take such values as inputs. The other
//! generators know one enumeration and flat rows only, which is how a crash on every program
//! with an input `+set(list(int))` went unseen until 0.4.9.
//!
//! The programs have one task that acts, so what they send, and in which order, is determined.

use crate::Rng;
use std::fmt::Write;

#[derive(Clone, PartialEq, Debug)]
enum Type {
    Int,
    Str,
    Rat,
    Data(usize),
    /// The data type with a parameter, `box(τ)`.
    Boxed(Box<Type>),
    List(Box<Type>),
    Set(Box<Type>),
    Opt(Box<Type>),
    Pair(Box<Type>, Box<Type>),
}

/// The constructors of the declared types, each with the types of its arguments. The first of
/// each type has none, so every type has values.
struct Types(Vec<Vec<Vec<Type>>>);

fn written(t: &Type) -> String {
    match t {
        Type::Int => "int".into(),
        Type::Str => "string".into(),
        Type::Rat => "rat".into(),
        Type::Data(i) => format!("d{i}"),
        Type::Boxed(t) => format!("box({})", written(t)),
        Type::List(t) => format!("list({})", written(t)),
        Type::Set(t) => format!("set({})", written(t)),
        Type::Opt(t) => format!("option({})", written(t)),
        Type::Pair(t, u) => format!("pair({}, {})", written(t), written(u)),
    }
}

fn ty(rng: &mut Rng, datas: usize, depth: usize) -> Type {
    let of = |rng: &mut Rng| Box::new(ty(rng, datas, depth - 1));
    match rng.below(if depth == 0 { 6 } else { 12 }) {
        0 => Type::Int,
        1 => Type::Str,
        2 => Type::Rat,
        3..=5 => Type::Data(rng.below(datas)),
        6 | 7 => Type::Set(of(rng)),
        8 => Type::List(of(rng)),
        9 => Type::Opt(of(rng)),
        10 => Type::Boxed(of(rng)),
        _ => Type::Pair(of(rng), of(rng)),
    }
}

impl Types {
    fn random(rng: &mut Rng) -> Types {
        let datas = 1 + rng.below(4);
        let constructor = |rng: &mut Rng| (0..1 + rng.below(3)).map(|_| ty(rng, datas, 2)).collect();
        Types(
            (0..datas)
                .map(|_| {
                    let more = rng.below(4);
                    std::iter::once(Vec::new()).chain((0..more).map(|_| constructor(rng))).collect()
                })
                .collect(),
        )
    }

    fn declared(&self) -> String {
        let mut text = String::from(":- data box(''a) = empty | box(''a) | both(box(''a), box(''a)).\n");
        for (i, constructors) in self.0.iter().enumerate() {
            let each: Vec<String> = constructors
                .iter()
                .enumerate()
                .map(|(j, args)| constructor(i, j, &args.iter().map(written).collect::<Vec<_>>()))
                .collect();
            writeln!(text, ":- data d{i} = {}.", each.join(" | ")).unwrap();
        }
        text
    }

    /// A value of the type, written out.
    fn value(&self, rng: &mut Rng, t: &Type, depth: usize) -> String {
        let less = depth.saturating_sub(1);
        let some = |rng: &mut Rng, t: &Type| -> Vec<String> {
            let n = if depth == 0 { 0 } else { rng.below(4) };
            (0..n).map(|_| self.value(rng, t, less)).collect()
        };
        match t {
            Type::Int => (rng.below(5) as i64 - 2).to_string(),
            Type::Str => format!("\"{}\"", rng.pick(&["", "a", "b", "ab", "é"])),
            Type::Rat => rng.pick(&["0", "1", "1/2", "-1/2", "2/3"]).to_string(),
            Type::Data(i) => {
                let j = if depth == 0 { 0 } else { rng.below(self.0[*i].len()) };
                let args: Vec<String> = self.0[*i][j].iter().map(|t| self.value(rng, t, less)).collect();
                constructor(*i, j, &args)
            }
            Type::Boxed(u) => match if depth == 0 { 0 } else { rng.below(3) } {
                0 => "empty".into(),
                1 => format!("box({})", self.value(rng, u, less)),
                _ => format!("both({}, {})", self.value(rng, t, less), self.value(rng, t, less)),
            },
            Type::List(t) => format!("[{}]", some(rng, t).join(", ")),
            Type::Set(t) => format!("{{{}}}", some(rng, t).join(", ")),
            Type::Opt(t) if depth > 0 && rng.chance(2, 3) => format!("some({})", self.value(rng, t, less)),
            Type::Opt(_) => "none".into(),
            Type::Pair(t, u) => format!("pair({}, {})", self.value(rng, t, less), self.value(rng, u, less)),
        }
    }

    /// The terms of type `t` with variables for the arguments of its constructor, one for each
    /// constructor, and these variables with their types.
    fn patterns(&self, t: &Type) -> Vec<(String, Vec<(String, Type)>)> {
        let of = |name: &str, args: &[Type]| {
            let vars: Vec<String> = (0..args.len()).map(|k| format!("A{k}")).collect();
            let text =
                if args.is_empty() { name.to_string() } else { format!("{name}({})", vars.join(", ")) };
            (text, vars.into_iter().zip(args.iter().cloned()).collect())
        };
        match t {
            Type::Int | Type::Str | Type::Rat | Type::Set(_) => Vec::new(),
            Type::Data(i) => {
                self.0[*i].iter().enumerate().map(|(j, args)| of(&format!("k{i}_{j}"), args)).collect()
            }
            Type::Boxed(u) => {
                vec![of("empty", &[]), of("box", &[(**u).clone()]), of("both", &[t.clone(), t.clone()])]
            }
            Type::List(u) => vec![of("nil", &[]), of("cons", &[(**u).clone(), t.clone()])],
            Type::Opt(u) => vec![of("none", &[]), of("some", &[(**u).clone()])],
            Type::Pair(u, v) => vec![of("pair", &[(**u).clone(), (**v).clone()])],
        }
    }
}

fn constructor(i: usize, j: usize, args: &[String]) -> String {
    if args.is_empty() { format!("k{i}_{j}") } else { format!("k{i}_{j}({})", args.join(", ")) }
}

/// A program in the KL1-flavoured syntax with one acting task that ends. `{all}` stands where a
/// form of `all` stands whose predicate may or may not be a relation over flat rows (§3.6):
/// `all` is always right there, `tabled all` and `@gpu all` where the checker takes them.
pub fn values_program(rng: &mut Rng) -> String {
    let types = Types::random(rng);
    let datas = types.0.len();
    let mut text = types.declared();
    text.push_str(":- ext out : ch(int).\n");
    let mut main: Vec<String> = Vec::new();
    for i in 0..2 + rng.below(3) {
        let t = if rng.chance(1, 2) { Type::Data(rng.below(datas)) } else { ty(rng, datas, 2) };
        let name = written(&t);
        write!(
            text,
            ":- ext one{i} : ch({name}).
:- ext many{i} : ch(set({name})).
:- ext lists{i} : ch(list({name})).
:- pred in{i}(+set({name}), -{name}).
in{i}(S, X) :- member(X, S).
:- pred size{i}(+set({name}), -int).
size{i}(S, N) :- set::card(S, N).
:- pred order{i}(+{name}, +{name}, -int).
order{i}(X, Y, 0) :- ord::lt(X, Y).
order{i}(X, Y, 1) :- X = Y.
order{i}(X, Y, 2) :- ord::lt(Y, X).
:- pred common{i}(+set({name}), +set({name}), -{name}).
common{i}(S, R, X) :- in{i}(S, X), in{i}(R, X).
:- pred only{i}(+set({name}), +set({name}), -{name}).
only{i}(S, R, X) :- in{i}(S, X), not in{i}(R, X).
:- pred turned{i}(+list({name}), +list({name}), -list({name})).
turned{i}([], A, A).
turned{i}([X | L], A, R) :- turned{i}(L, [X | A], R).

"
        )
        .unwrap();
        let mut values: Vec<String> = (0..3 + rng.below(3)).map(|_| types.value(rng, &t, 4)).collect();
        let set = |rng: &mut Rng, values: &[String]| {
            let some: Vec<&str> = values.iter().filter(|_| rng.chance(2, 3)).map(String::as_str).collect();
            format!("{{{}}}", some.join(", "))
        };
        let (s, r) = (set(rng, &values), set(rng, &values));
        main.push(format!("once size{i}({s}, N{i}), out ! N{i}"));
        for (form, name) in [("in", "I"), ("common", "C"), ("only", "O")] {
            let inputs = if form == "in" { s.clone() } else { format!("{s}, {r}") };
            main.push(format!(
                "{name}{i} = {{all}}(X{name}{i} : {form}{i}({inputs}, X{name}{i})), many{i} ! {name}{i}"
            ));
        }
        main.push(format!(
            "once set::to_list(I{i}, L{i}), once turned{i}(L{i}, [], M{i}), once turned{i}(M{i}, [], B{i}), \
             lists{i} ! M{i}, lists{i} ! B{i}"
        ));
        // A value taken apart, and values made of parts that occur several times.
        for (j, (pattern, vars)) in types.patterns(&t).into_iter().enumerate() {
            for (k, (var, part)) in vars.iter().enumerate() {
                let part_type = written(part);
                write!(
                    text,
                    ":- pred part{i}_{j}_{k}(+set({name}), -{part_type}).\n\
                     part{i}_{j}_{k}(S, {var}) :- member(X, S), X = {pattern}.\n\
                     :- ext parts{i}_{j}_{k} : ch(set({part_type})).\n"
                )
                .unwrap();
                main.push(format!(
                    "P{i}_{j}_{k} = {{all}}(X{i}_{j}_{k} : part{i}_{j}_{k}({s}, X{i}_{j}_{k})), parts{i}_{j}_{k} ! P{i}_{j}_{k}"
                ));
            }
            if vars.iter().any(|(_, part)| *part == t) {
                let args: Vec<String> = vars
                    .iter()
                    .map(|(_, part)| if *part == t { "X".into() } else { types.value(rng, part, 1) })
                    .collect();
                let made = pattern.split('(').next().expect("a name");
                write!(
                    text,
                    ":- pred grown{i}_{j}(+{name}, -{name}).\ngrown{i}_{j}(X, Y) :- Y = {made}({}).\n",
                    args.join(", ")
                )
                .unwrap();
                let g = format!("G{i}_{j}_");
                main.push(format!(
                    "once grown{i}_{j}({}, {g}1), once grown{i}_{j}({g}1, {g}2), once grown{i}_{j}({g}2, {g}3), \
                     one{i} ! {g}3",
                    rng.pick(&values)
                ));
                values.push(format!("{g}{}", 1 + rng.below(3)));
            }
        }
        for k in 0..3 {
            let (x, y) = (rng.pick(&values).clone(), rng.pick(&values).clone());
            main.push(format!("once order{i}({x}, {y}, R{i}_{k}), out ! R{i}_{k}"));
        }
        let x = rng.pick(&values).clone();
        main.push(format!("new C{i} : ch({name}, 1), C{i} ! {x}, C{i} ? Y{i}, one{i} ! Y{i}"));
        let x = rng.pick(&values).clone();
        main.push(format!(
            "once set::insert({x}, I{i}, J{i}), once set::diff(J{i}, O{i}, K{i}), many{i} ! K{i}"
        ));
    }
    writeln!(text, "main :- {}.", main.join(",\n    ")).unwrap();
    text
}
