//! Random rules around a recursion `p`, for the tests that compare an evaluation with the definition.

use streamlog_core::{Symbol, Table, Term, Ty};
use streamlog_delta::conformance::Rng;
use streamlog_delta::datalog::{Aggregate, Atom, Rule, Rules, Slot};
use streamlog_delta::device::{COUNT, GREATEST};
use streamlog_delta::tuple_cmp;

pub const X: usize = 0;
pub const Y: usize = 1;
pub const Z: usize = 2;
pub const W: usize = 3;
pub const N: usize = 4;

pub fn atom(p: &str, vars: &[usize]) -> Atom {
    Atom::new(&Symbol::new(p), vars.iter().map(|v| Slot::Var(*v)).collect())
}

pub fn not(p: &str, vars: &[usize]) -> Atom {
    Atom { negated: true, ..atom(p, vars) }
}

pub fn rule(head: &[usize], body: Vec<Atom>) -> Rule {
    Rule { head: atom("p", head), body }
}

/// The recursive rules over two columns; whether each may be restricted at its first and at its second argument.
pub fn recursive(i: usize) -> Rule {
    match i {
        0 => rule(&[X, Z], vec![atom("p", &[X, Y]), atom("e", &[Y, Z])]),
        1 => rule(&[X, Y], vec![atom("e", &[X, Z]), atom("p", &[Z, Y])]),
        2 => rule(&[X, Y], vec![atom("f", &[Z, X]), atom("p", &[Z, Y])]),
        3 => rule(&[X, Y], vec![atom("e", &[X, W]), atom("f", &[W, Z]), atom("p", &[Z, Y])]),
        4 => rule(&[X, Y], vec![atom("e", &[X, Z]), atom("ord::ne", &[X, Z]), atom("p", &[Z, Y])]),
        5 => rule(&[X, Z], vec![atom("p", &[X, Y]), atom("e", &[Y, Z]), atom("ord::ne", &[X, Z])]),
        6 => rule(&[X, Z], vec![atom("p", &[X, Y]), atom("p", &[Y, Z])]),
        7 => rule(&[X, Y], vec![atom("e", &[Z, X]), atom("p", &[Z, W]), atom("f", &[W, Y])]),
        8 => rule(&[X, Z], vec![atom("p", &[X, Y]), atom("e", &[Y, Z]), atom("u", &[X])]),
        9 => rule(&[X, Z], vec![atom("p", &[X, Y]), atom("e", &[Y, Z]), not("b", &[Y, Z])]),
        10 => rule(&[X, Z], vec![atom("p", &[X, Y]), atom("p", &[X, W]), atom("t", &[Y, W, Z])]),
        11 => rule(&[X, Y], vec![atom("p", &[Y, X])]),
        12 => rule(&[X, Y], vec![atom("e", &[X, Z]), atom("p", &[Z, Y]), atom("u", &[Y])]),
        13 => rule(&[X, Y], vec![atom("q", &[X, Z]), atom("p", &[Z, Y])]),
        14 => rule(&[X, Z], vec![atom("p", &[X, Y]), atom("q", &[Y, Z])]),
        15 => rule(&[X, Y], vec![atom("p", &[Z, Y]), atom("f", &[X, Z]), not("u", &[Z])]),
        16 => rule(&[X, Y], vec![atom("e", &[X, Z]), atom("p", &[Z, Y]), atom("ord::ne", &[X, Y])]),
        _ => rule(&[X, Y], vec![atom("u", &[X]), atom("p", &[Z, Y])]),
    }
}

pub fn base(i: usize, c: Term) -> Rule {
    match i {
        0 => rule(&[X, Y], vec![atom("b", &[X, Y])]),
        1 => rule(&[X, Y], vec![atom("e", &[X, Y])]),
        2 => rule(&[X, Y], vec![atom("b", &[X, Y]), atom("u", &[X])]),
        3 => rule(&[X, Y], vec![atom("e", &[X, Z]), atom("f", &[Z, Y])]),
        4 => rule(&[X, X], vec![atom("u", &[X])]),
        5 => rule(&[X, Y], vec![atom("same", &[X, Y])]),
        6 => rule(&[Y, X], vec![atom("e", &[X, Y])]),
        7 => Rule {
            head: Atom::new(&Symbol::new("p"), vec![Slot::Const(c), Slot::Var(Y)]),
            body: vec![atom("u", &[Y])],
        },
        _ => Rule {
            head: Atom::new(&Symbol::new("p"), vec![Slot::Var(Y), Slot::Const(c)]),
            body: vec![atom("u", &[Y])],
        },
    }
}

/// The same with a third column.
pub fn wide(i: usize) -> Rule {
    match i {
        0 => rule(&[X, Y, N], vec![atom("e", &[X, Z]), atom("p", &[Z, Y, N])]),
        1 => rule(&[X, Y, N], vec![atom("p", &[X, Z, N]), atom("e", &[Z, Y])]),
        2 => rule(&[X, Y, N], vec![atom("p", &[X, Y, Z]), atom("f", &[Z, N])]),
        3 => rule(&[X, Y, N], vec![atom("e", &[X, Z]), atom("p", &[Z, Y, N]), atom("u", &[N])]),
        _ => rule(&[X, Y, N], vec![atom("p", &[X, Z, N]), atom("e", &[Z, Y]), atom("ord::ne", &[X, Y])]),
    }
}

pub fn program(rng: &mut Rng, constants: &[Term], typed: bool) -> Rules {
    let mut rules = Rules::default();
    let some = |rng: &mut Rng, columns: usize, most: usize| -> Vec<Vec<Term>> {
        let mut rows: Vec<Vec<Term>> = (0..rng.below(most + 1))
            .map(|_| (0..columns).map(|_| constants[rng.below(constants.len())].clone()).collect())
            .collect();
        rows.sort_by(|a, b| tuple_cmp(a, b));
        rows.dedup();
        rows
    };
    let n = constants.len();
    let mut add = |p: &str, columns: usize, rows: Option<Vec<Vec<Term>>>| {
        let p = Symbol::new(p);
        rules.arity.insert(p.clone(), columns);
        if typed {
            rules.types.insert(p.clone(), vec![Ty::Int; columns]);
        }
        if let Some(rows) = rows {
            rules.tables.insert(p, Table::from(rows).into());
        }
    };
    let e = some(rng, 2, 2 * n);
    // The rows of `e` once more, as a second call of `member` has them, or nearly.
    let mut twice = e.clone();
    if rng.below(3) == 0 {
        twice.pop();
    }
    add("e", 2, Some(e));
    add("same", 2, Some(twice));
    add("f", 2, Some(some(rng, 2, n)));
    add("b", 2, Some(some(rng, 2, n)));
    add("u", 1, Some(some(rng, 1, n)));
    add("t", 3, Some(some(rng, 3, 2 * n)));
    add("q", 2, None);
    let columns = if rng.below(4) == 0 { 3 } else { 2 };
    add("p", columns, None);
    rules.rules.push(Rule { head: atom("q", &[X, Z]), body: vec![atom("e", &[X, Y]), atom("f", &[Y, Z])] });
    // Now and then the closure of `e`, as programs mostly have it.
    if columns == 2 && rng.below(6) == 0 {
        rules.rules.extend([base(1, constants[0].clone()), recursive(rng.below(2))]);
        return rules;
    }
    for _ in 0..1 + rng.below(2) {
        rules.rules.push(if columns == 3 {
            rule(&[X, Y, N], vec![atom("t", &[X, Y, N])])
        } else {
            base(rng.below(9), constants[rng.below(n)].clone())
        });
    }
    for _ in 0..1 + rng.below(2) {
        rules.rules.push(if columns == 3 { wide(rng.below(5)) } else { recursive(rng.below(18)) });
    }
    // The order of the rules says nothing.
    if rng.below(2) == 0 {
        rules.rules.reverse();
    }
    rules
}

/// A rule for `head` that reads the recursion `p`, or `m`, which may read it too. The numbers above 16 need columns of numbers.
pub fn reading(head: &str, i: usize, c: &Term) -> Rule {
    let rule = |vars: &[usize], body: Vec<Atom>| Rule { head: atom(head, vars), body };
    let slots = |p: &str, args: [Slot; 2]| Atom::new(&Symbol::new(p), args.to_vec());
    let constant = || Slot::Const(c.clone());
    let aggregate = |op: u32, atom: Atom, tuple: &[usize]| Atom {
        aggregate: Some(Aggregate { op, result: Slot::Var(W), tuple: tuple.to_vec() }),
        ..atom
    };
    match i {
        0 => rule(&[X, Z], vec![atom("u", &[X]), atom("p", &[X, Z])]),
        1 => rule(&[X, Z], vec![atom("p", &[X, Z]), atom("u", &[Z])]),
        2 => rule(&[X, Z], vec![atom("p", &[X, Y]), atom("e", &[Y, Z])]),
        3 => rule(&[X, Z], vec![atom("e", &[X, Y]), atom("p", &[Y, Z])]),
        4 => rule(&[X, Z], vec![atom("u", &[X]), atom("f", &[X, Z]), not("p", &[X, Z])]),
        5 => rule(&[X, Z], vec![slots("p", [constant(), Slot::Var(X)]), atom("p", &[X, Z])]),
        6 => rule(&[X, Z], vec![atom("e", &[X, Y]), atom("ord::ne", &[X, Y]), atom("p", &[Y, Z])]),
        7 => rule(&[X, Z], vec![atom("m", &[Y, X]), atom("p", &[Y, Z])]),
        8 => rule(&[X, Z], vec![atom("u", &[X]), atom("m", &[X, Z])]),
        9 => rule(&[X, Z], vec![atom("m", &[X, Y]), atom("f", &[Y, Z]), not("b", &[Y, Z])]),
        10 => rule(&[X, Z], vec![atom("p", &[X, Z])]),
        11 => Rule {
            head: slots(head, [constant(), Slot::Var(Z)]),
            body: vec![slots("p", [Slot::Var(Z), constant()])],
        },
        12 => rule(&[X, Z], vec![atom("q", &[X, Y]), atom("p", &[Y, Z])]),
        13 => rule(&[X, Z], vec![atom("u", &[W]), atom("p", &[X, Z])]),
        14 => rule(&[X, Z], vec![atom("p", &[X, Y]), atom("t", &[Y, X, Z]), atom("ord::lt", &[Y, Z])]),
        15 => rule(&[X, Z], vec![atom("u", &[X]), atom("e", &[X, Y]), atom("f", &[Y, Z]), not("m", &[Y, Z])]),
        16 => rule(&[X, W], vec![atom("u", &[X]), aggregate(GREATEST, atom("p", &[X, Y]), &[Y])]),
        17 => rule(&[X, W], vec![atom("u", &[X]), aggregate(COUNT, atom("p", &[X, Y]), &[Y])]),
        18 => rule(&[X, W], vec![atom("u", &[X]), aggregate(COUNT, atom("m", &[Y, Z]), &[Y, Z])]),
        19 => rule(&[X, W], vec![aggregate(COUNT, atom("e", &[Y, Z]), &[Y, Z]), atom("p", &[W, X])]),
        _ => rule(
            &[X, Z],
            vec![
                atom("u", &[X]),
                Atom::new(
                    &Symbol::new("int::add"),
                    vec![Slot::Var(X), Slot::Const(Term::int(1)), Slot::Var(Y)],
                ),
                atom("p", &[Y, Z]),
            ],
        ),
    }
}

/// So many forms has [`asking`]; the last two need columns of numbers.
pub const ASKING: usize = 23;

/// A rule for `head` that reads the recursion `p`, or `m`, and mostly does not say which value of an argument it was; and rules like these that do,
/// or that ask twice, for the same values or for others.
pub fn asking(head: &str, i: usize, c: &Term) -> Rule {
    let rule = |vars: &[usize], body: Vec<Atom>| Rule { head: atom(head, vars), body };
    let with = |p: &str, args: [Slot; 2]| Atom::new(&Symbol::new(p), args.to_vec());
    let is = || Slot::Const(c.clone());
    let v = Slot::Var;
    let compute = |op: &str, args: [Slot; 3]| Atom::new(&Symbol::new(op), args.to_vec());
    let count = |atom: Atom, tuple: &[usize]| Atom {
        aggregate: Some(Aggregate { op: COUNT, result: Slot::Var(N), tuple: tuple.to_vec() }),
        ..atom
    };
    match i {
        0 => rule(&[Z, Z], vec![atom("u", &[X]), atom("p", &[X, Z])]),
        1 => rule(&[X, X], vec![atom("p", &[X, Z]), atom("u", &[Z])]),
        2 => rule(&[Z, Z], vec![atom("p", &[X, Z])]),
        3 => rule(&[X, X], vec![atom("p", &[X, Z])]),
        // Two atoms say the values, and a test; another atom has nothing to do with them.
        4 => rule(
            &[X, Z],
            vec![atom("e", &[Y, W]), atom("ord::ne", &[Y, W]), atom("p", &[W, X]), atom("b", &[X, Z])],
        ),
        // What needs the values stands before the atom that binds them.
        5 => rule(
            &[Z, Z],
            vec![atom("p", &[X, Z]), atom("ord::le", &[X, X]), not("b", &[X, X]), atom("u", &[X])],
        ),
        // They have another variable in common with the rest, or stand in the head.
        6 => rule(&[Z, Z], vec![atom("u", &[X]), atom("p", &[X, Z]), atom("e", &[X, Z])]),
        7 => rule(&[X, Z], vec![atom("e", &[X, Y]), atom("p", &[Y, Z])]),
        8 => rule(&[Y, Z], vec![atom("u", &[X]), atom("p", &[X, Y]), atom("p", &[X, Z])]),
        9 => rule(&[X, X], vec![atom("u", &[X]), atom("p", &[X, X])]),
        // Twice, for the same values and for others.
        10 => rule(&[X, Z], vec![atom("u", &[Y]), atom("p", &[Y, X]), atom("u", &[W]), atom("p", &[W, Z])]),
        11 => {
            rule(&[X, Z], vec![atom("u", &[Y]), atom("p", &[Y, X]), atom("b", &[W, W]), atom("p", &[W, Z])])
        }
        12 => rule(&[X, Z], vec![atom("u", &[Y]), atom("p", &[Y, X]), atom("p", &[Z, W]), atom("u", &[W])]),
        // By way of another predicate, or together with a constant.
        13 => rule(&[Z, Z], vec![atom("u", &[X]), atom("m", &[X, Z])]),
        14 => rule(&[X, X], vec![atom("m", &[X, Z]), atom("f", &[Z, Y])]),
        15 => rule(&[X, Z], vec![atom("u", &[Y]), atom("p", &[Y, X]), with("p", [is(), v(Z)])]),
        16 => Rule { head: with(head, [is(), v(Z)]), body: vec![atom("e", &[X, Y]), atom("p", &[Y, Z])] },
        // It is not there for any value, or the group is counted.
        17 => rule(&[X, X], vec![atom("u", &[X]), atom("u", &[Y]), not("p", &[Y, X])]),
        18 => rule(&[Z, Z], vec![atom("u", &[X]), count(atom("e", &[X, Y]), &[Y]), atom("p", &[X, Z])]),
        // The rest has nothing to do with them, but the atom itself has.
        19 => rule(&[W, W], vec![atom("u", &[X]), atom("f", &[X, Z]), atom("p", &[X, Z]), atom("u", &[W])]),
        // What says them reads the recursion.
        20 => rule(&[Z, Z], vec![atom("m", &[Y, X]), atom("p", &[X, Z])]),
        // The values are computed.
        21 => {
            rule(&[Z, Z], vec![atom("u", &[X]), compute("int::add", [v(X), is(), v(Y)]), atom("p", &[Y, Z])])
        }
        _ => rule(
            &[Z, Z],
            vec![
                atom("u", &[X]),
                compute("int::mul", [v(X), v(X), v(W)]),
                atom("p", &[X, Z]),
                atom("u", &[Z]),
            ],
        ),
    }
}
