//! A recursion that would go over to bit matrices stays as it is if there is no memory for them. The limit is that of the process, so this test has
//! one of its own.

use streamlog_core::{Symbol, Table, Term};
use streamlog_delta::Cores;
use streamlog_delta::datalog::{Atom, Dense, Rule, Rules, Slot, evaluate};

#[test]
fn without_memory_for_the_matrices_there_are_none() {
    // The closure of a hundred paths with forty constants each, by squares.
    let link = |i: usize| vec![Term::constant("k", i as u32), Term::constant("k", i as u32 + 1)];
    let links: Vec<Vec<Term>> = (0..4000).filter(|i| i % 40 != 39).map(link).collect();
    let mut rules = Rules::default();
    let (e, p) = (Symbol::new("e"), Symbol::new("p"));
    rules.arity.extend([(e.clone(), 2), (p.clone(), 2)]);
    rules.tables.insert(e.clone(), Table::from(links).into());
    let atom = |q: &Symbol, x, y| Atom::new(q, vec![Slot::Var(x), Slot::Var(y)]);
    rules.rules.push(Rule { head: atom(&p, 0, 1), body: vec![atom(&e, 0, 1)] });
    rules.rules.push(Rule { head: atom(&p, 0, 1), body: vec![atom(&p, 0, 2), atom(&p, 2, 1)] });
    let with = |dense| evaluate(&Cores::new(), &Rules { dense, ..rules.clone() }).expect("the rows");
    // Whether matrices were used, and whether it went row by row to the end.
    let way = |found: &streamlog_delta::datalog::Evaluation| {
        let component = found.components.last().expect("p");
        (component.dense.is_some(), component.by_rows)
    };

    let joins = with(Dense::Never);
    assert_eq!(joins.rows()[&p].len(), 100 * 40 * 39 / 2);
    assert_eq!(way(&with(Dense::Auto)), (true, false));
    assert_eq!(way(&with(Dense::Joined)), (true, false));
    // The matrices take 8 MB.
    streamlog_memory::set_limit(Some(12 << 20));
    let (by_rows, joined) = (with(Dense::Auto), with(Dense::Joined));
    streamlog_memory::set_limit(None);
    assert_eq!((way(&by_rows), way(&joined)), ((false, true), (false, false)));
    assert!(by_rows == joins && joined == joins);
}
