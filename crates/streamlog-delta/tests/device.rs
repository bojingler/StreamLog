//! The `cpu` device on inputs worked out by hand, and the engine over it against the
//! definition of an answer.

use std::collections::BTreeMap;
use std::sync::Arc;
use streamlog_core::{Symbol, Table, Term};
use streamlog_delta::conformance::{self, Rng, check, constant};
use streamlog_delta::datalog::{Atom, Rule, Rules, Site, Slot, evaluate, evaluate_spread, naive};
use streamlog_delta::device::{
    ADD, CODE, COLUMN, COUNT, DIV, GREATEST, LE, LEAST, LT, MOD, MUL, SUB, SUM, TEST, ZERO,
};
use streamlog_delta::parallel::Launch;
use streamlog_delta::{
    Answer, Arg, ColumnEngine, Cores, Cpu, Device, Engine, Extensions, Host, Launcher, Pace, Parallel,
    Request, RowEngine, Tuples, Work,
};

#[test]
fn the_primitives_of_the_reference_device() {
    let d = Cpu;
    // scan: exclusive prefix sums and the total.
    assert_eq!(d.scan(&vec![1, 0, 1, 1, 0], 5), Ok((vec![0, 1, 1, 2, 3], 3)));
    assert_eq!(d.scan(&vec![], 0), Ok((vec![], 0)));
    assert_eq!(d.scan(&vec![3, 4], 1), Ok((vec![0], 3)), "only the first n elements count");
    assert!(d.scan(&vec![u32::MAX, 1], 2).is_err(), "a total that does not fit is an error");
    // compact: the indices of the set flags.
    assert_eq!(d.compact(&vec![1, 0, 1, 1, 0], &vec![0, 1, 1, 2, 3], 5, 3), Ok(vec![0, 2, 3]));
    assert!(d.compact(&vec![1, 0], &vec![0, 1], 2, 2).is_err());
    // A table of two columns and three rows: (5,1) (5,0) (2,9).
    let t = vec![5, 5, 2, 1, 0, 9];
    assert_eq!(d.gather(&t, 3, 2, &vec![2, 0, 0], 3), Ok(vec![2, 5, 5, 9, 1, 1]));
    assert!(d.gather(&t, 3, 2, &vec![3], 1).is_err());
    // sort: lexicographic, and equal rows keep their order.
    assert_eq!(d.sort(&t, 3, 2), Ok(vec![2, 1, 0]));
    assert_eq!(d.sort(&vec![7, 7, 7, 1], 4, 1), Ok(vec![3, 0, 1, 2]));
    // unique: the first row of every run.
    assert_eq!(d.unique(&vec![1, 1, 2, 2, 2, 4, 4, 4, 4, 5], 5, 2), Ok(vec![1, 0, 1, 0, 1]));
    assert_eq!(d.unique(&vec![], 0, 3), Ok(vec![]));
    // join on one column: a = 3, 1, 3; b = 3, 2, 3, 1.
    assert_eq!(
        d.join(&vec![3, 1, 3], 3, &vec![3, 2, 3, 1], 4, 1),
        Ok((vec![0, 0, 1, 2, 2], vec![0, 2, 3, 0, 2], 5))
    );
    assert_eq!(d.join(&vec![1], 1, &vec![], 0, 1), Ok((vec![], vec![], 0)));
    // difference: the rows of a that b does not have.
    assert_eq!(d.difference(&vec![4, 1, 9, 1], 4, &vec![1, 4], 2, 1), Ok(vec![0, 0, 1, 0]));
    // merge of two columns: (1,5), (3,1), (3,3) and (1,6), (3,1); equal rows stay.
    let (a, b) = (vec![1, 3, 3, 5, 1, 3], vec![1, 3, 6, 1]);
    assert_eq!(d.merge(&a, 3, &b, 2, 2), Ok(vec![1, 1, 3, 3, 3, 5, 6, 1, 1, 3]));
    assert_eq!(d.merge(&vec![], 0, &vec![2, 9], 2, 1), Ok(vec![2, 9]));
    // download reads a prefix and refuses more than there is.
    assert_eq!(d.download(&vec![1, 2, 3], 2), Ok(vec![1, 2]));
    assert!(d.download(&vec![1, 2, 3], 4).is_err());
}

/// `edge` and `rel` of the fixture of §5.1, with `a, b, c, d` as the constants 0 to 3.
fn fixture() -> Extensions {
    let rows = |pairs: &[(usize, usize)]| {
        Tuples::from(pairs.iter().map(|(x, y)| vec![constant(*x), constant(*y)]).collect::<Vec<_>>())
    };
    BTreeMap::from([
        (Symbol::new("edge"), rows(&[(0, 1), (0, 2), (1, 2), (2, 3)])),
        (Symbol::new("rel"), rows(&[(0, 0), (0, 1), (1, 1), (2, 3)])),
        (Symbol::new("nos"), Tuples::default()),
    ])
}

fn req(pred: &str, args: Vec<Arg>, project: Vec<usize>) -> Request {
    Request { pred: Symbol::new(pred), args, project, template: None }
}

#[test]
fn a_batch_on_the_reference_device() {
    let engine = ColumnEngine::new(Cpu, &fixture()).unwrap();
    assert_eq!(engine.device(), "cpu");
    assert_eq!(engine.dictionary().len(), 4);
    let batch = vec![
        req("edge", vec![Arg::Const(constant(0)), Arg::Var(1)], vec![1]), // edge(a, y): b, c
        req("rel", vec![Arg::Var(0), Arg::Var(0)], vec![0]),              // rel(x, x): a, b
        req("edge", vec![Arg::Var(0), Arg::Var(1)], vec![0]),             // edge(x, y), x: a, b, c
        req("edge", vec![Arg::Var(0), Arg::Var(1)], vec![]),              // some row: yes
        req("edge", vec![Arg::Var(0), Arg::Var(0)], vec![]),              // edge(x, x): no
        req("nos", vec![Arg::Var(0)], vec![0]),                           // no rows
        req("edge", vec![Arg::Const(constant(9)), Arg::Var(1)], vec![1]), // a constant without a code
        req("edge", vec![Arg::Void, Arg::Var(1)], vec![1]),               // an argument nothing unifies with
        req("edge", vec![Arg::Var(0), Arg::Var(1)], vec![0, 1]),          // every row
        req("edge", vec![Arg::Const(constant(3)), Arg::Var(1)], vec![1]), // d has a code and no edge
    ];
    let k = |i: usize| vec![constant(i)];
    let expected = vec![
        Answer::from_rows(vec![k(1), k(2)]),
        Answer::from_rows(vec![k(0), k(1)]),
        Answer::from_rows(vec![k(0), k(1), k(2)]),
        Answer::from_rows(vec![vec![]]),
        Answer::default(),
        Answer::default(),
        Answer::default(),
        Answer::default(),
        fixture()[&Symbol::new("edge")].clone(),
        Answer::default(),
    ];
    assert_eq!(engine.evaluate(&batch).unwrap(), expected);
    assert_eq!(RowEngine::new(fixture()).evaluate(&batch).unwrap(), expected);
    // Only the requests that can have an answer reach the device, and a constant in the
    // first argument narrows the rows the device looks at: 2 + 4 + 4 + 4 + 4 + 4 pairs.
    let plans = engine.plans(&batch).unwrap();
    assert_eq!(plans.len(), 1);
    assert_eq!(plans[0].sent.iter().map(|s| s.slot).collect::<Vec<_>>(), vec![0, 1, 2, 3, 4, 8]);
    assert_eq!(plans[0].pairs, 22);
    // An answer does not depend on the other requests of its batch.
    for (request, answer) in batch.iter().zip(&expected) {
        assert_eq!(engine.evaluate(std::slice::from_ref(request)).unwrap(), vec![answer.clone()]);
    }
    // What is no request on these relations is an error and never an empty answer.
    assert!(engine.evaluate(&[req("nowhere", vec![Arg::Var(0)], vec![0])]).is_err());
    assert!(engine.evaluate(&[req("edge", vec![Arg::Var(0)], vec![0])]).is_err());
    assert!(engine.evaluate(&[req("edge", vec![Arg::Var(0), Arg::Var(1)], vec![2])]).is_err());
}

#[test]
fn a_batch_that_exceeds_one_plan_is_cut_and_answered_alike() {
    let mut engine = ColumnEngine::new(Cpu, &fixture()).unwrap();
    let batch: Vec<Request> =
        (0..10).map(|i| req("edge", vec![Arg::Var(0), Arg::Var(1)], vec![i % 2])).collect();
    let whole = engine.evaluate(&batch).unwrap();
    engine.max_pairs = 9;
    assert_eq!(engine.plans(&batch).unwrap().iter().map(|p| p.sent.len()).collect::<Vec<_>>(), vec![2; 5]);
    assert_eq!(engine.evaluate(&batch).unwrap(), whole);
    // A request that looks at more rows than a plan is to have gets a plan of its own.
    engine.max_pairs = 3;
    assert_eq!(engine.plans(&batch).unwrap().iter().map(|p| p.sent.len()).collect::<Vec<_>>(), vec![1; 10]);
    assert_eq!(engine.evaluate(&batch).unwrap(), whole);
}

/// A request that looks at more rows than a plan is to have looks at them in pieces. What the pieces
/// find may ascend from one to the next, with the last row of one as the first of the other, or not.
#[test]
fn a_large_relation_is_looked_at_in_pieces() {
    let rng = &mut Rng::new(11);
    let c = |i: usize| Term::Int((i as i64).into());
    let mut rows = Vec::new();
    for i in 0..9 {
        for j in 0..rng.below(12) {
            rows.push(vec![c(i), c((7 * j + i) % 13), c(rng.below(3))]);
        }
    }
    let ext = Extensions::from([(Symbol::new("r"), Tuples::from_rows(rows))]);
    let of = |args: &[Arg], project: &[usize]| req("r", args.to_vec(), project.to_vec());
    let v = Arg::Var;
    let batch = [
        of(&[v(0), v(1), v(2)], &[0]),
        of(&[v(0), v(1), v(2)], &[0, 1, 2]),
        of(&[v(0), v(1), v(2)], &[1]),
        of(&[v(0), v(1), v(2)], &[2, 0]),
        of(&[v(0), v(1), v(2)], &[]),
        of(&[v(0), v(1), Arg::Const(c(1))], &[1, 0]),
        of(&[v(0), v(0), v(2)], &[0]),
        of(&[Arg::Const(c(4)), v(1), v(2)], &[1]),
        of(&[v(0), Arg::Const(c(5)), v(2)], &[2]),
        of(&[v(0), v(1), Arg::Const(c(7))], &[0]),
    ];
    let expected = RowEngine::new(ext.clone()).evaluate(&batch).unwrap();
    assert!(expected[0].len() > 5 && expected[9].is_empty());
    let mut engine = ColumnEngine::new(Cpu, &ext).unwrap();
    for most in 1..=60 {
        engine.max_pairs = most;
        assert_eq!(engine.evaluate(&batch).unwrap(), expected, "{most} rows at a time");
    }
}

#[test]
fn the_reference_device_passes_its_own_conformance_tests() {
    // The comparison of `cpu` with itself checks nothing about the primitives; the batches
    // are compared with the definition of an answer, which is evaluated over rows of terms.
    assert_eq!(check(&Cpu, 1, 300, 1000), Ok(300));
}

/// The kernels in Rust on a device without the memory for a buffer of more elements than this.
struct Small(usize);

impl Launcher for Small {
    type Buffer = <Host as Launcher>::Buffer;

    fn name(&self) -> &str {
        "small"
    }

    fn alloc(&self, len: usize) -> Result<Self::Buffer, String> {
        if len > self.0 { Err(format!("no buffer of {len} elements")) } else { Host.alloc(len) }
    }

    fn upload(&self, data: &[u32]) -> Result<Self::Buffer, String> {
        self.alloc(data.len()).and_then(|_| Host.upload(data))
    }

    fn download(&self, buffer: &Self::Buffer, len: usize) -> Result<Vec<u32>, String> {
        Host.download(buffer, len)
    }

    fn peek(&self, buffer: &Self::Buffer, index: usize) -> Result<u32, String> {
        Host.peek(buffer, index)
    }

    fn run(&self, launches: &[Launch<'_, Self::Buffer>]) -> Result<(), String> {
        Host.run(launches)
    }
}

/// Whichever buffer a device refuses, of a batch or of an evaluation, is an error of the whole,
/// which the engine reports, and never a wrong answer.
#[test]
fn a_buffer_that_a_device_refuses_is_an_error_and_no_answer() {
    let batch: Vec<Request> =
        (0..10).map(|i| req("edge", vec![Arg::Var(0), Arg::Var(1)], vec![i % 2])).collect();
    let whole = ColumnEngine::new(Cpu, &fixture()).unwrap().evaluate(&batch).unwrap();
    let (e, p) = (Symbol::new("e"), Symbol::new("p"));
    let atom = |q: &Symbol, x, y| Atom::new(q, vec![Slot::Var(x), Slot::Var(y)]);
    let mut rules = Rules::default();
    let edges: Vec<_> = (0..12).map(|i| vec![constant(i), constant(i + 1)]).collect();
    rules.tables.insert(e.clone(), Table::from(edges).into());
    rules.arity.extend([(e.clone(), 2), (p.clone(), 2)]);
    rules.rules.push(Rule { head: atom(&p, 0, 1), body: vec![atom(&e, 0, 1)] });
    rules.rules.push(Rule { head: atom(&p, 0, 2), body: vec![atom(&p, 0, 1), atom(&e, 1, 2)] });
    let closure = evaluate(&Cpu, &rules).unwrap();
    let mut errors = std::collections::BTreeSet::new();
    let (mut answered, mut evaluated) = (0, 0);
    for most in 0..400 {
        match ColumnEngine::new(Parallel(Small(most)), &fixture()).and_then(|e| e.evaluate(&batch)) {
            Ok(answers) => {
                assert_eq!(answers, whole, "buffers of {most} elements");
                answered += 1;
            }
            Err(why) => drop(errors.insert(why)),
        }
        match evaluate(&Parallel(Small(most)), &rules) {
            Ok(found) => {
                assert_eq!(found, closure, "buffers of {most} elements");
                evaluated += 1;
            }
            Err(why) => drop(errors.insert(why)),
        }
    }
    assert!(answered > 0 && evaluated > 0, "{answered} batches, {evaluated} evaluations");
    assert!(errors.len() > 10 && errors.iter().all(|why| why.contains("no buffer of")), "{errors:?}");
}

/// A device that is the reference device except for one fault.
#[derive(Clone, Copy)]
struct Faulty(usize);

const FAULTS: [&str; 35] = [
    "the scan is inclusive",
    "the scan total is one too large",
    "compact drops the last index",
    "gather reads the first column for every column",
    "the sort is by the first column only",
    "equal rows are sorted in reverse order",
    "unique compares the first column only",
    "the join pairs come grouped by the right row",
    "the join misses the last pair",
    "difference flags the rows that are in b",
    "matches ignores the equality of two columns",
    "matches compares a constant with the wrong column",
    "project leaves the request number zero",
    "download returns the elements in reverse",
    "assemble reads every range from the start of its buffer",
    "assemble writes the second range over the first",
    "filter takes `≤` for `<`",
    "filter applies the first test only",
    "reduce counts one row too many",
    "reduce sums the elements without their offset",
    "reduce gives the least element for the greatest",
    "reduce counts one row too few in every group but the last",
    "reduce reports no sum that does not fit",
    "arith rounds a quotient towards zero",
    "arith takes the right operand for the left",
    "arith drops a row whose result does not fit",
    "arith keeps a row that divides by zero",
    "product ORs the row of b after the one a names",
    "product leaves the bits of the result at n or beyond",
    "merge puts the rows of b after those of a",
    "merge writes the last row but one for the last",
    "a product of some rows leaves out the last one",
    "a round forgets the last of the tables that are held",
    "a round keeps equal rows",
    "a join with ascending rows misses the last pair",
];

impl Device for Faulty {
    type Buffer = Vec<u32>;
    fn name(&self) -> &str {
        "faulty"
    }
    fn upload(&self, data: &[u32]) -> Result<Vec<u32>, String> {
        Cpu.upload(data)
    }
    fn download(&self, buffer: &Vec<u32>, len: usize) -> Result<Vec<u32>, String> {
        let mut out = Cpu.download(buffer, len)?;
        if self.0 == 13 {
            out.reverse();
        }
        Ok(out)
    }
    fn matches(&self, store: &Vec<u32>, plan: &Vec<u32>, pairs: usize) -> Result<Vec<u32>, String> {
        let mut plan = plan.clone();
        let requests = plan[0] as usize;
        for r in 0..requests {
            let (pattern, arity) = (plan[1 + 7 * r + 3] as usize, plan[1 + 7 * r + 4] as usize);
            for j in 0..arity {
                let kind = plan[pattern + 3 * j + 1];
                if self.0 == 10 && kind == 2 {
                    plan[pattern + 3 * j + 1] = 0;
                }
                if self.0 == 11 && kind == 1 && arity > 1 {
                    plan[pattern + 3 * j] = plan[pattern + 3 * ((j + 1) % arity)];
                }
            }
        }
        Cpu.matches(store, &plan, pairs)
    }
    fn scan(&self, x: &Vec<u32>, n: usize) -> Result<(Vec<u32>, usize), String> {
        let (mut out, total) = Cpu.scan(x, n)?;
        match self.0 {
            0 => out.iter_mut().zip(x).for_each(|(o, v)| *o += v),
            1 => return Ok((out, total + 1)),
            _ => {}
        }
        Ok((out, total))
    }
    fn compact(
        &self,
        flags: &Vec<u32>,
        positions: &Vec<u32>,
        n: usize,
        total: usize,
    ) -> Result<Vec<u32>, String> {
        let mut out = Cpu.compact(flags, positions, n, total)?;
        if self.0 == 2 {
            if let Some(last) = out.last_mut() {
                *last = 0;
            }
        }
        Ok(out)
    }
    fn project(
        &self,
        store: &Vec<u32>,
        plan: &Vec<u32>,
        pairs: &Vec<u32>,
        found: usize,
        width: usize,
    ) -> Result<Vec<u32>, String> {
        let mut out = Cpu.project(store, plan, pairs, found, width)?;
        if self.0 == 12 {
            out[..found].fill(0);
        }
        Ok(out)
    }
    fn assemble(&self, parts: &[(&Vec<u32>, usize, usize)]) -> Result<Vec<u32>, String> {
        let mut out = Cpu.assemble(parts)?;
        // Fault 14: every range is read from the start of its buffer.
        if self.0 == 14 {
            out = Cpu.assemble(&parts.iter().map(|(b, _, len)| (*b, 0, *len)).collect::<Vec<_>>())?;
        }
        // Fault 15: the second range is written where the first one is.
        if self.0 == 15 && parts.len() > 1 && parts[1].2 > 0 && parts[0].2 >= parts[1].2 {
            let (first, second) = (parts[0].2, parts[1].2);
            out.copy_within(first..first + second, 0);
        }
        Ok(out)
    }

    fn gather(
        &self,
        table: &Vec<u32>,
        rows: usize,
        cols: usize,
        index: &Vec<u32>,
        m: usize,
    ) -> Result<Vec<u32>, String> {
        let mut out = Cpu.gather(table, rows, cols, index, m)?;
        if self.0 == 3 {
            for j in 1..cols {
                out.copy_within(0..m, j * m);
            }
        }
        Ok(out)
    }
    fn sort(&self, table: &Vec<u32>, rows: usize, cols: usize) -> Result<Vec<u32>, String> {
        match self.0 {
            4 => Cpu.sort(table, rows, 1),
            5 => {
                let mut perm: Vec<u32> = (0..rows as u32).rev().collect();
                let row = |i: u32| (0..cols).map(move |j| table[j * rows + i as usize]);
                perm.sort_by(|a, b| row(*a).cmp(row(*b)));
                Ok(perm)
            }
            _ => Cpu.sort(table, rows, cols),
        }
    }
    fn join_ascending(
        &self,
        a: &Vec<u32>,
        n: usize,
        b: &Vec<u32>,
        m: usize,
        cols: usize,
    ) -> Result<(Vec<u32>, Vec<u32>, usize), String> {
        let (mut left, mut right, mut total) = self.join(a, n, b, m, cols)?;
        if self.0 == 34 && total > 0 {
            total -= 1;
            left.pop();
            right.pop();
        }
        Ok((left, right, total))
    }
    fn fresh(
        &self,
        table: &Vec<u32>,
        rows: usize,
        cols: usize,
        held: &[(&Vec<u32>, usize)],
    ) -> Result<Option<(Vec<u32>, usize)>, String> {
        if self.0 != 33 {
            let some = if self.0 == 32 { held.len().saturating_sub(1) } else { held.len() };
            return Cpu.fresh(table, rows, cols, &held[..some]);
        }
        let (mut table, mut rows) = (table.clone(), rows);
        for (b, m) in held {
            let flags = Cpu.difference(&table, rows, b, *m, cols)?;
            let (positions, found) = Cpu.scan(&flags, rows)?;
            let index = Cpu.compact(&flags, &positions, rows, found)?;
            (table, rows) = (Cpu.gather(&table, rows, cols, &index, found)?, found);
        }
        Ok(Some((table, rows)))
    }
    fn unique(&self, table: &Vec<u32>, rows: usize, cols: usize) -> Result<Vec<u32>, String> {
        Cpu.unique(table, rows, if self.0 == 6 { 1 } else { cols })
    }
    fn join(
        &self,
        a: &Vec<u32>,
        n: usize,
        b: &Vec<u32>,
        m: usize,
        cols: usize,
    ) -> Result<(Vec<u32>, Vec<u32>, usize), String> {
        let (mut left, mut right, mut total) = Cpu.join(a, n, b, m, cols)?;
        match self.0 {
            7 => {
                let mut pairs: Vec<(u32, u32)> = right.iter().copied().zip(left.iter().copied()).collect();
                pairs.sort();
                (right, left) = pairs.into_iter().unzip();
            }
            8 if total > 0 => {
                total -= 1;
                left.pop();
                right.pop();
            }
            _ => {}
        }
        Ok((left, right, total))
    }
    fn difference(
        &self,
        a: &Vec<u32>,
        n: usize,
        b: &Vec<u32>,
        m: usize,
        cols: usize,
    ) -> Result<Vec<u32>, String> {
        let mut out = Cpu.difference(a, n, b, m, cols)?;
        if self.0 == 9 {
            out.iter_mut().for_each(|f| *f ^= 1);
        }
        Ok(out)
    }
    fn merge(&self, a: &Vec<u32>, n: usize, b: &Vec<u32>, m: usize, cols: usize) -> Result<Vec<u32>, String> {
        if self.0 == 29 {
            let parts: Vec<_> = (0..cols).flat_map(|c| [(a, c * n, n), (b, c * m, m)]).collect();
            return Cpu.assemble(&parts);
        }
        let mut out = Cpu.merge(a, n, b, m, cols)?;
        if self.0 == 30 && n + m > 1 {
            out.chunks_mut(n + m).for_each(|column| column[n + m - 1] = column[n + m - 2]);
        }
        Ok(out)
    }
    fn filter(&self, table: &Vec<u32>, rows: usize, cols: usize, tests: &[u32]) -> Result<Vec<u32>, String> {
        let mut tests = tests.to_vec();
        if self.0 == 16 {
            tests.chunks_mut(TEST).filter(|t| t[0] == LT).for_each(|t| t[0] = LE);
        }
        if self.0 == 17 {
            tests.truncate(TEST);
        }
        Cpu.filter(table, rows, cols, &tests)
    }
    fn reduce(
        &self,
        table: &Vec<u32>,
        rows: usize,
        cols: usize,
        keys: usize,
        op: u32,
        value: usize,
    ) -> Result<(Vec<u32>, usize), String> {
        let op = if self.0 == 20 && op == GREATEST { LEAST } else { op };
        let (mut out, groups) = match Cpu.reduce(table, rows, cols, keys, op, value) {
            Err(_) if self.0 == 22 => return Ok((vec![0; keys + 1], 1)),
            other => other?,
        };
        let starts = streamlog_delta::device::group_starts(table, rows, keys);
        for g in 0..groups {
            let at = keys * groups + g;
            let (start, end) = (starts[g], starts.get(g + 1).copied().unwrap_or(rows));
            match self.0 {
                18 if op == COUNT => out[at] += 1,
                19 if op == SUM => {
                    out[at] = (start..end).fold(0u32, |a, i| a.wrapping_add(table[value * rows + i]));
                }
                21 if op == COUNT && g + 1 < groups => out[at] -= 1,
                _ => {}
            }
        }
        Ok((out, groups))
    }
    fn arith(
        &self,
        table: &Vec<u32>,
        rows: usize,
        cols: usize,
        op: u32,
        operands: &[u32],
    ) -> Result<(Vec<u32>, Vec<u32>), String> {
        let mut operands = operands.to_vec();
        if self.0 == 24 && operands.len() == 4 {
            operands.copy_within(2..4, 0);
        }
        let (mut results, mut flags) = match Cpu.arith(table, rows, cols, op, &operands) {
            Err(_) if self.0 == 25 => return Ok((vec![0; rows], vec![0; rows])),
            other => other?,
        };
        let number = |k: usize, i: usize| streamlog_delta::device::operand_of(table, rows, &operands, k, i);
        for i in 0..rows {
            let (a, b) = (number(0, i), number(1, i));
            if self.0 == 23 && op == DIV && b != 0 {
                results[i] = streamlog_delta::device::number(a / b).unwrap_or(results[i]);
            }
            if self.0 == 26 && b == 0 {
                flags[i] = 1;
            }
        }
        Ok((results, flags))
    }
    fn product(&self, a: &Vec<u32>, b: &Vec<u32>, n: usize) -> Result<Vec<u32>, String> {
        let mut out = Cpu.product(a, b, n)?;
        let w = n.div_ceil(32);
        if (self.0 == 27 || self.0 == 28) && w > 0 {
            for i in 0..n {
                let row = &mut out[i * w..(i + 1) * w];
                row.fill(0);
                for k in 0..n {
                    if a[i * w + k / 32] >> (k % 32) & 1 == 1 {
                        let from = if self.0 == 27 { (k + 1) % n } else { k };
                        for j in 0..w {
                            row[j] |= b[from * w + j];
                        }
                    }
                }
                if self.0 == 27 {
                    row[w - 1] &= streamlog_delta::device::last_mask(n);
                }
            }
        }
        Ok(out)
    }
    fn product_of_rows(&self, a: &Vec<u32>, rows: usize, b: &Vec<u32>, n: usize) -> Result<Vec<u32>, String> {
        let mut out = Cpu.product_of_rows(a, rows, b, n)?;
        if self.0 == 31 && rows > 0 {
            let w = n.div_ceil(32);
            out[(rows - 1) * w..].fill(0);
        }
        Ok(out)
    }
}

/// The product of bit matrices given as sets of pairs, by its definition.
fn compose(a: &[(usize, usize)], b: &[(usize, usize)]) -> std::collections::BTreeSet<(usize, usize)> {
    a.iter()
        .flat_map(|&(i, k)| b.iter().filter(move |&&(k2, _)| k2 == k).map(move |&(_, j)| (i, j)))
        .collect()
}

/// A bit matrix of `n` columns with these pairs set, and every padding bit set as well.
fn matrix(n: usize, pairs: &[(usize, usize)]) -> Vec<u32> {
    let w = n.div_ceil(32);
    let mut m = vec![0; n * w];
    for i in 0..n {
        if w > 0 {
            m[i * w + w - 1] |= !streamlog_delta::device::last_mask(n);
        }
    }
    for &(i, j) in pairs {
        m[i * w + j / 32] |= 1 << (j % 32);
    }
    m
}

#[test]
fn product_is_the_composition_of_relations() {
    // A8: row i of the product holds j when some k has (i, k) in a and (k, j) in b. The
    // padding bits of the inputs are all set: those of a are ignored, those of the result
    // cleared.
    fn on<D: Device>(d: &D) {
        for n in [0usize, 1, 5, 32, 33, 70] {
            let a: Vec<(usize, usize)> = (0..n).map(|i| (i, (i * 7 + 3) % n.max(1))).collect();
            let b: Vec<(usize, usize)> =
                (0..n).flat_map(|i| [(i, (i + 1) % n.max(1)), (i, (i * i) % n.max(1))]).collect();
            let (ma, mb) = (d.upload(&matrix(n, &a)).unwrap(), d.upload(&matrix(n, &b)).unwrap());
            let found = d.product(&ma, &mb, n).unwrap();
            let found = d.download(&found, n * n.div_ceil(32)).unwrap();
            let expected = compose(&a, &b);
            let mut clean = matrix(n, &expected.iter().copied().collect::<Vec<_>>());
            let w = n.div_ceil(32);
            for i in 0..n {
                clean[i * w + w - 1] &= streamlog_delta::device::last_mask(n);
            }
            assert_eq!(found, clean, "{}, n = {n}", d.name());
        }
        let (short, whole) = (d.upload(&[0; 3]).unwrap(), d.upload(&[0; 4]).unwrap());
        assert!(d.product(&short, &whole, 4).is_err(), "{}: a matrix too short", d.name());
    }
    on(&Cpu);
    on(&streamlog_delta::Cores::with(3, 1));
    let host = streamlog_delta::Parallel(streamlog_delta::Host);
    for n in [0usize, 1, 33, 70] {
        let a: Vec<(usize, usize)> = (0..n).map(|i| (i, (i * 5 + 1) % n.max(1))).collect();
        let (ma, mb) = (matrix(n, &a), matrix(n, &a));
        let expected = Cpu.product(&ma, &mb, n).unwrap();
        let found = host.product(&host.upload(&ma).unwrap(), &host.upload(&mb).unwrap(), n).unwrap();
        assert_eq!(host.download(&found, n * n.div_ceil(32)).unwrap(), expected, "host, n = {n}");
    }
}

#[test]
fn several_devices_compute_a_product_together() {
    use streamlog_delta::{Cores, Multiplier, Products, Together};
    let devices = [Cores::with(1, 1), Cores::with(2, 1), Cores::with(3, 1)];
    let rng = &mut Rng::new(31);
    // Also fewer rows than devices, and none.
    for n in [0usize, 1, 2, 3, 4, 31, 32, 33, 70, 200] {
        let w = n.div_ceil(32);
        let mut bits =
            || (0..n * w).map(|_| (rng.below(1 << 32) & rng.below(1 << 32)) as u32).collect::<Vec<u32>>();
        let (a, b) = (bits(), bits());
        let expected = Products(&Cpu).product(&a, &b, n).unwrap();
        for some in 1..=devices.len() {
            let found = Together::of(devices[..some].iter().collect()).product(&a, &b, n);
            assert_eq!(found.unwrap(), expected, "{some} devices, n = {n}");
        }
        if n > 0 {
            let short = Together::of(devices.iter().collect()).product(&a[1..], &b, n);
            assert!(short.is_err(), "a matrix too short");
        }
    }
    assert_eq!(Together::of(devices.iter().take(2).collect()).name(), "cores and cores");
}

#[test]
fn arith_computes_as_the_built_ins_do() {
    fn z(n: i64) -> u32 {
        (i64::from(ZERO) + n) as u32
    }
    // Two columns of numbers: a = 7 −7 7 −7 5, b = 2 2 −2 −2 0.
    let table: Vec<u32> = [7, -7, 7, -7, 5, 2, 2, -2, -2, 0].map(z).to_vec();
    let both = [COLUMN, 0, COLUMN, 1];
    // The quotient and the remainder round towards negative infinity (B12, B13); a division
    // by zero has no result (B11).
    let cases: [(u32, [i64; 5]); 5] = [
        (ADD, [9, -5, 5, -9, 5]),
        (SUB, [5, -9, 9, -5, 5]),
        (MUL, [14, -14, -14, 14, 0]),
        (DIV, [3, -4, -4, 3, 0]),
        (MOD, [1, 1, -1, -1, 0]),
    ];
    fn on<D: Device>(d: &D, table: &[u32], cases: &[(u32, [i64; 5])], both: &[u32]) {
        let t = d.upload(table).unwrap();
        for (op, expected) in cases {
            let (r, f) = d.arith(&t, 5, 2, *op, both).unwrap();
            let (results, flags) = (d.download(&r, 5).unwrap(), d.download(&f, 5).unwrap());
            let division = *op == DIV || *op == MOD;
            assert_eq!(flags, vec![1, 1, 1, 1, u32::from(!division)], "{} {op}", d.name());
            for i in 0..4 + usize::from(!division) {
                assert_eq!(results[i], z(expected[i]), "{} {op} row {i}", d.name());
            }
        }
        // A number as an operand.
        let (r, f) = d.arith(&t, 5, 2, SUB, &[CODE, z(-1), COLUMN, 1]).unwrap();
        assert_eq!(d.download(&r, 5).unwrap(), [-3, -3, 1, 1, -1].map(z));
        assert_eq!(d.download(&f, 5).unwrap(), vec![1; 5]);
        // A result outside the numbers that fit is an error, not a dropped row: −2³¹ / −1,
        // −2³¹ − 1, (2³¹ − 2) + 1, and a product of two large numbers.
        let edges = d
            .upload(&[-2_147_483_648, -2_147_483_648, 2_147_483_646, 65_536, -1, 1, 1, 65_536].map(z))
            .unwrap();
        for (op, row) in [(DIV, 0), (SUB, 1), (ADD, 2), (MUL, 3)] {
            let one = d
                .upload(&[d.download(&edges, 8).unwrap()[row], d.download(&edges, 8).unwrap()[4 + row]])
                .unwrap();
            assert!(d.arith(&one, 1, 2, op, both).is_err(), "{} {op}", d.name());
        }
        // Arguments the table does not have; no rows.
        for (op, operands) in [
            (5, both),
            (ADD, &[COLUMN, 2, COLUMN, 1][..]),
            (ADD, &[2, 0, COLUMN, 1][..]),
            (ADD, &[COLUMN, 0][..]),
        ] {
            assert!(d.arith(&t, 5, 2, op, operands).is_err(), "{} {op} {operands:?}", d.name());
        }
        assert_eq!(d.download(&d.arith(&t, 0, 2, ADD, both).unwrap().1, 0).unwrap(), Vec::<u32>::new());
    }
    on(&Cpu, &table, &cases, &both);
    on(&streamlog_delta::Parallel(streamlog_delta::Host), &table, &cases, &both);
    on(&streamlog_delta::Cores::with(3, 1), &table, &cases, &both);
}

#[test]
fn reduce_aggregates_each_run_of_equal_keys() {
    // Keys 1 1 1 2 2 5; numbers −1 2 3 10 −10 7 in the second column.
    fn z(n: i64) -> u32 {
        (i64::from(ZERO) + n) as u32
    }
    let table: Vec<u32> = [1, 1, 1, 2, 2, 5].into_iter().chain([-1, 2, 3, 10, -10, 7].map(z)).collect();
    let cases: Vec<(usize, u32, usize, Vec<u32>)> = vec![
        (1, COUNT, 0, vec![1, 2, 5, z(3), z(2), z(1)]),
        (1, SUM, 1, vec![1, 2, 5, z(4), z(0), z(7)]),
        (1, LEAST, 1, vec![1, 2, 5, z(-1), z(-10), z(7)]),
        (1, GREATEST, 1, vec![1, 2, 5, z(3), z(10), z(7)]),
        (0, COUNT, 9, vec![z(6)]),
        (0, SUM, 1, vec![z(11)]),
        (
            2,
            COUNT,
            0,
            [1, 1, 1, 2, 2, 5].into_iter().chain([-1, 2, 3, 10, -10, 7].map(z)).chain([z(1); 6]).collect(),
        ),
    ];
    fn on<D: Device>(d: &D, table: &[u32], cases: &[(usize, u32, usize, Vec<u32>)]) {
        let t = d.upload(table).unwrap();
        for (keys, op, value, expected) in cases {
            let (out, groups) = d.reduce(&t, 6, 2, *keys, *op, *value).unwrap();
            assert_eq!(d.download(&out, (keys + 1) * groups).unwrap(), *expected, "{} {keys} {op}", d.name());
        }
        // A group is a run: unsorted keys make a group of each run.
        let runs = d.upload(&[1, 2, 1, z(5), z(6), z(7)]).unwrap();
        let (out, groups) = d.reduce(&runs, 3, 2, 1, SUM, 1).unwrap();
        assert_eq!(d.download(&out, 2 * groups).unwrap(), vec![1, 2, 1, z(5), z(6), z(7)]);
        // No rows, no groups; sums that do not fit; arguments the table does not have.
        assert_eq!(d.reduce(&t, 0, 2, 1, COUNT, 0).unwrap().1, 0);
        let big = d.upload(&[0, 0, z(2_147_483_646), z(1)]).unwrap();
        assert!(d.reduce(&big, 2, 2, 1, SUM, 1).is_err(), "{}", d.name());
        let greatest = d.upload(&[0, z(2_147_483_646)]).unwrap();
        assert_eq!(
            d.download(&d.reduce(&greatest, 1, 2, 1, SUM, 1).unwrap().0, 2).unwrap(),
            vec![0, u32::MAX - 1]
        );
        let low = d.upload(&[0, 0, z(-2_147_483_648), z(-1)]).unwrap();
        assert!(d.reduce(&low, 2, 2, 1, SUM, 1).is_err(), "{}", d.name());
        for (keys, op, value) in [(1, 4, 1), (3, COUNT, 0), (1, SUM, 2), (1, LEAST, 2)] {
            assert!(d.reduce(&t, 6, 2, keys, op, value).is_err(), "{} {keys} {op} {value}", d.name());
        }
        assert!(d.reduce(&t, 6, 2, 1, COUNT, 7).is_ok(), "a count reads no value column");
    }
    on(&Cpu, &table, &cases);
    on(&streamlog_delta::Parallel(streamlog_delta::Host), &table, &cases);
    on(&streamlog_delta::Cores::with(3, 1), &table, &cases);
}

#[test]
fn filter_compares_codes_and_refuses_a_list_it_cannot_read() {
    use streamlog_delta::{Cores, Host, Parallel};
    // Columns 0 and 1 of three rows: (0, 1), (2, 2), (5, 3).
    let table = vec![0, 2, 5, 1, 2, 3];
    let lt = [LT, COLUMN, 0, COLUMN, 1];
    let le_code = [LE, COLUMN, 0, CODE, 2];
    let both: Vec<u32> = lt.iter().chain(&le_code).copied().collect();
    let cases: [(&[u32], [u32; 3]); 4] =
        [(&lt, [1, 0, 0]), (&le_code, [1, 1, 0]), (&both, [1, 0, 0]), (&[], [1, 1, 1])];
    let bad: [&[u32]; 4] = [
        &[LT, COLUMN, 0, COLUMN],
        &[7, COLUMN, 0, COLUMN, 1],
        &[LT, COLUMN, 2, CODE, 0],
        &[LT, 5, 0, CODE, 0],
    ];
    fn on<D: Device>(d: &D, table: &[u32], cases: &[(&[u32], [u32; 3])], bad: &[&[u32]]) {
        let t = d.upload(table).unwrap();
        for (tests, flags) in cases {
            assert_eq!(d.download(&d.filter(&t, 3, 2, tests).unwrap(), 3).unwrap(), flags, "{}", d.name());
        }
        for tests in bad {
            assert!(d.filter(&t, 3, 2, tests).is_err(), "{} reads {tests:?}", d.name());
        }
        // No rows: no flags, whatever the tests.
        assert_eq!(d.download(&d.filter(&t, 0, 2, cases[0].0).unwrap(), 0).unwrap(), Vec::<u32>::new());
    }
    assert_eq!(TEST, 5);
    on(&Cpu, &table, &cases, &bad);
    on(&Parallel(Host), &table, &cases, &bad);
    on(&Cores::with(3, 1), &table, &cases, &bad);
}

#[test]
fn the_conformance_tests_find_every_fault_of_a_faulty_device() {
    for (fault, what) in FAULTS.iter().enumerate() {
        let found = check(&Faulty(fault), 7, 200, 300);
        assert!(found.is_err(), "the tests pass a device on which {what}");
    }
    // The same wrapper without a fault passes.
    assert_eq!(check(&Faulty(usize::MAX), 7, 200, 300), Ok(200));
}

#[test]
fn the_kernels_on_the_host_agree_with_the_reference_device() {
    use streamlog_delta::{Host, Parallel};
    let device = Parallel(Host);
    assert_eq!(device.name(), "host");
    assert_eq!(check(&device, 11, 400, 1000), Ok(400));
    // The engine over the kernels answers the hand-made batch as the definition does.
    let engine = ColumnEngine::new(device, &fixture()).unwrap();
    let batch = vec![
        req("edge", vec![Arg::Const(constant(0)), Arg::Var(1)], vec![1]),
        req("rel", vec![Arg::Var(0), Arg::Var(0)], vec![0]),
        req("edge", vec![Arg::Var(0), Arg::Var(1)], vec![]),
        req("nos", vec![Arg::Var(0)], vec![0]),
    ];
    assert_eq!(engine.evaluate(&batch).unwrap(), RowEngine::new(fixture()).evaluate(&batch).unwrap());
}

/// Some primitives of `cores` on plain lists, as `cpu` has them.
struct OnLists(streamlog_delta::Cores);

impl OnLists {
    fn sort(&self, t: &[u32], rows: usize, cols: usize) -> Result<Vec<u32>, String> {
        Ok(self.0.sort(&self.0.upload(t)?, rows, cols)?.to_vec())
    }

    fn unique(&self, t: &[u32], rows: usize, cols: usize) -> Result<Vec<u32>, String> {
        Ok(self.0.unique(&self.0.upload(t)?, rows, cols)?.to_vec())
    }

    fn join(&self, a: &[u32], n: usize, b: &[u32], m: usize, cols: usize) -> Joined {
        let (left, right, total) = self.0.join(&self.0.upload(a)?, n, &self.0.upload(b)?, m, cols)?;
        Ok((left.to_vec(), right.to_vec(), total))
    }

    fn difference(&self, a: &[u32], n: usize, b: &[u32], m: usize, c: usize) -> Result<Vec<u32>, String> {
        Ok(self.0.difference(&self.0.upload(a)?, n, &self.0.upload(b)?, m, c)?.to_vec())
    }

    fn merge(&self, a: &[u32], n: usize, b: &[u32], m: usize, cols: usize) -> Result<Vec<u32>, String> {
        Ok(self.0.merge(&self.0.upload(a)?, n, &self.0.upload(b)?, m, cols)?.to_vec())
    }
}

type Joined = Result<(Vec<u32>, Vec<u32>, usize), String>;

#[test]
fn the_primitives_on_every_core_agree_with_the_reference_device() {
    use streamlog_delta::Cores;
    // A grain of one cuts even the shortest input into as many parts as there are threads,
    // so every boundary between parts is crossed; odd numbers of threads give parts of
    // unequal length, and three threads leave an odd run in every round of the merge.
    for (threads, grain) in [(1, 1), (2, 1), (3, 1), (5, 2), (7, 5), (16, 64)] {
        let device = Cores::with(threads, grain);
        assert_eq!(device.name(), "cores");
        let found = check(&device, 23 + threads as u64, 150, 1000);
        assert_eq!(found, Ok(150), "{threads} threads, grain {grain}");
    }
    // The default grain, on inputs long enough to be cut by it.
    assert_eq!(check(&Cores::with(16, Cores::GRAIN), 29, 40, 70_000), Ok(40));
    // Rows are packed into 64 bits or 128 where they fit, and compared column by column where
    // they do not: columns of every width, with elements on both sides of a power of two.
    let device = OnLists(Cores::with(4, 1));
    let mut mixed = 1u32;
    for (cols, bits) in [(1, 32), (2, 11), (2, 28), (2, 29), (3, 32), (4, 13), (4, 30), (4, 32), (5, 32)] {
        let (n, m) = (200, 150);
        let mut table = |rows: usize| -> Vec<u32> {
            let next = |_| {
                mixed = mixed.wrapping_mul(1_664_525).wrapping_add(1_013_904_223);
                let near = (mixed >> 24) % 4;
                // Few distinct elements, so that rows are equal often; one in four has all its bits.
                if near == 3 { u32::MAX >> (32 - bits) } else { (1u32 << (bits - 1)) - 1 + near }
            };
            (0..cols * rows).map(next).collect()
        };
        let (a, b) = (table(n), table(m));
        assert_eq!(device.sort(&a, n, cols), Cpu.sort(&a, n, cols), "{cols} columns of {bits} bits");
        // Every element of the second table is shifted out of the range of the first, or not.
        let low: Vec<u32> = b.iter().map(|x| x >> 1).collect();
        for b in [&b, &low] {
            assert_eq!(device.join(&a, n, b, m, cols), Cpu.join(&a, n, b, m, cols), "{cols} of {bits}");
            assert_eq!(device.join(b, m, &a, n, cols), Cpu.join(b, m, &a, n, cols), "{cols} of {bits}");
        }
    }
    // The empty key: every row is equal to every other.
    assert_eq!(device.sort(&[], 7, 0), Cpu.sort(&vec![], 7, 0));
    assert_eq!(device.join(&[], 7, &[], 5, 0), Cpu.join(&vec![], 7, &vec![], 5, 0));
    // Five columns.
    let rows = 300;
    let wide: Vec<u32> = (0..5 * rows as u32).map(|v| (v * 7919) % 4 + u32::from(v % 3 == 0)).collect();
    assert_eq!(device.sort(&wide, rows, 5), Cpu.sort(&wide, rows, 5));
    assert_eq!(device.unique(&wide, rows, 5), Cpu.unique(&wide, rows, 5));
    assert_eq!(device.join(&wide, rows, &wide, rows, 5), Cpu.join(&wide, rows, &wide, rows, 5));
    let order = Cpu.sort(&wide, rows, 5).unwrap();
    let sorted = Cpu.gather(&wide, rows, 5, &order, rows).unwrap();
    let flags = Cpu.unique(&sorted, rows, 5).unwrap();
    let (positions, distinct) = Cpu.scan(&flags, rows).unwrap();
    let firsts = Cpu.compact(&flags, &positions, rows, distinct).unwrap();
    let b = Cpu.gather(&sorted, rows, 5, &firsts, distinct).unwrap();
    let a: Vec<u32> = wide.iter().map(|v| v ^ 1).collect();
    assert_eq!(device.difference(&a, rows, &b, distinct, 5), Cpu.difference(&a, rows, &b, distinct, 5));
    assert_eq!(device.difference(&wide, rows, &b, distinct, 5), Cpu.difference(&wide, rows, &b, distinct, 5));
    assert_eq!(device.merge(&sorted, rows, &b, distinct, 5), Cpu.merge(&sorted, rows, &b, distinct, 5));
    assert_eq!(device.merge(&b, distinct, &sorted, rows, 5), Cpu.merge(&b, distinct, &sorted, rows, 5));
}

#[test]
fn every_kernel_is_in_the_source_once_with_the_buffers_it_declares() {
    use streamlog_delta::kernels::{CUDA, Kernel, METAL, OPENCL, SOURCE};
    for kernel in Kernel::ALL {
        let head = format!("KERNEL({}) ", kernel.name());
        assert_eq!(SOURCE.matches(&head).count(), 1, "{head}");
        let line = SOURCE.lines().find(|l| l.starts_with(&head)).unwrap();
        let (inputs, outputs) = kernel.buffers();
        assert!(line.starts_with(&format!("{head}PARAMETERS, ")), "{line}");
        assert_eq!(line.matches("RO_ARG(").count(), inputs, "{line}");
        assert_eq!(line.matches("RW_ARG(").count(), outputs, "{line}");
        // The buffers are numbered in the order of the arguments, after the parameters.
        let numbers: Vec<usize> =
            line.split("_ARG(").skip(1).map(|s| s.split(',').next().unwrap().parse().unwrap()).collect();
        assert_eq!(numbers, (1..1 + inputs + outputs).collect::<Vec<_>>(), "{line}");
        assert!(line.ends_with("END_ARGS"), "{line}");
        // The highest parameter the kernel reads is the last one it declares.
        let body: String = SOURCE.split(&head).nth(1).unwrap().split("\nKERNEL(").next().unwrap().to_string();
        let highest = (0..8).rev().find(|i| body.contains(&format!("P({i})"))).unwrap();
        assert_eq!(highest + 1, kernel.parameters(), "{}", kernel.name());
        assert!(kernel.parameters() <= Kernel::PARAMETERS, "{}", kernel.name());
    }
    assert_eq!(SOURCE.matches("\nKERNEL(").count(), Kernel::ALL.len());
    // Every prelude defines every word the source uses.
    for prelude in [METAL, OPENCL, CUDA] {
        for word in [
            "u32;",
            "i64;",
            "FN",
            "RO ",
            "PARAMETERS ",
            "P(i) ",
            "RO_ARG(i, name)",
            "RW_ARG(i, name)",
            "KERNEL(name)",
            "END_ARGS",
            "GID",
        ] {
            assert!(prelude.contains(word), "a prelude lacks `{word}`");
        }
    }
}

/// The rule sets of `device check` (its 300 rounds from seed 1) contain aggregates that
/// compare their value with a variable an earlier atom binds and nothing after them reads,
/// and the engine on `cpu` agrees with the definition on them. The bulk engine once dropped
/// such a variable and bound it anew (fixed in `0.3.0`); before register C30 no rule set of
/// `device check` had the shape, and with the fix undone `device check` now fails at
/// seed 26 on every device. If the generator changes, this keeps the shape in its rounds.
#[test]
fn device_check_compares_aggregates_with_variables_nothing_else_reads() {
    let mut shapes = 0;
    for round in 1..=300u64 {
        let rules = conformance::rules(&mut Rng::new(round ^ 0x7e57_ab1e));
        let mut here = 0;
        for rule in &rules.rules {
            for (i, atom) in rule.body.iter().enumerate() {
                let Some(Slot::Var(r)) = atom.aggregate.as_ref().map(|a| a.result.clone()) else { continue };
                let bound_before =
                    rule.body[..i].iter().any(|a| a.aggregate.is_none() && a.args.contains(&Slot::Var(r)));
                let read_after = rule.head.args.contains(&Slot::Var(r))
                    || atom.args.contains(&Slot::Var(r))
                    || rule.body[i + 1..].iter().any(|a| a.args.contains(&Slot::Var(r)));
                here += usize::from(bound_before && !read_after);
            }
        }
        if here > 0 {
            shapes += here;
            let found = evaluate(&Cpu, &rules).map(|e| e.rows());
            assert_eq!(found, naive(&rules), "round {round}: the engine differs from the definition");
        }
    }
    eprintln!("{shapes} aggregates compare with a variable nothing after them reads");
    assert!(shapes >= 10, "only {shapes} such aggregates in the rounds of `device check`");
}

/// `ext(p)` with its components spread over two devices (as `xpu` spreads them): the second
/// device does compute components. With `cpu` there, every result is the result on `cpu`;
/// with a device whose downloads come back reversed, some result is wrong or refused.
#[test]
fn spread_components_are_computed_on_every_site() {
    let (mut same, mut caught) = (0, 0);
    for seed in 0..300 {
        let rules = conformance::rules(&mut Rng::new(seed));
        let alone = evaluate(&Cpu, &rules).unwrap_or_else(|why| panic!("seed {seed}: {why}"));
        let two = evaluate_spread(&[Site::on(&Cpu), Site::on(&Cpu)], &rules);
        assert_eq!(two.as_ref(), Ok(&alone), "seed {seed}: two sites differ from one");
        same += 1;
        let faulty = Faulty(13);
        caught +=
            usize::from(evaluate_spread(&[Site::on(&Cpu), Site::on(&faulty)], &rules) != Ok(alone.clone()));
        // Ten thousand times slower, the second site gets no component of these small waves.
        let slow = evaluate_spread(&[Site::on(&Cpu), Site::on(&faulty).speed(0.0001)], &rules);
        assert_eq!(slow, Ok(alone), "seed {seed}: a component went to the slow site");
    }
    eprintln!("{same} spread evaluations equal to `cpu`; a faulty second site showed in {caught}");
    assert!(caught > 0, "no component was computed on the second site");
}

/// A component may go on at another site after any round: with a first site that is cheap for
/// few rows and a second one that is cheap for many, components move there and back between
/// their rounds, and the relations, the rounds and the inferences are those of one device. A
/// second site whose downloads come back reversed shows that it computes, and that what it
/// computed goes back.
#[test]
fn components_that_move_between_their_rounds_are_those_of_one_device() {
    let few = || Arc::new(Pace::measured(&[(0, 0.0), (10, 10.0)]));
    let many = || Arc::new(Pace::measured(&[(0, 2.5), (10, 2.5)]));
    let (mut there, mut back, mut caught) = (0, 0, 0);
    for seed in 0..1200 {
        let rules = conformance::rules(&mut Rng::new(seed));
        let alone = evaluate(&Cpu, &rules).unwrap_or_else(|why| panic!("seed {seed}: {why}"));
        let cores = Cores::with(3, 1);
        let found = evaluate_spread(&[Site::on(&Cpu).pace(few()), Site::on(&cores).pace(many())], &rules);
        assert_eq!(found.as_ref(), Ok(&alone), "seed {seed}: components that move differ");
        for c in &found.unwrap().components {
            assert!(c.moves.last().is_none_or(|(_, to)| *to == c.site), "seed {seed}: {:?}", c.moves);
            assert!(c.moves.iter().all(|(round, _)| (1..c.rounds.len()).contains(round)), "seed {seed}");
            there += c.moves.iter().filter(|(_, to)| *to == 1).count();
            back += c.moves.iter().filter(|(_, to)| *to == 0).count();
        }
        let faulty = Faulty(13);
        let sites = [Site::on(&Cpu).pace(few()), Site::on(&faulty).pace(many())];
        caught += usize::from(evaluate_spread(&sites, &rules) != Ok(alone));
    }
    eprintln!("{there} moves to the second site and {back} back; a faulty one showed in {caught}");
    assert!(there > 20 && back > 20 && caught > 20, "{there}, {back}, {caught}");
}

/// What an engine says about the work of a batch, by which `xpu` chooses a member; and an
/// engine on another device over the same extensions, which gives the same answers.
#[test]
fn an_engine_says_how_much_work_a_batch_is_and_is_copied_to_another_device() {
    // `r`: the pairs (i, j) with i < 10 and j < i, 45 rows over ten constants.
    let r = Symbol::new("r");
    let mut rows: Vec<Vec<_>> =
        (0..10).flat_map(|i| (0..i).map(move |j| vec![constant(i), constant(j)])).collect();
    rows.sort_by(|a, b| streamlog_delta::tuple_cmp(a, b));
    let ext = BTreeMap::from([(r.clone(), Tuples::from(rows))]);
    let engine = ColumnEngine::new(Cpu, &ext).unwrap();
    let ask = |args: Vec<Arg>| Request { pred: r.clone(), args, project: vec![0, 1], template: None };
    let work = |batch: &[Request]| engine.work(batch);
    let (first, second) = (Arg::Const(constant(7)), Arg::Const(constant(3)));
    // A constant in the first argument selects a range; one in the second leaves a tenth.
    assert_eq!(work(&[ask(vec![first.clone(), Arg::Var(1)])]), Some(Work::rows(7)));
    assert_eq!(work(&[ask(vec![Arg::Var(0), Arg::Var(1)])]), Some(Work::rows(45)));
    assert_eq!(work(&[ask(vec![Arg::Var(0), second.clone()])]), Some(Work { rows: 4, looked_at: 41 }));
    assert_eq!(work(&[ask(vec![Arg::Var(0), Arg::Var(0)])]), Some(Work { rows: 4, looked_at: 41 }));
    assert_eq!(work(&[ask(vec![first.clone(), second.clone()])]), Some(Work { rows: 1, looked_at: 6 }));
    // A constant that no row has is no work; a batch is the sum of its requests.
    let none = ask(vec![Arg::Const(constant(99)), Arg::Var(1)]);
    assert_eq!(work(std::slice::from_ref(&none)), Some(Work::default()));
    let batch = [none, ask(vec![first, Arg::Var(1)]), ask(vec![Arg::Var(0), second])];
    assert_eq!(work(&batch), Some(Work { rows: 11, looked_at: 41 }));
    let elsewhere = Request { pred: Symbol::new("q"), args: vec![], project: vec![], template: None };
    assert_eq!(work(&[elsewhere]), None);

    let copy = engine.on(Cores::with(3, 1)).unwrap();
    assert_eq!(copy.device(), "cores");
    let answers = copy.evaluate(&batch).unwrap();
    assert_eq!(answers, RowEngine::new(ext).evaluate(&batch).unwrap());
    assert_eq!(answers[1].len(), 7);
    assert_eq!(copy.work(&batch), engine.work(&batch));
}

/// A host may put relations of two evaluations into one engine. Their codes are of two dictionaries,
/// in which one number is two constants, so the engine makes one of its own for both.
#[test]
fn relations_of_two_evaluations_are_not_taken_for_codes_of_one_dictionary() {
    let evaluated = |name: &str, first: usize| {
        let (table, copy) = (Symbol::new(&format!("{name}0")), Symbol::new(name));
        let rows: Vec<_> = (first..first + 5).map(|i| vec![constant(i), constant(first + 4)]).collect();
        let atom = |p: &Symbol| Atom::new(p, vec![Slot::Var(0), Slot::Var(1)]);
        let rules = Rules {
            tables: [(table.clone(), Table::from(rows).into())].into(),
            arity: [(table.clone(), 2), (copy.clone(), 2)].into(),
            rules: vec![Rule { head: atom(&copy), body: vec![atom(&table)] }],
            ..Rules::default()
        };
        evaluate(&Cpu, &rules).unwrap().ext
    };
    let mut ext = evaluated("p", 0);
    ext.extend(evaluated("q", 3));
    let batch: Vec<Request> = (0..10)
        .flat_map(|i| ["p", "q"].map(|p| req(p, vec![Arg::Const(constant(i)), Arg::Var(1)], vec![1])))
        .chain(["p", "q"].map(|p| req(p, vec![Arg::Var(0), Arg::Var(1)], vec![0, 1])))
        .collect();
    let answers = ColumnEngine::new(Cpu, &ext).unwrap().evaluate(&batch).unwrap();
    assert_eq!(answers, RowEngine::new(ext).evaluate(&batch).unwrap());
    assert_eq!(answers.iter().map(Answer::len).sum::<usize>(), 20);
    assert_eq!(answers[21].rows()[0], [constant(3), constant(7)]);
}

/// Relation instances made by hand: `hop[V]` holds the pairs that the value `V` stands for
/// (`k0`: (k1, k2), (k2, k3); `k1`: (k5, k6), constants that no extension at load has; any
/// other value: none), and `has[V]`, with no column of its own, holds the empty tuple for
/// `k0` only. It counts the instances it computes.
#[derive(Default)]
struct HandMade {
    computed: std::sync::atomic::AtomicUsize,
}

impl streamlog_delta::Instances for HandMade {
    fn inputs(&self, p: &Symbol) -> Option<Vec<usize>> {
        matches!(p.as_str(), "hop" | "has" | "in").then(|| vec![0])
    }

    fn rows(&self, p: &Symbol, vs: &[streamlog_core::Term]) -> Result<streamlog_delta::Rows, String> {
        self.computed.fetch_add(1, std::sync::atomic::Ordering::Relaxed);
        // `in[S]` holds the elements of the set `S`.
        if let ("in", streamlog_core::Term::Set(elements)) = (p.as_str(), &vs[0]) {
            return Ok(Table::from(elements.iter().map(|e| vec![e.clone()]).collect::<Vec<_>>()).into());
        }
        let pairs: &[(usize, usize)] = match (p.as_str(), &vs[0]) {
            ("hop", v) if *v == constant(0) => &[(1, 2), (2, 3)],
            ("hop", v) if *v == constant(1) => &[(5, 6)],
            ("has", v) if *v == constant(0) => return Ok(Table::from(vec![vec![]]).into()),
            _ => &[],
        };
        let rows: Vec<_> = pairs.iter().map(|(x, y)| vec![constant(*x), constant(*y)]).collect();
        Ok(Table::from(rows).into())
    }
}

/// Specification v0.12 (§3.6): a request on a predicate with relation positions names an
/// instance; the engine reads its rows from the instances, once, renumbers the request to
/// the instance's own columns and codes its constants with the instance's own dictionary.
#[test]
fn requests_on_relation_instances_read_stores_of_their_own() {
    let c = |i: usize| Arg::Const(constant(i));
    let batch = vec![
        req("hop", vec![c(0), Arg::Var(1), Arg::Var(2)], vec![1, 2]), // (k1,k2) (k2,k3)
        req("hop", vec![c(1), Arg::Var(1), Arg::Var(2)], vec![1, 2]), // (k5,k6): codes of its own
        req("hop", vec![c(0), Arg::Var(1), Arg::Var(1)], vec![1]),    // hop(k0, x, x): none
        req("hop", vec![c(0), c(2), Arg::Var(2)], vec![2]),           // k3
        req("hop", vec![c(1), c(2), Arg::Var(2)], vec![2]),           // k2 is not in k1's rows
        req("hop", vec![c(7), Arg::Var(1), Arg::Var(2)], vec![1]),    // an empty instance
        req("has", vec![c(0)], vec![]),                               // yes
        req("has", vec![c(1)], vec![]),                               // no
        req("edge", vec![c(0), Arg::Var(1)], vec![1]),                // at load: k1, k2
        req("hop", vec![c(1), Arg::Var(1), Arg::Var(2)], vec![2]),    // the instance once more: k6
    ];
    let k = |i: usize| vec![constant(i)];
    let pair = |i: usize, j: usize| vec![constant(i), constant(j)];
    let expected = vec![
        Answer::from_rows(vec![pair(1, 2), pair(2, 3)]),
        Answer::from_rows(vec![pair(5, 6)]),
        Answer::default(),
        Answer::from_rows(vec![k(3)]),
        Answer::default(),
        Answer::default(),
        Answer::from_rows(vec![vec![]]),
        Answer::default(),
        Answer::from_rows(vec![k(1), k(2)]),
        Answer::from_rows(vec![k(6)]),
    ];
    let hand = Arc::new(HandMade::default());
    let instances = || Some(hand.clone() as Arc<dyn streamlog_delta::Instances>);
    let rows = RowEngine::new(fixture()).with_instances(instances());
    assert_eq!(rows.evaluate(&batch).unwrap(), expected);
    let engines: Vec<Box<dyn Engine>> = vec![
        Box::new(ColumnEngine::new(Cpu, &fixture()).unwrap().with_instances(instances())),
        Box::new(
            ColumnEngine::new(streamlog_delta::Parallel(streamlog_delta::Host), &fixture())
                .unwrap()
                .with_instances(instances()),
        ),
        Box::new(
            ColumnEngine::new(streamlog_delta::Cores::with(3, 1), &fixture())
                .unwrap()
                .with_instances(instances()),
        ),
    ];
    for engine in &engines {
        let before = hand.computed.load(std::sync::atomic::Ordering::Relaxed);
        assert_eq!(engine.evaluate(&batch).unwrap(), expected, "{}", engine.device());
        // Five instances, each computed once and kept: a second batch computes none.
        let computed = hand.computed.load(std::sync::atomic::Ordering::Relaxed) - before;
        assert_eq!(computed, 5, "{}", engine.device());
        assert_eq!(engine.evaluate(&batch).unwrap(), expected, "{}", engine.device());
        assert_eq!(
            hand.computed.load(std::sync::atomic::Ordering::Relaxed) - before,
            5,
            "{}",
            engine.device()
        );
        for (request, answer) in batch.iter().zip(&expected) {
            assert_eq!(engine.evaluate(std::slice::from_ref(request)).unwrap(), vec![answer.clone()]);
        }
        // A relation argument that is not a value is an error, never an empty answer.
        assert!(
            engine.evaluate(&[req("hop", vec![Arg::Var(0), Arg::Var(1), Arg::Var(2)], vec![1])]).is_err()
        );
        assert!(engine.evaluate(&[req("hop", vec![Arg::Void, Arg::Var(1), Arg::Var(2)], vec![1])]).is_err());
    }
    // Without instances, a request on one is no request on these relations.
    let without = ColumnEngine::new(Cpu, &fixture()).unwrap();
    assert!(without.evaluate(&batch[..1]).is_err());
}

/// An instance is kept while a task holds a set that asked for it, and released, before the
/// next instance is computed, once none does; a set equal to a released one is computed
/// again (ROADMAP: kept while the sets are alive).
#[test]
fn instances_are_kept_while_their_sets_are_alive() {
    use std::sync::atomic::Ordering::Relaxed;
    let set = |xs: &[usize]| streamlog_core::Term::set(xs.iter().map(|i| constant(*i)).collect());
    let ask = |s: &streamlog_core::Term| vec![req("in", vec![Arg::Const(s.clone()), Arg::Var(1)], vec![1])];
    let hand = Arc::new(HandMade::default());
    let engine = ColumnEngine::new(Cpu, &fixture()).unwrap().with_instances(Some(hand.clone()));
    let s1 = set(&[1, 2]);
    let answer = engine.evaluate(&ask(&s1)).unwrap();
    assert_eq!(answer[0].rows(), vec![vec![constant(1)], vec![constant(2)]]);
    // Asked again while it is held: read where it is kept.
    engine.evaluate(&ask(&s1)).unwrap();
    assert_eq!((hand.computed.load(Relaxed), engine.instances_kept()), (1, 1));
    let s2 = set(&[3]);
    engine.evaluate(&ask(&s2)).unwrap();
    assert_eq!(engine.instances_kept(), 2, "both sets are held");
    // No one holds the first set any more: the next new instance releases it.
    drop(s1);
    let s3 = set(&[4]);
    engine.evaluate(&ask(&s3)).unwrap();
    assert_eq!(engine.instances_kept(), 2, "the instance of the first set was released");
    // An equal set, asked again, is computed again, with the same answer.
    let again = engine.evaluate(&ask(&set(&[1, 2]))).unwrap();
    assert_eq!(again, answer);
    assert_eq!(hand.computed.load(Relaxed), 4);
    // An instance whose value is no set is kept for good.
    engine
        .evaluate(&[req("hop", vec![Arg::Const(constant(0)), Arg::Var(1), Arg::Var(2)], vec![1, 2])])
        .unwrap();
    drop((s2, s3));
    engine.evaluate(&ask(&set(&[2]))).unwrap();
    assert_eq!(engine.instances_kept(), 2, "`hop[k0]` and the instance just asked");
}
