//! The differential tests of a device (`docs/implementation/device-contract.md`, *Conformance*, items 1 and
//! 3 in part): every primitive against the `cpu` device on generated inputs, bit for bit,
//! whole batches against the definition of an answer, and `ext(p)` of generated rules
//! against the definition of the least model.
//!
//! The tests live in the library so that every device runs the same ones, from its own
//! test suite and from the command line on the hardware at hand.

use crate::columnar::ColumnEngine;
use crate::datalog::{Aggregate, Atom, DENSE_MAX, Dense, Rule, Rules, Slot, evaluate, naive, strata};
use crate::device::{CODE, COLUMN, CONST, Cpu, Device, MOD, NONE, SUM, ZERO};
use crate::engine::{Engine, RowEngine};
use crate::request::{Arg, Request};
use crate::tuples::{Extensions, Tuples};
use std::collections::BTreeMap;
use streamlog_core::{Ctor, Symbol, Table, Term, Ty};

/// A small deterministic generator (xorshift64*), so that a failure can be repeated from
/// its seed.
#[derive(Clone, Debug)]
pub struct Rng(u64);

impl Rng {
    pub fn new(seed: u64) -> Rng {
        Rng(seed.wrapping_mul(0x9E37_79B9_7F4A_7C15) | 1)
    }

    pub fn draw(&mut self) -> u64 {
        self.0 ^= self.0 >> 12;
        self.0 ^= self.0 << 25;
        self.0 ^= self.0 >> 27;
        self.0.wrapping_mul(0x2545_F491_4F6C_DD1D)
    }

    /// A number below `n`; zero if `n` is zero.
    pub fn below(&mut self, n: usize) -> usize {
        if n == 0 { 0 } else { (self.draw() % n as u64) as usize }
    }

    pub fn chance(&mut self, percent: usize) -> bool {
        self.below(100) < percent
    }
}

/// Lengths that matter: empty, one element, powers of two and their neighbours.
const LENGTHS: [usize; 16] = [0, 1, 2, 3, 4, 5, 7, 8, 9, 31, 32, 33, 100, 255, 257, 1000];

/// Lengths for a device with real hardware behind it: beyond one thread group, beyond a
/// power of two, and large enough that the grid is spread over the whole GPU.
const LARGE: [usize; 4] = [1024, 4097, 50_000, 65_537];

/// A length of at most `most`. Above a thousand rows, one length in seven is a large one
/// (or `most` itself, if that is smaller).
fn length(rng: &mut Rng, most: usize) -> usize {
    if most > 1000 && rng.chance(15) {
        return LARGE[rng.below(LARGE.len())].min(most);
    }
    loop {
        let n = LENGTHS[rng.below(LENGTHS.len())];
        if n <= most {
            return n;
        }
    }
}

/// A table of `cols` columns and `rows` rows over the values below `domain`.
fn table(rng: &mut Rng, rows: usize, cols: usize, domain: usize) -> Vec<u32> {
    (0..rows * cols).map(|_| rng.below(domain) as u32).collect()
}

/// The table with its rows in lexicographic order and without repetition; its row count.
fn normal(t: &[u32], rows: usize, cols: usize) -> (Vec<u32>, usize) {
    let mut all: Vec<Vec<u32>> = (0..rows).map(|i| (0..cols).map(|j| t[j * rows + i]).collect()).collect();
    all.sort();
    all.dedup();
    let n = all.len();
    let mut out = vec![0; n * cols];
    for (i, row) in all.iter().enumerate() {
        for (j, v) in row.iter().enumerate() {
            out[j * n + i] = *v;
        }
    }
    (out, n)
}

fn same(what: &str, seed: u64, expected: &[u32], found: &[u32]) -> Result<(), String> {
    if expected == found {
        return Ok(());
    }
    let at = expected.iter().zip(found).position(|(a, b)| a != b).unwrap_or(expected.len().min(found.len()));
    Err(format!(
        "{what} (seed {seed}): the device differs from `cpu` at element {at} of {}: {:?} for {:?}",
        expected.len(),
        found.get(at),
        expected.get(at)
    ))
}

/// One round of every primitive that needs no plan, on inputs drawn from the seed.
fn primitives_once<D: Device>(d: &D, seed: u64, most: usize) -> Result<(), String> {
    let cpu = Cpu;
    let rng = &mut Rng::new(seed);
    let up = |data: &[u32]| d.upload(data);

    // upload, download
    let n = length(rng, most);
    let data = table(rng, n, 1, 1 << 20);
    same("download", seed, &data, &d.download(&up(&data)?, n)?)?;
    same("download of a prefix", seed, &data[..n / 2], &d.download(&up(&data)?, n / 2)?)?;
    // ... of what the caller, or the device, needs no more
    same("upload_vec", seed, &data, &d.download(&d.upload_vec(data.clone())?, n)?)?;
    same("download_vec", seed, &data, &d.download_vec(up(&data)?, n)?)?;
    same("download_vec of a prefix", seed, &data[..n / 2], &d.download_vec(up(&data)?, n / 2)?)?;
    let halves = [&data[..n / 2], &[], &data[n / 2..], &data[..n / 3]];
    let expected = halves.concat();
    same("upload_columns", seed, &expected, &d.download(&d.upload_columns(&halves)?, expected.len())?)?;
    same("upload_columns of nothing", seed, &[], &d.download(&d.upload_columns(&[])?, 0)?)?;

    // assemble: ranges of two buffers, empty ranges among them, and one range twice
    let (n, m) = (length(rng, most), length(rng, most));
    let (a, b) = (table(rng, n, 1, 1 << 20), table(rng, m, 1, 1 << 20));
    let range = |rng: &mut Rng, len: usize| {
        let start = rng.below(len + 1);
        (start, rng.below(len - start + 1))
    };
    let (a1, b1, a2) = (range(rng, n), range(rng, m), range(rng, n));
    let expected =
        cpu.assemble(&[(&a, a1.0, a1.1), (&b, b1.0, b1.1), (&a, a2.0, a2.1), (&b, 0, m), (&a, a1.0, a1.1)])?;
    let (da, db) = (up(&a)?, up(&b)?);
    let found = d.assemble(&[
        (&da, a1.0, a1.1),
        (&db, b1.0, b1.1),
        (&da, a2.0, a2.1),
        (&db, 0, m),
        (&da, a1.0, a1.1),
    ])?;
    same("assemble", seed, &expected, &d.download(&found, expected.len())?)?;
    same("assemble of nothing", seed, &[], &d.download(&d.assemble(&[])?, 0)?)?;

    // scan, compact
    let n = length(rng, most);
    let density = [0, 5, 50, 95, 100][rng.below(5)];
    let flags: Vec<u32> = (0..n).map(|_| u32::from(rng.chance(density))).collect();
    let (expected, total) = cpu.scan(&flags, n)?;
    let (positions, found) = d.scan(&up(&flags)?, n)?;
    if found != total {
        return Err(format!("scan (seed {seed}): the total is {found}, `cpu` has {total}"));
    }
    same("scan", seed, &expected, &d.download(&positions, n)?)?;
    let expected_indices = cpu.compact(&flags, &expected, n, total)?;
    let indices = d.compact(&up(&flags)?, &positions, n, total)?;
    same("compact", seed, &expected_indices, &d.download(&indices, total)?)?;
    // A scan of values above one.
    let values = table(rng, n, 1, 1000);
    let (expected, total) = cpu.scan(&values, n)?;
    let (positions, found) = d.scan(&up(&values)?, n)?;
    if found != total {
        return Err(format!("scan of counts (seed {seed}): the total is {found}, `cpu` has {total}"));
    }
    same("scan of counts", seed, &expected, &d.download(&positions, n)?)?;

    // gather
    let (rows, cols) = (length(rng, most).max(1), 1 + rng.below(4));
    let t = table(rng, rows, cols, 1 << 16);
    let m = length(rng, most);
    let index: Vec<u32> = (0..m).map(|_| rng.below(rows) as u32).collect();
    let expected = cpu.gather(&t, rows, cols, &index, m)?;
    same(
        "gather",
        seed,
        &expected,
        &d.download(&d.gather(&up(&t)?, rows, cols, &up(&index)?, m)?, cols * m)?,
    )?;

    // sort: few distinct values, so that many rows are equal and their order is tested
    let (rows, cols) = (length(rng, most), 1 + rng.below(4));
    let domain = [1, 2, 3, 10, 1 << 30][rng.below(5)];
    let t = table(rng, rows, cols, domain);
    let expected = cpu.sort(&t, rows, cols)?;
    let order = d.sort(&up(&t)?, rows, cols)?;
    same("sort", seed, &expected, &d.download(&order, rows)?)?;

    // unique, on the sorted table
    let sorted = cpu.gather(&t, rows, cols, &expected, rows)?;
    let expected = cpu.unique(&sorted, rows, cols)?;
    same("unique", seed, &expected, &d.download(&d.unique(&up(&sorted)?, rows, cols)?, rows)?)?;

    // join
    let cols = 1 + rng.below(3);
    let (n, m) = (length(rng, most.min(257)), length(rng, most.min(257)));
    let domain = [1, 2, 4, 30][rng.below(4)];
    let (a, b) = (table(rng, n, cols, domain), table(rng, m, cols, domain));
    let (left, right, total) = cpu.join(&a, n, &b, m, cols)?;
    let (dl, dr, found) = d.join(&up(&a)?, n, &up(&b)?, m, cols)?;
    if found != total {
        return Err(format!("join (seed {seed}): {found} pairs, `cpu` has {total}"));
    }
    same("join, left rows", seed, &left, &d.download(&dl, total)?)?;
    same("join, right rows", seed, &right, &d.download(&dr, total)?)?;
    // ... with rows that ascend, some of them equal
    let b = cpu.gather(&b, m, cols, &cpu.sort(&b, m, cols)?, m)?;
    let (left, right, total) = cpu.join(&a, n, &b, m, cols)?;
    let (dl, dr, found) = d.join_ascending(&up(&a)?, n, &up(&b)?, m, cols)?;
    if found != total {
        return Err(format!("join_ascending (seed {seed}): {found} pairs, `cpu` has {total}"));
    }
    same("join_ascending, left rows", seed, &left, &d.download(&dl, total)?)?;
    same("join_ascending, right rows", seed, &right, &d.download(&dr, total)?)?;
    // As many pairs as may be, and one more.
    match d.join_most((&up(&a)?, n), (&up(&b)?, m), cols, true, total)? {
        Some((dl, dr, found)) if found == total => {
            same("join_most, left rows", seed, &left, &d.download(&dl, total)?)?;
            same("join_most, right rows", seed, &right, &d.download(&dr, total)?)?;
        }
        _ => return Err(format!("join_most (seed {seed}): not the {total} pairs that `cpu` has")),
    }
    if total > 0 && d.join_most((&up(&a)?, n), (&up(&b)?, m), cols, true, total - 1)?.is_some() {
        return Err(format!("join_most (seed {seed}): {total} pairs are more than {}", total - 1));
    }

    // difference
    let cols = 1 + rng.below(3);
    let (n, m) = (length(rng, most), length(rng, most));
    let domain = [2, 5, 40][rng.below(3)];
    let a = table(rng, n, cols, domain);
    let (b, m) = normal(&table(rng, m, cols, domain), m, cols);
    let expected = cpu.difference(&a, n, &b, m, cols)?;
    same("difference", seed, &expected, &d.download(&d.difference(&up(&a)?, n, &up(&b)?, m, cols)?, n)?)?;

    // merge: both ascend, with rows of their own more than once and rows in common; often one
    // is much shorter, as the new rows of a round are
    let cols = 1 + rng.below(4);
    let (n, m) = (length(rng, most), length(rng, most) / [1, 1, 50][rng.below(3)]);
    let domain = [2, 5, 40][rng.below(3)];
    let ascending = |t: Vec<u32>, rows: usize| cpu.gather(&t, rows, cols, &cpu.sort(&t, rows, cols)?, rows);
    let a = ascending(table(rng, n, cols, domain), n)?;
    let b = ascending(table(rng, m, cols, domain), m)?;
    let expected = cpu.merge(&a, n, &b, m, cols)?;
    let merged = d.merge(&up(&a)?, n, &up(&b)?, m, cols)?;
    same("merge", seed, &expected, &d.download(&merged, cols * (n + m))?)?;

    // fresh, by its definition: the rows of an ascending table, each once, that no table held has
    let cols = 1 + rng.below(3);
    let domain = [1, 3, 12, 60][rng.below(4)];
    let n = length(rng, most);
    let t = table(rng, n, cols, domain);
    let t = cpu.gather(&t, n, cols, &cpu.sort(&t, n, cols)?, n)?;
    let mut held = Vec::new();
    for _ in 0..rng.below(4) {
        let m = length(rng, most) / [1, 1, 30][rng.below(3)];
        held.push(normal(&table(rng, m, cols, domain), m, cols));
    }
    let rows_of = |t: &[u32], n: usize| -> Vec<Vec<u32>> {
        (0..n).map(|i| (0..cols).map(|j| t[j * n + i]).collect()).collect()
    };
    let mut left: std::collections::BTreeSet<Vec<u32>> = rows_of(&t, n).into_iter().collect();
    for row in held.iter().flat_map(|(t, m)| rows_of(t, *m)) {
        left.remove(&row);
    }
    let expected: Vec<u32> = (0..cols).flat_map(|j| left.iter().map(move |row| row[j])).collect();
    let there = held.iter().map(|(t, m)| Ok((up(t)?, *m))).collect::<Result<Vec<_>, String>>()?;
    let there: Vec<_> = there.iter().map(|(t, m)| (t, *m)).collect();
    let found = match d.fresh(&up(&t)?, n, cols, &there)? {
        Some((new, rows)) => d.download(&new, cols * rows)?,
        None => t,
    };
    same("fresh", seed, &expected, &found)?;

    // filter: up to four tests, each operand a column or a code near the values
    let cols = 1 + rng.below(3);
    let rows = length(rng, most);
    let domain = [2, 5, 40][rng.below(3)];
    let t = table(rng, rows, cols, domain);
    let mut tests = Vec::new();
    for _ in 0..rng.below(5) {
        tests.push(rng.below(4) as u32);
        for _ in 0..2 {
            if rng.chance(60) {
                tests.extend([COLUMN, rng.below(cols) as u32]);
            } else {
                tests.extend([CODE, rng.below(domain + 1) as u32]);
            }
        }
    }
    let expected = cpu.filter(&t, rows, cols, &tests)?;
    same("filter", seed, &expected, &d.download(&d.filter(&up(&t)?, rows, cols, &tests)?, rows)?)?;

    // reduce: groups of many rows, mostly in a table sorted by its keys; for a sum, a
    // column of numbers near zero, or large ones of both signs or of one sign, so that
    // many sums do not fit
    let (cols, rows) = (1 + rng.below(3), length(rng, most));
    let (keys, op, value) = (rng.below(cols + 1), rng.below(4) as u32, rng.below(cols));
    let domain = [1, 2, 5, 40][rng.below(4)];
    let mut t = table(rng, rows, cols, domain);
    if op == SUM {
        let (low, spread) = [
            (ZERO - 1, 3),
            (ZERO - 500, 1000),
            (ZERO - (1 << 30), 1 << 31),
            (ZERO, 1 << 30),
            (ZERO - (1 << 30), 1 << 30),
        ][rng.below(5)];
        for i in 0..rows {
            t[value * rows + i] = low + rng.below(spread) as u32;
        }
    }
    if rng.chance(80) {
        let order = cpu.sort(&t, rows, cols)?;
        t = cpu.gather(&t, rows, cols, &order, rows)?;
    }
    match (cpu.reduce(&t, rows, cols, keys, op, value), d.reduce(&up(&t)?, rows, cols, keys, op, value)) {
        (Ok((expected, groups)), Ok((found, g))) if g == groups => {
            same("reduce", seed, &expected, &d.download(&found, (keys + 1) * groups)?)?;
        }
        (Err(_), Err(_)) => {}
        (expected, found) => {
            return Err(format!(
                "reduce (seed {seed}, aggregate {op}): `cpu` gives {:?} groups, the device {:?}",
                expected.map(|e| e.1),
                found.map(|f| f.1)
            ));
        }
    }

    // product (A8): bit matrices at sizes on both sides of a multiple of 32, sparse or dense,
    // with the padding bits of both inputs set at random (those of `a` are ignored, those
    // of the result cleared)
    let n = [0, 1, 31, 32, 33, 64, 100, 257][rng.below(8)].min(most.max(1));
    let w = n.div_ceil(32);
    let density = [2, 30, 90][rng.below(3)];
    let bits = |rng: &mut Rng| -> Vec<u32> {
        let mut m = vec![0u32; n * w];
        for (e, x) in m.iter_mut().enumerate() {
            for bit in 0..32 {
                let column = (e % w) * 32 + bit;
                if (column >= n && rng.chance(50)) || (column < n && rng.chance(density)) {
                    *x |= 1 << bit;
                }
            }
        }
        m
    };
    let (a, b) = (bits(rng), bits(rng));
    let expected = cpu.product(&a, &b, n)?;
    same("product", seed, &expected, &d.download(&d.product(&up(&a)?, &up(&b)?, n)?, n * w)?)?;
    // some rows of it, none and all among them, as several devices share a product
    let from = rng.below(n + 1);
    let to = from + rng.below(n - from + 1);
    let found = d.product_of_rows(&up(&a[from * w..to * w])?, to - from, &up(&b)?, n)?;
    same("product of some rows", seed, &expected[from * w..to * w], &d.download(&found, (to - from) * w)?)?;

    // arith: columns of numbers, small (zeros among them, so that some rows divide by
    // zero, negative ones for the rounding of a division) or large (so that some results
    // do not fit); each operand a column or a number
    let (cols, rows) = (1 + rng.below(3), length(rng, most));
    let op = rng.below(MOD as usize + 1) as u32;
    let (low, spread) =
        [(ZERO - 3, 7), (ZERO - 1000, 2001), (ZERO - (1 << 30), 1 << 31), (ZERO, 1 << 31)][rng.below(4)];
    let t: Vec<u32> = (0..rows * cols).map(|_| low + rng.below(spread) as u32).collect();
    let mut operands = Vec::new();
    for _ in 0..2 {
        if rng.chance(70) {
            operands.extend([COLUMN, rng.below(cols) as u32]);
        } else {
            operands.extend([CODE, low + rng.below(spread) as u32]);
        }
    }
    match (cpu.arith(&t, rows, cols, op, &operands), d.arith(&up(&t)?, rows, cols, op, &operands)) {
        (Ok((results, flags)), Ok((found, found_flags))) => {
            same("arith, flags", seed, &flags, &d.download(&found_flags, rows)?)?;
            // The element of a row without a result is not part of the contract.
            let mut found = d.download(&found, rows)?;
            for (i, f) in flags.iter().enumerate() {
                if *f == 0 {
                    found[i] = results[i];
                }
            }
            same("arith", seed, &results, &found)?;
        }
        (Err(_), Err(_)) => {}
        (expected, found) => {
            return Err(format!(
                "arith (seed {seed}, operation {op}): `cpu` gives {}, the device {}",
                if expected.is_ok() { "results" } else { "an error" },
                if found.is_ok() { "results" } else { "an error" }
            ));
        }
    }
    Ok(())
}

/// The constant with this number; the canonical order is the order of the numbers.
pub fn constant(i: usize) -> Term {
    Term::Ctor(Ctor { name: Symbol::new(&format!("k{i}")), idx: i as u32 }, vec![].into())
}

/// Random extensions: a few relations of one to four columns over a small domain.
pub fn extensions(rng: &mut Rng, most: usize) -> Extensions {
    let domain = [1, 2, 4, 9][rng.below(4)];
    let mut ext = BTreeMap::new();
    for p in 0..1 + rng.below(4) {
        let (rows, cols) = (length(rng, most), 1 + rng.below(4));
        let (t, n) = normal(&table(rng, rows, cols, domain), rows, cols);
        let rows: Vec<Vec<Term>> =
            (0..n).map(|i| (0..cols).map(|j| constant(t[j * n + i] as usize)).collect()).collect();
        ext.insert(Symbol::new(&format!("p{p}")), Tuples::from(rows));
    }
    ext
}

/// A random request on one of the relations: constants that occur and constants that do
/// not, variables, repeated variables, arguments that match nothing, and any projection.
pub fn request(rng: &mut Rng, ext: &Extensions) -> Request {
    let names: Vec<&Symbol> = ext.keys().collect();
    let pred = names[rng.below(names.len())].clone();
    // The arity of a relation without rows is not known from its rows; one column then.
    let arity = ext[&pred].columns().unwrap_or(1);
    let mut args: Vec<Arg> = Vec::new();
    for j in 0..arity {
        let earlier: Vec<usize> = (0..j).filter(|k| args[*k] == Arg::Var(*k)).collect();
        args.push(match rng.below(100) {
            0..40 => Arg::Var(j),
            40..60 if !earlier.is_empty() => Arg::Var(earlier[rng.below(earlier.len())]),
            40..90 => Arg::Const(constant(rng.below(10))),
            90..95 => Arg::Const(constant(1000)),
            _ => Arg::Void,
        });
    }
    let project = (0..arity).filter(|k| args[*k] == Arg::Var(*k) && rng.chance(60)).collect();
    Request { pred, args, project, template: None }
}

/// One round on batches: `matches` and `project` against `cpu` on the same plan, bit for
/// bit, and the answers of the batch against the definition.
fn batches_once<D: Device + Clone>(d: &D, seed: u64, most: usize) -> Result<(), String> {
    let rng = &mut Rng::new(seed ^ 0x5151_5151);
    let ext = extensions(rng, most);
    let batch: Vec<Request> = (0..[0, 1, 2, 7, 40][rng.below(5)]).map(|_| request(rng, &ext)).collect();

    let reference = ColumnEngine::new(Cpu, &ext)?;
    let mut engine = ColumnEngine::new(d.clone(), &ext)?;
    // Small plans now and then, so that a batch is cut into several, and smaller ones, so that a
    // request looks at its rows in pieces.
    let most_rows = ext.values().map(|rows| rows.len()).max().unwrap_or(0).max(1);
    match rng.below(10) {
        0..3 => engine.max_pairs = most_rows * (1 + rng.below(3)),
        3..6 => engine.max_pairs = most_rows / 8 + 1 + rng.below(most_rows),
        _ => {}
    }
    for plan in reference.plans(&batch)? {
        let cpu = Cpu;
        let (store, data) = (reference.store(), &plan.data);
        let (on_device, plan_on_device) = (d.upload(store)?, d.upload(data)?);
        let expected = cpu.matches(store, data, plan.pairs)?;
        let flags = d.matches(&on_device, &plan_on_device, plan.pairs)?;
        same("matches", seed, &expected, &d.download(&flags, plan.pairs)?)?;
        let (positions, found) = cpu.scan(&expected, plan.pairs)?;
        let pairs = cpu.compact(&expected, &positions, plan.pairs, found)?;
        let width = plan.width();
        let expected = cpu.project(store, data, &pairs, found, width)?;
        let rows = d.project(&on_device, &plan_on_device, &d.upload(&pairs)?, found, width)?;
        same("project", seed, &expected, &d.download(&rows, (1 + width) * found)?)?;
    }

    let definition = RowEngine::new(ext).evaluate(&batch)?;
    let answers = engine.evaluate(&batch)?;
    if answers != definition {
        let at = answers.iter().zip(&definition).position(|(a, b)| a != b).unwrap_or(0);
        return Err(format!(
            "a batch of {} requests (seed {seed}): request {at}, {:?}, is answered {:?}; the definition gives {:?}",
            batch.len(),
            batch.get(at),
            answers.get(at),
            definition.get(at)
        ));
    }
    Ok(())
}

/// Random rules: a few tables and derived predicates of zero to three arguments over a
/// small domain, and rules with joins, constants, repeated variables, constants that no
/// table has, bodies without atoms, recursion through any predicate, tests, and negated
/// atoms on any predicate (specification v0.12). Where the negated atoms make the rules
/// unstratified, they are left out.
pub fn rules(rng: &mut Rng) -> Rules {
    let domain = [1, 2, 3, 5][rng.below(4)];
    let mut out = Rules::default();
    for t in 0..1 + rng.below(3) {
        let (arity, count) = (rng.below(4), [0, 1, 3, 8, 20][rng.below(5)]);
        let rows: Vec<_> =
            (0..count).map(|_| (0..arity).map(|_| constant(rng.below(domain))).collect()).collect();
        out.tables.insert(Symbol::new(&format!("t{t}")), Table::from(rows).into());
        out.arity.insert(Symbol::new(&format!("t{t}")), arity);
    }
    let derived: Vec<Symbol> = (0..1 + rng.below(3)).map(|d| Symbol::new(&format!("d{d}"))).collect();
    for d in &derived {
        out.arity.insert(d.clone(), rng.below(4));
    }
    let names: Vec<Symbol> = out.arity.keys().cloned().collect();
    let any = |rng: &mut Rng| if rng.chance(4) { constant(1000) } else { constant(rng.below(domain)) };
    for d in &derived {
        for _ in 0..1 + rng.below(3) {
            let mut bound: Vec<usize> = Vec::new();
            let mut body = Vec::new();
            for _ in 0..rng.below(4) {
                let pred = names[rng.below(names.len())].clone();
                let args = (0..out.arity[&pred])
                    .map(|_| {
                        if rng.chance(20) {
                            Slot::Const(any(rng))
                        } else {
                            let v = rng.below(4);
                            bound.push(v);
                            Slot::Var(v)
                        }
                    })
                    .collect();
                body.push(Atom { pred, args, negated: false, aggregate: None });
                // A test on what the atoms so far bind, or on a constant (§3.6).
                if !bound.is_empty() && rng.chance(30) {
                    let test = ["ord::lt", "ord::le", "ord::eq", "ord::ne"][rng.below(4)];
                    let args = (0..2)
                        .map(|_| {
                            if rng.chance(25) {
                                Slot::Const(any(rng))
                            } else {
                                Slot::Var(bound[rng.below(bound.len())])
                            }
                        })
                        .collect();
                    body.push(Atom { pred: Symbol::new(test), args, negated: false, aggregate: None });
                }
            }
            // A negated atom on what the atoms so far bind, or on constants.
            if rng.chance(30) {
                let pred = names[rng.below(names.len())].clone();
                let args = (0..out.arity[&pred])
                    .map(|_| {
                        if bound.is_empty() || rng.chance(25) {
                            Slot::Const(any(rng))
                        } else {
                            Slot::Var(bound[rng.below(bound.len())])
                        }
                    })
                    .collect();
                body.push(Atom { pred, args, negated: true, aggregate: None });
            }
            let args = (0..out.arity[d])
                .map(|_| {
                    if bound.is_empty() || rng.chance(15) {
                        Slot::Const(any(rng))
                    } else {
                        Slot::Var(bound[rng.below(bound.len())])
                    }
                })
                .collect();
            out.rules
                .push(Rule { head: Atom { pred: d.clone(), args, negated: false, aggregate: None }, body });
        }
    }
    if strata(&out).is_err() {
        for rule in &mut out.rules {
            rule.body.retain(|atom| !atom.negated);
        }
    }
    // Typed columns (ROADMAP, *Decided*, item 34): in some rule sets every column has type
    // `int` and the constants are numbers, in an order that is not the order of the constants
    // they replace: among them the least and the greatest that have codes, or small ones,
    // with which a predicate `v0` that no rule reads computes values (`arith`) and
    // aggregates (`reduce`).
    if rng.chance(30) {
        let small = rng.chance(50);
        let number = |c: &Term| -> Term {
            let n: i64 = match c {
                Term::Ctor(k, _) if k.idx == 1000 => 99,
                Term::Ctor(k, _) if small => [-3, 5, -1, 0, 2][k.idx as usize % 5],
                Term::Ctor(k, _) => [-2_147_483_648, 2_147_483_646, -1, 0, 7][k.idx as usize % 5],
                _ => 0,
            };
            Term::Int(n.into())
        };
        for rows in out.tables.values_mut() {
            let numbers = |row: std::borrow::Cow<'_, [Term]>| row.iter().map(number).collect();
            *rows = Table::from(rows.iter().map(numbers).collect::<Vec<Vec<Term>>>()).into();
        }
        for rule in &mut out.rules {
            for atom in rule.body.iter_mut().chain([&mut rule.head]) {
                for arg in &mut atom.args {
                    if let Slot::Const(c) = arg {
                        *c = number(c);
                    }
                }
            }
        }
        if small {
            values(rng, &mut out);
        }
        out.types = out.arity.iter().map(|(p, a)| (p.clone(), vec![Ty::Int; *a])).collect();
    }
    out
}

/// Rules for a new predicate `v0` of two columns that compute values: an integer built-in
/// on what an atom binds (`int::add` … `int::mod`, its result a new variable, a bound one or
/// a number), and an aggregate of any kind over any predicate, grouped by variables an atom
/// before it binds, or over all of it, its result a new variable, a bound one or a number.
/// No rule reads `v0`, so no value is made in recursion (§3.6).
fn values(rng: &mut Rng, out: &mut Rules) {
    let names: Vec<Symbol> = out.arity.iter().filter(|(_, a)| **a > 0).map(|(p, _)| p.clone()).collect();
    if names.is_empty() {
        return;
    }
    let v0 = Symbol::new("v0");
    let number = |rng: &mut Rng| Term::Int([-3i64, -1, 0, 2, 5, 99][rng.below(6)].into());
    let atom =
        |pred: &Symbol, args: Vec<Slot>| Atom { pred: pred.clone(), args, negated: false, aggregate: None };
    for _ in 0..1 + rng.below(3) {
        // An atom that binds the variables 0, 1, …, and what a rule does with them.
        let first = names[rng.below(names.len())].clone();
        let arity = out.arity[&first];
        let bound: Vec<usize> = (0..arity).collect();
        let mut body = vec![atom(&first, bound.iter().map(|v| Slot::Var(*v)).collect())];
        let operand = |rng: &mut Rng| {
            if rng.chance(70) { Slot::Var(bound[rng.below(bound.len())]) } else { Slot::Const(number(rng)) }
        };
        let head_var;
        // Whether the result is a variable the first atom binds, so that the built-in or the
        // aggregate compares its value with it; and, in a quarter of the rules, an aggregate
        // that compares with a variable nothing after it reads: the bulk engine once dropped
        // such a variable and bound it anew (`0.3.0`, register C30).
        let mut compares = false;
        let forced = rng.chance(25);
        if !forced && rng.chance(50) {
            let op = ["int::add", "int::sub", "int::mul", "int::div", "int::mod"][rng.below(5)];
            let (a, b) = (operand(rng), operand(rng));
            let result = match rng.below(10) {
                0 => Slot::Const(number(rng)),
                1 => {
                    compares = true;
                    Slot::Var(bound[rng.below(bound.len())])
                }
                _ => Slot::Var(10),
            };
            head_var = if let Slot::Var(v) = &result { *v } else { 0 };
            body.push(atom(&Symbol::new(op), vec![a, b, result]));
        } else {
            // An aggregate over a predicate: each argument a group variable or a variable of
            // the tuple (at least one), the group bound by the first atom or empty.
            let over = names[rng.below(names.len())].clone();
            let grouped = forced || rng.chance(60);
            // The variable compared with, where it can be one that neither the head's first
            // argument nor the aggregated atom reads.
            let compared = forced.then(|| if arity > 1 { bound[1 + rng.below(arity - 1)] } else { bound[0] });
            let group: Vec<usize> = bound.iter().copied().filter(|v| Some(*v) != compared).collect();
            let mut tuple = Vec::new();
            let args: Vec<Slot> = (0..out.arity[&over])
                .map(|j| {
                    if grouped && j > 0 && !group.is_empty() && rng.chance(50) {
                        Slot::Var(group[rng.below(group.len())])
                    } else {
                        tuple.push(20 + j);
                        Slot::Var(20 + j)
                    }
                })
                .collect();
            let op = rng.below(4) as u32;
            // The result a number, a fresh variable, or one the first atom binds (grouped
            // only): then the aggregate compares its value with it (S-AGG unifies the
            // destination).
            let result = match (compared, rng.below(10)) {
                (Some(v), _) => {
                    compares = true;
                    Slot::Var(v)
                }
                (None, 0) => Slot::Const(number(rng)),
                (None, 1 | 2) if grouped => {
                    compares = true;
                    Slot::Var(bound[rng.below(bound.len())])
                }
                _ => Slot::Var(10),
            };
            head_var = if let Slot::Var(v) = &result { *v } else { 0 };
            if !grouped {
                body.clear();
            }
            body.push(Atom {
                pred: over,
                args,
                negated: false,
                aggregate: Some(Aggregate { op, result, tuple }),
            });
        }
        let first_var = if (body.len() > 1 || body[0].aggregate.is_none()) && !(forced && head_var == 0) {
            Slot::Var(0)
        } else {
            Slot::Const(number(rng))
        };
        // A compared variable is left out of the head always in the rules above, else half of
        // the time, so that nothing after the comparison reads it.
        let head_var = if !forced
            && !(compares && rng.chance(50))
            && (body.iter().any(|a| a.args.contains(&Slot::Var(head_var)))
                || body.iter().any(|a| a.aggregate.as_ref().is_some_and(|g| g.result == Slot::Var(head_var))))
        {
            Slot::Var(head_var)
        } else {
            Slot::Const(number(rng))
        };
        out.rules.push(Rule { head: atom(&v0, vec![first_var, head_var]), body });
    }
    out.arity.insert(v0, 2);
}

/// One round on rules: `ext(p)` on the device against the definition, and the number of
/// inferences against `cpu`.
fn rules_once<D: Device>(d: &D, seed: u64) -> Result<(), String> {
    let rules = rules(&mut Rng::new(seed ^ 0x7e57_ab1e));
    let definition = naive(&rules)?;
    let reference = evaluate(&Cpu, &rules)?;
    let found = evaluate(d, &rules).map_err(|why| format!("ext (seed {seed}): {why}\n{rules:?}"))?;
    let rows = found.rows();
    if rows != definition {
        let p = definition.keys().find(|p| rows.get(*p) != definition.get(*p));
        return Err(format!(
            "ext (seed {seed}): `{}` is {:?} on the device; the definition gives {:?}\n{rules:?}",
            p.map_or("?".to_string(), ToString::to_string),
            p.and_then(|p| rows.get(p)),
            p.and_then(|p| definition.get(p))
        ));
    }
    if (found.rounds, found.inferences) != (reference.rounds, reference.inferences) {
        return Err(format!(
            "ext (seed {seed}): {} inferences in {} rounds on the device, {} in {} on `cpu`",
            found.inferences, found.rounds, reference.inferences, reference.rounds
        ));
    }
    Ok(())
}

/// One round of the dense plan (A8): a recursion over random binary relations of a few to
/// 64 constants, sparse or dense, in the shapes the plan takes (`P · E`, `E · P`, `P · P`,
/// one or several), with the dense plan forced on the device. The rows must be the
/// definition's, and the rounds and inferences those of the joins on `cpu`.
fn dense_once<D: Device>(d: &D, seed: u64) -> Result<(), String> {
    let rng = &mut Rng::new(seed ^ 0x0de5_e0a8);
    let n = [1, 5, 31, 33, 64][rng.below(5)];
    let percent = [3, 15, 50][rng.below(3)];
    let mut rules = Rules { dense: Dense::Always, ..Rules::default() };
    for t in ["b", "e", "f"] {
        let mut rows = Vec::new();
        for i in 0..n {
            for j in 0..n {
                if rng.chance(if t == "b" { percent / 2 + 1 } else { percent }) {
                    rows.push(vec![constant(i), constant(j)]);
                }
            }
        }
        rules.tables.insert(Symbol::new(t), Table::from(rows).into());
        rules.arity.insert(Symbol::new(t), 2);
    }
    rules.arity.insert(Symbol::new("p"), 2);
    let var = Slot::Var;
    let atom = |p: &str, a: usize, b: usize| Atom::new(&Symbol::new(p), vec![var(a), var(b)]);
    rules.rules.push(Rule { head: atom("p", 0, 1), body: vec![atom("b", 0, 1)] });
    let shapes = 1 + rng.below(7);
    if shapes & 1 != 0 {
        rules.rules.push(Rule { head: atom("p", 0, 2), body: vec![atom("p", 0, 1), atom("e", 1, 2)] });
    }
    if shapes & 2 != 0 {
        rules.rules.push(Rule { head: atom("p", 0, 2), body: vec![atom("p", 1, 2), atom("f", 0, 1)] });
    }
    if shapes & 4 != 0 {
        rules.rules.push(Rule { head: atom("p", 0, 2), body: vec![atom("p", 0, 1), atom("p", 1, 2)] });
    }
    let definition = naive(&rules)?;
    let joins = evaluate(&Cpu, &Rules { dense: Dense::Never, ..rules.clone() })?;
    let found = evaluate(d, &rules).map_err(|why| format!("dense ext (seed {seed}): {why}"))?;
    if found.rows() != definition {
        return Err(format!("dense ext (seed {seed}, n = {n}): the rows of `p` differ from the definition"));
    }
    if (found.rounds, found.inferences) != (joins.rounds, joins.inferences) {
        return Err(format!(
            "dense ext (seed {seed}, n = {n}): {} inferences in {} rounds on the device, {} in {} by the joins on `cpu`",
            found.inferences, found.rounds, joins.inferences, joins.rounds
        ));
    }
    if found.components.iter().all(|c| c.dense.is_none()) {
        return Err(format!("dense ext (seed {seed}, n = {n}): the dense plan was not taken"));
    }
    Ok(())
}

/// A product at a size where the Neural Engine runs it (1100 constants: Core ML's plan put
/// every size from 1024 on there in the test slice; the last element of a row padded), the
/// rows of `a` sparse or dense, against `cpu`.
fn product_large<D: Device>(d: &D, seed: u64) -> Result<(), String> {
    let rng = &mut Rng::new(seed ^ 0x1a29_e000);
    let n: usize = 1100;
    let w = n.div_ceil(32);
    let mut bits = |percent: &dyn Fn(usize) -> usize| -> Vec<u32> {
        let mut m = vec![0u32; n * w];
        for i in 0..n {
            let p = percent(i);
            for j in 0..n {
                if rng.chance(p) {
                    m[i * w + j / 32] |= 1 << (j % 32);
                }
            }
        }
        m
    };
    let a = bits(&|i| [0, 2, 50, 100][i % 4]);
    let b = bits(&|_| 3);
    let expected = Cpu.product(&a, &b, n)?;
    let found = d.download(&d.product(&d.upload(&a)?, &d.upload(&b)?, n)?, n * w)?;
    if found != expected {
        let i = (0..n).find(|i| found[i * w..(i + 1) * w] != expected[i * w..(i + 1) * w]).unwrap_or(0);
        return Err(format!("product (seed {seed}, n = {n}): row {i} differs from `cpu`'s"));
    }
    Ok(())
}

/// One plan of about `pairs` pairs (docs/implementation/device-contract.md, *Plans*), as a request over a very large
/// relation makes one: `matches`, `scan`, `compact` and `project`, whose grids and buffers have
/// the length of the plan. The relation has 4,096 rows, which very many requests look at, so the
/// device needs memory for the flags and their positions only, 8 bytes for each pair. Each
/// request looks for one constant, so what comes out is known. A device without that much
/// memory must say so: `Err`, as for a difference.
pub fn check_large_plan<D: Device>(d: &D, pairs: usize) -> Result<(), String> {
    const ROWS: usize = 4096;
    let requests = pairs.div_ceil(ROWS);
    let wanted = |r: usize| (r * 37 + 5) % ROWS;
    let element =
        |n: usize| u32::try_from(n).ok().filter(|n| *n != NONE).ok_or("a plan that large has no size");
    let pairs = element(requests.saturating_mul(ROWS))? as usize;
    let patterns = 1 + 7 * requests;
    let projection = patterns + 3 * requests;
    let mut plan = Vec::with_capacity(projection + 1);
    plan.push(element(requests)?);
    for r in 0..requests {
        let head = [r * ROWS, 0, ROWS, patterns + 3 * r, 1, projection, 1];
        plan.extend(head.map(|n| n as u32));
    }
    (0..requests).for_each(|r| plan.extend([0, CONST, wanted(r) as u32]));
    plan.push(0);
    let (store, plan) = (d.upload(&(0..ROWS as u32).collect::<Vec<_>>())?, d.upload(&plan)?);
    let flags = d.matches(&store, &plan, pairs)?;
    let (positions, found) = d.scan(&flags, pairs)?;
    if found != requests {
        return Err(format!("a plan of {pairs} pairs: {found} were found, not {requests}"));
    }
    let index = d.compact(&flags, &positions, pairs, found)?;
    drop((flags, positions));
    let at = d.download(&index, found)?;
    if let Some(r) = (0..requests).find(|r| at[*r] as usize != r * ROWS + wanted(*r)) {
        return Err(format!("a plan of {pairs} pairs: request {r} found the pair {}", at[r]));
    }
    let rows = d.download(&d.project(&store, &plan, &index, found, 1)?, 2 * found)?;
    match (0..requests).find(|r| (rows[*r] as usize, rows[found + r] as usize) != (*r, wanted(*r))) {
        Some(r) => Err(format!("a plan of {pairs} pairs: the answer of request {r} is not the one known")),
        None => Ok(()),
    }
}

/// The case at the limit of the dense plan (A8), `n = 16,384` constants, where the Neural
/// Engine adds its longest sums. Too large for `cpu` as the oracle of a random product, so
/// its results are known in closed form:
///
/// - a product whose rows of `a` are empty, one bit, or all ones, and `b` random (about
///   3 %) with column 0 all ones and column 1 all zeros: row `i` of the result is zero, row
///   `k` of `b`, or the OR of every row of `b`;
/// - `ext(p)` of `p(x, y) :- b(x, y)` and `p(x, z) :- p(x, y), p(y, z)` with the dense
///   plan, where `b` is 256 cycles of 64 constants: every pair within a cycle, 1,048,576
///   rows, in 8 rounds (path lengths doubling to 64, then a round that adds nothing).
///
/// On `host`, whose kernel scans all of a row of `a` for every element, it takes very long.
pub fn check_dense_max<D: Device>(d: &D, seed: u64) -> Result<(), String> {
    let n = DENSE_MAX;
    let w = n.div_ceil(32);
    let rng = &mut Rng::new(seed ^ 0xde45_e3a8);
    // b: about 1/32 of the bits (the AND of five random words), column 0 set, column 1 clear
    let mut b: Vec<u32> = (0..n * w).map(|_| (0..5).fold(u32::MAX, |x, _| x & rng.draw() as u32)).collect();
    for k in 0..n {
        b[k * w] = (b[k * w] | 1) & !2;
    }
    let mut a = vec![0u32; n * w];
    let mut want = vec![0u32; n * w];
    let mut all = vec![0u32; w];
    for k in 0..n {
        all.iter_mut().zip(&b[k * w..(k + 1) * w]).for_each(|(x, y)| *x |= y);
    }
    for i in 0..n {
        let (row, out) = (&mut a[i * w..(i + 1) * w], &mut want[i * w..(i + 1) * w]);
        match i % 3 {
            0 if i % 1024 == 0 => {
                row.fill(u32::MAX);
                out.copy_from_slice(&all);
            }
            0 | 2 => {
                let k = (i * 7919 + 13 * (i % 3)) % n;
                row[k / 32] |= 1 << (k % 32);
                out.copy_from_slice(&b[k * w..(k + 1) * w]);
            }
            _ => {}
        }
    }
    let found = d.download(&d.product(&d.upload(&a)?, &d.upload(&b)?, n)?, n * w)?;
    if let Some(i) = (0..n).find(|i| found[i * w..(i + 1) * w] != want[i * w..(i + 1) * w]) {
        return Err(format!("product at n = {n}: row {i} is not the one known"));
    }
    drop((a, b, found, want));

    // the closure of 256 cycles of 64
    let cycle = 64;
    let mut rules = Rules { dense: Dense::Always, ..Rules::default() };
    let rows: Vec<_> = (0..n).map(|i| vec![constant(i), constant(i - i % cycle + (i + 1) % cycle)]).collect();
    rules.tables.insert(Symbol::new("b"), Table::from(rows).into());
    rules.arity.insert(Symbol::new("b"), 2);
    rules.arity.insert(Symbol::new("p"), 2);
    let atom = |p: &str, x: usize, y: usize| Atom::new(&Symbol::new(p), vec![Slot::Var(x), Slot::Var(y)]);
    rules.rules.push(Rule { head: atom("p", 0, 1), body: vec![atom("b", 0, 1)] });
    rules.rules.push(Rule { head: atom("p", 0, 2), body: vec![atom("p", 0, 1), atom("p", 1, 2)] });
    let found = evaluate(d, &rules).map_err(|why| format!("dense ext at n = {n}: {why}"))?;
    let number = |t: &Term| match t {
        Term::Ctor(c, _) => c.idx as usize,
        _ => usize::MAX,
    };
    let p = found.ext.get(&Symbol::new("p")).map_or(vec![], Tuples::rows);
    let expected = n * cycle;
    if p.len() != expected || p.iter().any(|r| number(&r[0]) / cycle != number(&r[1]) / cycle) {
        return Err(format!(
            "dense ext at n = {n}: {} rows, not the {expected} of the cycles' closure",
            p.len()
        ));
    }
    if found.rounds != 8 {
        return Err(format!("dense ext at n = {n}: {} rounds, not 8", found.rounds));
    }
    match found.components.iter().find_map(|c| c.dense.as_ref()) {
        Some(dense) if dense.n == n => Ok(()),
        other => Err(format!("dense ext at n = {n}: the dense plan was not taken at that size ({other:?})")),
    }
}

/// The primitives that work block by block, at the lengths where a block, a block of blocks
/// or a block of the sort ends, on elements of every width up to 32 bits; and totals that do
/// not fit in 32 bits, which are errors on every device.
fn blocks<D: Device>(d: &D, seed: u64) -> Result<(), String> {
    let cpu = Cpu;
    let rng = &mut Rng::new(seed ^ 0xb10c_5e5e);
    let up = |data: &[u32]| d.upload(data);
    for n in [255, 256, 257, 511, 512, 513, 65_535, 65_536, 65_537, 131_073] {
        // scan: the greatest elements whose total still fits
        let most = u32::MAX as usize / n;
        let x: Vec<u32> = (0..n).map(|_| (most - rng.below(3)) as u32).collect();
        let (expected, total) = cpu.scan(&x, n)?;
        let (sums, found) = d.scan(&up(&x)?, n)?;
        if found != total {
            return Err(format!("scan of {n} elements: the total is {found}, `cpu` has {total}"));
        }
        same(&format!("scan of {n} elements"), seed, &expected, &d.download(&sums, n)?)?;
        // sort: a column of each width, equal rows among them; then a merge of its halves
        let widths = [1 + rng.below(32) as u32, 32];
        let t: Vec<u32> = widths
            .iter()
            .flat_map(|w| (0..n).map(|_| rng.draw() as u32 >> (32 - w)).collect::<Vec<_>>())
            .map(|x| if x % 3 == 0 { x & 0x8000_00ff } else { x })
            .collect();
        let expected = cpu.sort(&t, n, 2)?;
        same(&format!("sort of {n} rows"), seed, &expected, &d.download(&d.sort(&up(&t)?, n, 2)?, n)?)?;
        let sorted = cpu.gather(&t, n, 2, &expected, n)?;
        let part = |odd: usize| -> (Vec<u32>, usize) {
            let rows: Vec<usize> = (0..n).filter(|i| usize::from(i % 7 < 3) == odd).collect();
            let (sorted, picked) = (&sorted, &rows);
            let table = [0, n].into_iter().flat_map(|c| picked.iter().map(move |i| sorted[c + i])).collect();
            (table, rows.len())
        };
        let ((a, na), (b, nb)) = (part(0), part(1));
        let merged = d.merge(&up(&a)?, na, &up(&b)?, nb, 2)?;
        same(&format!("merge to {n} rows"), seed, &sorted, &d.download(&merged, 2 * n)?)?;
    }
    for x in [vec![u32::MAX, 1], vec![1 << 31; 2], vec![1 << 16; 65_536], vec![u32::MAX; 1000]] {
        if d.scan(&up(&x)?, x.len()).is_ok() {
            return Err(format!("scan: a total of {} elements that does not fit is no error", x.len()));
        }
    }
    // 70,000 equal rows with 70,000 equal rows: 4.9 billion pairs.
    let equal = up(&vec![7; 70_000])?;
    if d.join(&equal, 70_000, &equal, 70_000, 1).is_ok() {
        return Err("join: a result of 4,900,000,000 pairs is no error".into());
    }
    Ok(())
}

/// Runs `rounds` rounds of every check, with inputs of at most `most` rows. Returns the
/// number of rounds, or the first difference found.
pub fn check<D: Device + Clone>(device: &D, seed: u64, rounds: usize, most: usize) -> Result<usize, String> {
    if rounds > 0 {
        product_large(device, seed)?;
        blocks(device, seed)?;
    }
    for round in 0..rounds as u64 {
        primitives_once(device, seed.wrapping_add(round), most)?;
        batches_once(device, seed.wrapping_add(round), most)?;
        rules_once(device, seed.wrapping_add(round))?;
        if round % 10 == 0 {
            dense_once(device, seed.wrapping_add(round))?;
        }
    }
    Ok(rounds)
}
