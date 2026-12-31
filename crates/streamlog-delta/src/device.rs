//! The device contract (`docs/implementation/device-contract.md`): buffers of unsigned 32-bit integers and the
//! relational primitives over them, and the `cpu` device, which implements each primitive
//! in the plainest way and is the oracle for every other device.
//!
//! A device sees numbers only. Each result is a function of the inputs: a device has no
//! latitude in what a primitive returns, only in how it computes it.
//!
//! **Tables.** A table of `cols` columns and `rows` rows is one buffer of `cols · rows`
//! elements, column after column: the element of column `j` in row `i` is at `j · rows + i`.
//!
//! **Plans.** `matches` and `project` read a *plan*, the encoding of a batch of requests:
//!
//! ```text
//! plan[0]                 R, the number of requests
//! plan[1 + 7r ..][..7]    the head of request r:
//!                           pair_start   the number of (request, row) pairs before r
//!                           row_start    the first row of the relation that r looks at
//!                           rows         how many rows it looks at
//!                           pattern      index in the plan of its pattern
//!                           arity        the number of columns of its relation
//!                           projection   index in the plan of its projection
//!                           width        the number of projected columns
//! pattern                 per column three elements: the offset of the column in the
//!                         store; a kind; a value. Kind 0: no condition. Kind 1: the row
//!                         has `value` in this column. Kind 2: the row has the same element
//!                         in this column as in the column at offset `value` of the store.
//! projection              per projected column its offset in the store
//! ```
//!
//! The pairs of a plan are numbered request after request, and within a request row after
//! row. Every request of a plan looks at one row at least.

use std::collections::BTreeMap;
use streamlog_core::threads::{at_once, fill_parts};

/// The value that is no code.
pub const NONE: u32 = u32::MAX;

/// The number of elements of the head of a request in a plan.
pub const HEAD: usize = 7;
pub const ANY: u32 = 0;
pub const CONST: u32 = 1;
pub const SAME: u32 = 2;

/// The operations of a test of `filter`: `<`, `≤`, `=`, `≠` on codes.
pub const LT: u32 = 0;
pub const LE: u32 = 1;
pub const EQ: u32 = 2;
pub const NE: u32 = 3;
/// The kinds of an operand of a test of `filter`: a column of the row, or a code.
pub const COLUMN: u32 = 0;
pub const CODE: u32 = 1;
/// The number of elements of a test of `filter`.
pub const TEST: usize = 5;
/// The aggregates of `reduce`: the number of rows of a group, the sum of the numbers of a
/// column, the least and the greatest element of a column.
pub const COUNT: u32 = 0;
pub const SUM: u32 = 1;
pub const LEAST: u32 = 2;
pub const GREATEST: u32 = 3;
/// The operations of `arith` on numbers: `int::add`, `int::sub`, `int::mul`, and `int::div`
/// and `int::mod`, which round towards negative infinity (§1.8).
pub const ADD: u32 = 0;
pub const SUB: u32 = 1;
pub const MUL: u32 = 2;
pub const DIV: u32 = 3;
pub const MOD: u32 = 4;
/// The element that holds the number 0 in a column of type `int` (*typed columns*): the
/// number `n` is the element `n + 2³¹`, for `n` from −2³¹ to 2³¹ − 2.
pub const ZERO: u32 = 1 << 31;

pub type Res<T> = Result<T, String>;

/// The pairs of a join: the rows of the one side, those of the other, and how many there are.
pub type Joined<B> = (B, B, usize);

/// The most rows a table may have without a look at the memory that is left.
const UNASKED: usize = 1 << 26;

/// What an error says when there is no memory for a table or a buffer, or no number for its elements: nothing is wrong with the device then, and
/// what was to be computed may be in another way.
pub const TOO_LARGE: &str = "too large for the device";

/// An error if a step with a table of this size, which takes `width` elements for each row of it,
/// would take more memory than `device` has left. The caller gives the evaluation up then, and
/// the relations are evaluated in another way; reaching the limit of the process would end it.
/// Fewer rows are not looked at.
pub(crate) fn affordable<D: Device + ?Sized>(device: &D, rows: usize, cols: usize, width: usize) -> Res<()> {
    let bytes = rows.saturating_mul(width).saturating_mul(size_of::<u32>());
    if rows > UNASKED {
        if let Some(room) = device.room().filter(|room| bytes > *room) {
            let (mib, left) = (bytes >> 20, room >> 20);
            return Err(format!(
                "a table of {rows} rows and {cols} columns is {TOO_LARGE}: a step with it may take {mib} MiB, and {left} MiB are left"
            ));
        }
    }
    Ok(())
}

/// A device. Every primitive accepts the length zero. A failure is reported as `Err` and is
/// never absorbed into a result.
pub trait Device: Send + Sync + 'static {
    type Buffer: Send + Sync + 'static;

    /// The name that the batch record carries.
    fn name(&self) -> &str;

    /// The bytes that new buffers may take, if the device has to say so itself. One whose buffers
    /// are memory of the process does, since an allocation beyond the limit of the process ends
    /// it, and so does a GPU that shares the machine's memory, which hands out more than there
    /// is. A device with memory of its own refuses a buffer that does not fit.
    fn room(&self) -> Option<usize> {
        None
    }

    fn upload(&self, data: &[u32]) -> Res<Self::Buffer>;

    /// The first `len` elements of the buffer.
    fn download(&self, buffer: &Self::Buffer, len: usize) -> Res<Vec<u32>>;

    /// [`upload`](Device::upload) of what the caller needs no more. A device whose buffers are memory
    /// of the process takes it as it is.
    fn upload_vec(&self, data: Vec<u32>) -> Res<Self::Buffer> {
        self.upload(&data)
    }

    /// The columns one after the other in a new buffer.
    fn upload_columns(&self, columns: &[&[u32]]) -> Res<Self::Buffer> {
        self.upload_vec(one_after_the_other(columns))
    }

    /// [`download`](Device::download) of a buffer that nobody needs any more. A device whose buffers
    /// are memory of the process gives it away.
    fn download_vec(&self, buffer: Self::Buffer, len: usize) -> Res<Vec<u32>> {
        self.download(&buffer, len)
    }

    /// The ranges put one after the other in a new buffer: of each part `(buffer, start,
    /// len)` the `len` elements from `start`. Because a table is stored column after
    /// column, this is how columns are taken from tables and put side by side.
    fn assemble(&self, parts: &[(&Self::Buffer, usize, usize)]) -> Res<Self::Buffer>;

    /// One flag per pair of the plan: 1 if the row satisfies the pattern of the request.
    fn matches(&self, store: &Self::Buffer, plan: &Self::Buffer, pairs: usize) -> Res<Self::Buffer>;

    /// The exclusive prefix sums `yᵢ = x₀ + … + xᵢ₋₁` of the first `n` elements, and their
    /// total. The total must be below 2³².
    fn scan(&self, x: &Self::Buffer, n: usize) -> Res<(Self::Buffer, usize)>;

    /// The indices of the flags that are 1, ascending. `positions` is the scan of the
    /// flags and `total` its total.
    fn compact(
        &self,
        flags: &Self::Buffer,
        positions: &Self::Buffer,
        n: usize,
        total: usize,
    ) -> Res<Self::Buffer>;

    /// For the pairs listed in `pairs`: a table of `1 + width` columns and `found` rows.
    /// The first column is the number of the request of the pair; the others are the
    /// projected columns of its row, and zero beyond the width of the request.
    fn project(
        &self,
        store: &Self::Buffer,
        plan: &Self::Buffer,
        pairs: &Self::Buffer,
        found: usize,
        width: usize,
    ) -> Res<Self::Buffer>;

    /// The rows of a table at the given indices: a table of `cols` columns and `m` rows.
    fn gather(
        &self,
        table: &Self::Buffer,
        rows: usize,
        cols: usize,
        index: &Self::Buffer,
        m: usize,
    ) -> Res<Self::Buffer>;

    /// The permutation that sorts the rows of a table lexicographically; equal rows keep
    /// their order.
    fn sort(&self, table: &Self::Buffer, rows: usize, cols: usize) -> Res<Self::Buffer>;

    /// Flags: 1 on every row that differs from the row before it, and on the first row.
    fn unique(&self, table: &Self::Buffer, rows: usize, cols: usize) -> Res<Self::Buffer>;

    /// The pairs `(i, j)` of a row of `a` and a row of `b` that are equal, ascending in
    /// `(i, j)`: two buffers and their length. `a` has `n` rows, `b` has `m`, both `cols`
    /// columns: the key columns of the join.
    fn join(
        &self,
        a: &Self::Buffer,
        n: usize,
        b: &Self::Buffer,
        m: usize,
        cols: usize,
    ) -> Res<(Self::Buffer, Self::Buffer, usize)>;

    /// [`join`](Device::join) with a table `b` whose rows ascend lexicographically: it needs no sorting.
    fn join_ascending(
        &self,
        a: &Self::Buffer,
        n: usize,
        b: &Self::Buffer,
        m: usize,
        cols: usize,
    ) -> Res<(Self::Buffer, Self::Buffer, usize)> {
        self.join(a, n, b, m, cols)
    }

    /// [`join`](Device::join), or [`join_ascending`](Device::join_ascending) if the rows of `b` are `ascending`; `None` if there are more than `most`
    /// pairs. A device that counts them before it writes them takes no memory for them then.
    fn join_most(
        &self,
        (a, n): (&Self::Buffer, usize),
        (b, m): (&Self::Buffer, usize),
        cols: usize,
        ascending: bool,
        most: usize,
    ) -> Res<Option<Joined<Self::Buffer>>> {
        let joined =
            if ascending { self.join_ascending(a, n, b, m, cols) } else { self.join(a, n, b, m, cols) }?;
        Ok((joined.2 <= most).then_some(joined))
    }

    /// Flags on the rows of `a`: 1 if the row is not a row of `b`. The rows of `b` are
    /// distinct and ascend lexicographically.
    fn difference(
        &self,
        a: &Self::Buffer,
        n: usize,
        b: &Self::Buffer,
        m: usize,
        cols: usize,
    ) -> Res<Self::Buffer>;

    /// The new rows of a round: of a table whose rows ascend lexicographically each row once, in their
    /// order, without those of the tables `held`, which are given with their numbers of rows, as `b` of
    /// [`difference`](Device::difference). The table of these rows and their number, or `None` if they
    /// are all rows of the table.
    fn fresh(
        &self,
        table: &Self::Buffer,
        rows: usize,
        cols: usize,
        held: &[(&Self::Buffer, usize)],
    ) -> Res<Option<(Self::Buffer, usize)>> {
        let mut left = flagged(self, table, rows, cols, &self.unique(table, rows, cols)?)?;
        for (b, m) in held.iter().filter(|(_, m)| *m > 0) {
            let (table, rows) = left.as_ref().map_or((table, rows), |(t, n)| (t, *n));
            if rows == 0 {
                break;
            }
            let flags = self.difference(table, rows, b, *m, cols)?;
            left = flagged(self, table, rows, cols, &flags)?.or(left);
        }
        Ok(left)
    }

    /// The rows of `a` and of `b` in one table, ascending. Both ascend lexicographically; they
    /// have `n` and `m` rows of `cols` columns. A row that is in both is there twice. A
    /// device without a way of its own puts them together and sorts.
    fn merge(
        &self,
        a: &Self::Buffer,
        n: usize,
        b: &Self::Buffer,
        m: usize,
        cols: usize,
    ) -> Res<Self::Buffer> {
        let parts: Vec<_> = (0..cols).flat_map(|c| [(a, c * n, n), (b, c * m, m)]).collect();
        let both = self.assemble(&parts)?;
        let order = self.sort(&both, n + m, cols)?;
        self.gather(&both, n + m, cols, &order, n + m)
    }

    /// Flags on the rows of a table of `cols` columns: 1 if the row passes every test of
    /// `tests`, a list on the host of five elements per test: the operation (`LT`, `LE`,
    /// `EQ`, `NE`) and two operands, each a kind and a value: `COLUMN` and the number of a
    /// column of the table, or `CODE` and a code. The test holds if the left operand stands
    /// in the relation to the right one, as numbers. Codes are numbered in the canonical
    /// order, so this is the order `≺` of the constants (specification §3.6, the backend
    /// obligation). A list that is not of whole tests, or that names an unknown operation
    /// or kind or a column the table does not have, is an error (`check_tests`).
    fn filter(&self, table: &Self::Buffer, rows: usize, cols: usize, tests: &[u32]) -> Res<Self::Buffer>;

    /// One row per group of a table of `cols` columns, in the order of the groups: a group
    /// is a run of rows whose first `keys` columns are equal (in a table sorted by them,
    /// every row with those keys). The result has `keys + 1` columns: the key columns of
    /// the group, then its aggregate by `op`: `COUNT`, the number of its rows; `SUM`, the
    /// sum of the numbers in column `value`, a column of type `int`; `LEAST` and
    /// `GREATEST`, the least and the greatest element of column `value`. A count and a sum
    /// are numbers, written as elements (`ZERO`); one outside −2³¹ … 2³¹ − 2 is an error, as
    /// are an unknown `op`, more keys than columns, and for `SUM`, `LEAST` and `GREATEST` a
    /// column the table does not have (`check_reduce`). Returns the result and the number
    /// of groups: none for no rows, one for no keys.
    fn reduce(
        &self,
        table: &Self::Buffer,
        rows: usize,
        cols: usize,
        keys: usize,
        op: u32,
        value: usize,
    ) -> Res<(Self::Buffer, usize)>;

    /// For every row of a table of `cols` columns, `op` on two numbers (`ADD`, `SUB`, `MUL`,
    /// `DIV`, `MOD`; division and remainder round towards negative infinity, as `int::div`
    /// and `int::mod` do), each operand a column of type `int` of the row or a number:
    /// `operands`, a list on the host of a kind and a value for each, `COLUMN` and a column,
    /// or `CODE` and the element of a number. Returns the results, one element per row, and
    /// flags: 0 on a row that divides by zero, which has no result (the element is then 0),
    /// 1 on every other row. A result outside −2³¹ … 2³¹ − 2 is an error, never a wrapped
    /// value or a dropped row: it exists, and the CPU computes it. So are an unknown
    /// operation and operands that are not two of a known kind and column (`check_arith`).
    fn arith(
        &self,
        table: &Self::Buffer,
        rows: usize,
        cols: usize,
        op: u32,
        operands: &[u32],
    ) -> Res<(Self::Buffer, Self::Buffer)>;

    /// The Boolean product of two `n × n` bit matrices (A8, the dense plan of `ext(p)`):
    /// each is `n` rows of `w = ⌈n/32⌉` elements, bit `k` of a row in element `k / 32` at
    /// bit `k % 32`. Row `i` of the result is the OR of the rows `b[k]` for every `k < n`
    /// whose bit is set in row `i` of `a`. Bits of `a` at `n` or beyond are ignored, and
    /// those of the result are zero (`product_rows`).
    fn product(&self, a: &Self::Buffer, b: &Self::Buffer, n: usize) -> Res<Self::Buffer>;

    /// Some rows of a product: `a` has `rows ≤ n` rows, and so has the result, else as
    /// [`Device::product`]. A device that has no way of its own adds rows without bits.
    fn product_of_rows(
        &self,
        a: &Self::Buffer,
        rows: usize,
        b: &Self::Buffer,
        n: usize,
    ) -> Res<Self::Buffer> {
        let w = n.div_ceil(32);
        let without = self.upload(&vec![0; n.saturating_sub(rows) * w])?;
        let whole = self.assemble(&[(a, 0, rows * w), (&without, 0, n.saturating_sub(rows) * w)])?;
        self.assemble(&[(&self.product(&whole, b, n)?, 0, rows * w)])
    }

    /// How much work a product is here, if the first matrix has `ones` bits, in a measure of the
    /// device's own: to expect from the time of one product what another will take. For every
    /// element of the result the kernel looks at the elements of a row of the first matrix and, for
    /// each of its bits, at one of the second.
    fn product_work(&self, n: usize, ones: usize) -> f64 {
        let w = n.div_ceil(32) as f64;
        w * (n as f64 * w + 4.0 * ones as f64)
    }

    /// Whether the buffer holds what it was to hold. A device may report that a step failed only after
    /// the primitive has given its result, but to whoever reads that or anything made of it. A result that nobody reads yet,
    /// because it stays on the device, counts as computed only after this.
    fn finished(&self, _buffer: &Self::Buffer) -> Res<()> {
        Ok(())
    }

    /// An evaluation or a batch on the device is done: a device that keeps the memory of
    /// buffers that were dropped, to use it again, gives it back now, but for a little. It
    /// says nothing about buffers that are held, and other work may be going on.
    fn rest(&self) {}
}

/// The rows of a table that are flagged, and their number; `None` if all are.
fn flagged<D: Device + ?Sized>(
    device: &D,
    table: &D::Buffer,
    rows: usize,
    cols: usize,
    flags: &D::Buffer,
) -> Res<Option<(D::Buffer, usize)>> {
    let (positions, found) = device.scan(flags, rows)?;
    if found == rows {
        return Ok(None);
    }
    affordable(device, found, cols, cols + 1)?;
    let index = device.compact(flags, &positions, rows, found)?;
    drop(positions);
    Ok(Some((device.gather(table, rows, cols, &index, found)?, found)))
}

/// Tells a device that the work on it is done ([`Device::rest`]) when it is dropped, whether
/// the work gave a result or an error.
pub(crate) struct Resting<'d, D: Device>(pub(crate) &'d D);

impl<D: Device> Drop for Resting<'_, D> {
    fn drop(&mut self) {
        self.0.rest();
    }
}

/// The bits of the last element of a row of a bit matrix of `n` columns that are columns.
pub fn last_mask(n: usize) -> u32 {
    if n % 32 == 0 { u32::MAX } else { (1u32 << (n % 32)) - 1 }
}

/// Rows `first ..` of the product of the bit matrices `a` and `b` of `n` columns, into
/// `out` (whole rows): the plain reading of `Device::product`, shared by the reference
/// devices.
pub fn product_rows(a: &[u32], b: &[u32], n: usize, first: usize, out: &mut [u32]) {
    let w = n.div_ceil(32);
    if w == 0 {
        return;
    }
    for (r, row) in out.chunks_mut(w).enumerate() {
        let i = first + r;
        row.fill(0);
        for k in 0..n {
            if a[i * w + k / 32] >> (k % 32) & 1 == 1 {
                for (x, y) in row.iter_mut().zip(&b[k * w..(k + 1) * w]) {
                    *x |= *y;
                }
            }
        }
        row[w - 1] &= last_mask(n);
    }
}

/// The operands of an `arith` checked against the table it reads: two, each a kind and a
/// value, `COLUMN` and a column of the table, or `CODE` and the element of a number.
pub fn check_arith(cols: usize, op: u32, operands: &[u32]) -> Res<()> {
    if op > MOD {
        return Err(format!("arith: the unknown operation {op}"));
    }
    if operands.len() != 4 {
        return Err(format!("arith: {} elements are not two operands", operands.len()));
    }
    for (kind, value) in [(operands[0], operands[1]), (operands[2], operands[3])] {
        match kind {
            COLUMN if (value as usize) < cols => {}
            CODE => {}
            COLUMN => return Err(format!("arith: column {value} of {cols}")),
            _ => return Err(format!("arith: an operand of the unknown kind {kind}")),
        }
    }
    Ok(())
}

/// The result of `arith` on the numbers `a` and `b`: `Ok(None)` for a division by zero,
/// which has no result; `Err` for a result outside the numbers that have elements. The
/// plain reading, shared by the reference devices.
pub fn arith_of(op: u32, a: i64, b: i64) -> Res<Option<u32>> {
    let n = match op {
        ADD => a + b,
        SUB => a - b,
        MUL => a * b,
        _ if b == 0 => return Ok(None),
        DIV => a.div_euclid(b) - i64::from(b < 0 && a.rem_euclid(b) != 0),
        _ => {
            let r = a.rem_euclid(b);
            if b < 0 && r != 0 { r + b } else { r }
        }
    };
    number(n).map(Some).ok_or_else(|| "arith: a result does not fit in 32 bits".to_string())
}

/// Operand `k` of an `arith` at row `i`, as a number.
pub fn operand_of(table: &[u32], rows: usize, operands: &[u32], k: usize, i: usize) -> i64 {
    let (kind, value) = (operands[2 * k], operands[2 * k + 1]);
    let element = if kind == COLUMN { table[value as usize * rows + i] } else { value };
    i64::from(element) - i64::from(ZERO)
}

/// The arguments of a `reduce` checked against the table it reads.
pub fn check_reduce(cols: usize, keys: usize, op: u32, value: usize) -> Res<()> {
    if op > GREATEST {
        return Err(format!("reduce: the unknown aggregate {op}"));
    }
    if keys > cols {
        return Err(format!("reduce: {keys} keys of {cols} columns"));
    }
    if op != COUNT && value >= cols {
        return Err(format!("reduce: column {value} of {cols}"));
    }
    Ok(())
}

/// The element of the number `n`, if it has one (*typed columns*).
pub fn number(n: i64) -> Option<u32> {
    n.checked_add(i64::from(ZERO)).filter(|e| (0..i64::from(NONE)).contains(e)).map(|e| e as u32)
}

/// The aggregate of a group of `count` rows whose elements in the value column are
/// `elements` (`reduce`): `None` if a count or a sum has no element. The plain reading,
/// shared by the reference devices.
pub fn aggregate(op: u32, count: usize, elements: impl Iterator<Item = u32>) -> Option<u32> {
    match op {
        COUNT => number(i64::try_from(count).ok()?),
        // At most 2³² − 1 rows of numbers within ±2³¹: the sum stays within ±2⁶³.
        SUM => number(elements.map(|e| i64::from(e) - i64::from(ZERO)).sum()),
        LEAST => elements.min(),
        _ => elements.max(),
    }
}

/// The groups of `reduce`: the first row of every run of rows with equal first `keys`
/// columns.
pub fn group_starts(table: &[u32], rows: usize, keys: usize) -> Vec<usize> {
    (0..rows)
        .filter(|i| *i == 0 || (0..keys).any(|j| table[j * rows + i] != table[j * rows + i - 1]))
        .collect()
}

/// The tests of a `filter` checked against the table they read: known operations and kinds,
/// and columns that the table has.
pub fn check_tests(tests: &[u32], cols: usize) -> Res<()> {
    if tests.len() % TEST != 0 {
        return Err(format!("filter: {} elements are no whole number of tests", tests.len()));
    }
    for k in 0..tests.len() / TEST {
        let t = &tests[TEST * k..TEST * (k + 1)];
        if t[0] > NE {
            return Err(format!("filter: test {k} has the unknown operation {}", t[0]));
        }
        for (kind, value) in [(t[1], t[2]), (t[3], t[4])] {
            match kind {
                COLUMN if (value as usize) < cols => {}
                CODE => {}
                COLUMN => return Err(format!("filter: test {k} reads column {value} of {cols}")),
                _ => return Err(format!("filter: test {k} has an operand of the unknown kind {kind}")),
            }
        }
    }
    Ok(())
}

/// Whether row `i` of a table of `rows` rows passes the tests: the plain reading of
/// `filter`, shared by the reference devices.
pub fn passes(table: &[u32], rows: usize, tests: &[u32], i: usize) -> bool {
    let operand =
        |kind: u32, value: u32| if kind == COLUMN { table[value as usize * rows + i] } else { value };
    (0..tests.len() / TEST).all(|k| {
        let t = &tests[TEST * k..TEST * (k + 1)];
        let (a, b) = (operand(t[1], t[2]), operand(t[3], t[4]));
        match t[0] {
            LT => a < b,
            LE => a <= b,
            EQ => a == b,
            _ => a != b,
        }
    })
}

/// The head of request `r` of a plan.
pub struct Head {
    pub pair_start: usize,
    pub row_start: usize,
    pub rows: usize,
    pub pattern: usize,
    pub arity: usize,
    pub projection: usize,
    pub width: usize,
}

impl Head {
    pub fn read(plan: &[u32], r: usize) -> Head {
        let h = &plan[1 + HEAD * r..1 + HEAD * (r + 1)];
        Head {
            pair_start: h[0] as usize,
            row_start: h[1] as usize,
            rows: h[2] as usize,
            pattern: h[3] as usize,
            arity: h[4] as usize,
            projection: h[5] as usize,
            width: h[6] as usize,
        }
    }
}

/// The request to which a pair of the plan belongs: the last one that starts at or before
/// it.
pub fn request_of(plan: &[u32], pair: usize) -> usize {
    let requests = plan[0] as usize;
    let (mut low, mut high) = (0, requests);
    while high - low > 1 {
        let mid = low + (high - low) / 2;
        if plan[1 + HEAD * mid] as usize <= pair {
            low = mid;
        } else {
            high = mid;
        }
    }
    low
}

fn row_of(table: &[u32], rows: usize, cols: usize, i: usize) -> impl Iterator<Item = u32> + '_ {
    (0..cols).map(move |j| table[j * rows + i])
}

/// A device for the products of the dense plan only (A8), its bit matrices on the host,
/// laid out as for [`Device::product`]. The Neural Engine is one (`ane` in
/// `streamlog-devices`); [`Products`] makes one of any device.
pub trait Multiplier: Send + Sync {
    /// The name that the reports carry.
    fn name(&self) -> &str;

    /// Whether a product of `n × n` matrices runs where this multiplier is meant to run it.
    /// Core ML, for one, plans small products on the CPU rather than the Neural Engine. The
    /// product is exact either way; this is for placement.
    fn takes(&self, _n: usize) -> bool {
        true
    }

    /// As [`Device::product_work`].
    fn work(&self, n: usize, _ones: usize) -> f64 {
        n as f64 * n as f64 * n.div_ceil(32) as f64
    }

    /// The seconds that the first product of a size may cost, beside what later ones take: other
    /// devices must have worked for a good deal longer before this one is tried
    /// ([`Trials`](crate::pace::Trials)).
    fn opening(&self) -> f64 {
        6e-5
    }

    /// [`Device::product`] of `a` and `b`, each `n` rows of `⌈n/32⌉` elements.
    fn product(&self, a: &[u32], b: &[u32], n: usize) -> Res<Vec<u32>>;

    /// The evaluation that asked for products is done: as [`Device::rest`].
    fn rest(&self) {}
}

/// The products of a device as a [`Multiplier`]: the matrices uploaded, multiplied there,
/// the result downloaded.
pub struct Products<'d, D>(pub &'d D);

/// Several devices of one kind on one product: each computes some of its rows, at the same time as the
/// others, from the same rows of the first matrix and the whole second one.
pub struct Together<'d, D> {
    name: String,
    devices: Vec<&'d D>,
}

impl<'d, D: Device> Together<'d, D> {
    /// These devices, at least one, in this order.
    pub fn of(devices: Vec<&'d D>) -> Together<'d, D> {
        assert!(!devices.is_empty(), "a product needs a device");
        let name = devices.iter().map(|d| d.name()).collect::<Vec<_>>().join(" and ");
        Together { name, devices }
    }
}

impl<D: Device> Multiplier for Together<'_, D> {
    fn name(&self) -> &str {
        &self.name
    }

    fn work(&self, n: usize, ones: usize) -> f64 {
        self.devices[0].product_work(n, ones)
    }

    fn product(&self, a: &[u32], b: &[u32], n: usize) -> Res<Vec<u32>> {
        let w = n.div_ceil(32);
        need("product", a, n * w)?;
        need("product", b, n * w)?;
        // Whole rows for each: `n = 0` has none, and few rows not one for every device.
        let size = n.div_ceil(self.devices.len()).max(1) * w.max(1);
        let parts = at_once(a[..n * w].chunks(size).zip(&self.devices), |(a, device)| -> Res<Vec<u32>> {
            let rows = a.len() / w;
            let c = device.product_of_rows(&device.upload(a)?, rows, &device.upload(&b[..n * w])?, n)?;
            device.download(&c, a.len())
        });
        Ok(parts.into_iter().collect::<Res<Vec<_>>>()?.concat())
    }

    fn rest(&self) {
        self.devices.iter().for_each(|device| device.rest());
    }
}

impl<D: Device> Multiplier for Products<'_, D> {
    fn name(&self) -> &str {
        self.0.name()
    }

    fn work(&self, n: usize, ones: usize) -> f64 {
        self.0.product_work(n, ones)
    }

    fn product(&self, a: &[u32], b: &[u32], n: usize) -> Res<Vec<u32>> {
        let w = n.div_ceil(32);
        need("product", a, n * w)?;
        need("product", b, n * w)?;
        let c = self.0.product(&self.0.upload(&a[..n * w])?, &self.0.upload(&b[..n * w])?, n)?;
        self.0.download(&c, n * w)
    }

    fn rest(&self) {
        self.0.rest();
    }
}

/// A device with the primitives of `device` and the product of `products`, the matrices
/// moved through the host: the device `ane` is `cores` with its products on the Neural
/// Engine. Its name is that of the multiplier.
#[derive(Clone, Debug)]
pub struct WithProduct<D, M> {
    pub device: D,
    pub products: M,
}

/// The columns in one piece of memory, copied on several threads if they are long.
pub(crate) fn one_after_the_other(columns: &[&[u32]]) -> Vec<u32> {
    let mut all = vec![0; columns.iter().map(|c| c.len()).sum()];
    let mut rest = all.as_mut_slice();
    for column in columns {
        let (here, after) = rest.split_at_mut(column.len());
        fill_parts(here, |start, piece| piece.copy_from_slice(&column[start..start + piece.len()]));
        rest = after;
    }
    all
}

impl<D: Device, M: Multiplier + 'static> Device for WithProduct<D, M> {
    type Buffer = D::Buffer;

    fn name(&self) -> &str {
        self.products.name()
    }

    fn room(&self) -> Option<usize> {
        self.device.room()
    }

    fn upload(&self, data: &[u32]) -> Res<D::Buffer> {
        self.device.upload(data)
    }

    fn download(&self, buffer: &D::Buffer, len: usize) -> Res<Vec<u32>> {
        self.device.download(buffer, len)
    }

    fn upload_vec(&self, data: Vec<u32>) -> Res<D::Buffer> {
        self.device.upload_vec(data)
    }

    fn upload_columns(&self, columns: &[&[u32]]) -> Res<D::Buffer> {
        self.device.upload_columns(columns)
    }

    fn download_vec(&self, buffer: D::Buffer, len: usize) -> Res<Vec<u32>> {
        self.device.download_vec(buffer, len)
    }

    fn assemble(&self, parts: &[(&D::Buffer, usize, usize)]) -> Res<D::Buffer> {
        self.device.assemble(parts)
    }

    fn matches(&self, store: &D::Buffer, plan: &D::Buffer, pairs: usize) -> Res<D::Buffer> {
        self.device.matches(store, plan, pairs)
    }

    fn scan(&self, x: &D::Buffer, n: usize) -> Res<(D::Buffer, usize)> {
        self.device.scan(x, n)
    }

    fn compact(&self, flags: &D::Buffer, positions: &D::Buffer, n: usize, total: usize) -> Res<D::Buffer> {
        self.device.compact(flags, positions, n, total)
    }

    fn project(
        &self,
        store: &D::Buffer,
        plan: &D::Buffer,
        pairs: &D::Buffer,
        found: usize,
        width: usize,
    ) -> Res<D::Buffer> {
        self.device.project(store, plan, pairs, found, width)
    }

    fn gather(
        &self,
        table: &D::Buffer,
        rows: usize,
        cols: usize,
        index: &D::Buffer,
        m: usize,
    ) -> Res<D::Buffer> {
        self.device.gather(table, rows, cols, index, m)
    }

    fn sort(&self, table: &D::Buffer, rows: usize, cols: usize) -> Res<D::Buffer> {
        self.device.sort(table, rows, cols)
    }

    fn unique(&self, table: &D::Buffer, rows: usize, cols: usize) -> Res<D::Buffer> {
        self.device.unique(table, rows, cols)
    }

    fn join(
        &self,
        a: &D::Buffer,
        n: usize,
        b: &D::Buffer,
        m: usize,
        cols: usize,
    ) -> Res<(D::Buffer, D::Buffer, usize)> {
        self.device.join(a, n, b, m, cols)
    }

    fn join_ascending(
        &self,
        a: &D::Buffer,
        n: usize,
        b: &D::Buffer,
        m: usize,
        cols: usize,
    ) -> Res<(D::Buffer, D::Buffer, usize)> {
        self.device.join_ascending(a, n, b, m, cols)
    }

    fn join_most(
        &self,
        a: (&D::Buffer, usize),
        b: (&D::Buffer, usize),
        cols: usize,
        ascending: bool,
        most: usize,
    ) -> Res<Option<Joined<D::Buffer>>> {
        self.device.join_most(a, b, cols, ascending, most)
    }

    fn difference(&self, a: &D::Buffer, n: usize, b: &D::Buffer, m: usize, cols: usize) -> Res<D::Buffer> {
        self.device.difference(a, n, b, m, cols)
    }

    fn fresh(
        &self,
        table: &D::Buffer,
        rows: usize,
        cols: usize,
        held: &[(&D::Buffer, usize)],
    ) -> Res<Option<(D::Buffer, usize)>> {
        self.device.fresh(table, rows, cols, held)
    }

    fn merge(&self, a: &D::Buffer, n: usize, b: &D::Buffer, m: usize, cols: usize) -> Res<D::Buffer> {
        self.device.merge(a, n, b, m, cols)
    }

    fn filter(&self, table: &D::Buffer, rows: usize, cols: usize, tests: &[u32]) -> Res<D::Buffer> {
        self.device.filter(table, rows, cols, tests)
    }

    fn reduce(
        &self,
        table: &D::Buffer,
        rows: usize,
        cols: usize,
        keys: usize,
        op: u32,
        value: usize,
    ) -> Res<(D::Buffer, usize)> {
        self.device.reduce(table, rows, cols, keys, op, value)
    }

    fn arith(
        &self,
        table: &D::Buffer,
        rows: usize,
        cols: usize,
        op: u32,
        operands: &[u32],
    ) -> Res<(D::Buffer, D::Buffer)> {
        self.device.arith(table, rows, cols, op, operands)
    }

    fn product(&self, a: &D::Buffer, b: &D::Buffer, n: usize) -> Res<D::Buffer> {
        let w = n.div_ceil(32);
        let (a, b) = (self.device.download(a, n * w)?, self.device.download(b, n * w)?);
        self.device.upload(&self.products.product(&a, &b, n)?)
    }

    fn finished(&self, buffer: &D::Buffer) -> Res<()> {
        self.device.finished(buffer)
    }

    fn rest(&self) {
        self.device.rest();
    }
}

pub(crate) fn need(what: &str, buffer: &[u32], len: usize) -> Res<()> {
    if buffer.len() >= len {
        Ok(())
    } else {
        Err(format!("{what}: the buffer holds {} elements, {len} are needed", buffer.len()))
    }
}

/// The reference device: every primitive by the shortest sequential program.
#[derive(Clone, Copy, Debug, Default)]
pub struct Cpu;

impl Device for Cpu {
    type Buffer = Vec<u32>;

    fn name(&self) -> &str {
        "cpu"
    }

    fn room(&self) -> Option<usize> {
        streamlog_memory::room()
    }

    fn upload(&self, data: &[u32]) -> Res<Vec<u32>> {
        Ok(data.to_vec())
    }

    fn download(&self, buffer: &Vec<u32>, len: usize) -> Res<Vec<u32>> {
        need("download", buffer, len)?;
        Ok(buffer[..len].to_vec())
    }

    fn upload_vec(&self, data: Vec<u32>) -> Res<Vec<u32>> {
        Ok(data)
    }

    fn download_vec(&self, mut buffer: Vec<u32>, len: usize) -> Res<Vec<u32>> {
        need("download", &buffer, len)?;
        buffer.truncate(len);
        Ok(buffer)
    }

    fn matches(&self, store: &Vec<u32>, plan: &Vec<u32>, pairs: usize) -> Res<Vec<u32>> {
        let mut flags = Vec::with_capacity(pairs);
        let requests = plan.first().copied().unwrap_or(0) as usize;
        need("matches", plan, 1 + HEAD * requests)?;
        for r in 0..requests {
            let head = Head::read(plan, r);
            if head.pair_start != flags.len() {
                return Err(format!("matches: request {r} does not start at pair {}", flags.len()));
            }
            for i in head.row_start..head.row_start + head.rows {
                let fits = (0..head.arity).all(|j| {
                    let entry = &plan[head.pattern + 3 * j..head.pattern + 3 * j + 3];
                    let here = store[entry[0] as usize + i];
                    match entry[1] {
                        ANY => true,
                        CONST => here == entry[2],
                        _ => here == store[entry[2] as usize + i],
                    }
                });
                flags.push(u32::from(fits));
            }
        }
        if flags.len() != pairs {
            return Err(format!("matches: the plan has {} pairs, not {pairs}", flags.len()));
        }
        Ok(flags)
    }

    fn scan(&self, x: &Vec<u32>, n: usize) -> Res<(Vec<u32>, usize)> {
        need("scan", x, n)?;
        let mut out = Vec::with_capacity(n);
        let mut sum = 0u64;
        for v in &x[..n] {
            out.push(sum as u32);
            sum += u64::from(*v);
        }
        if sum >= u64::from(NONE) {
            return Err("scan: the total does not fit in 32 bits".into());
        }
        Ok((out, sum as usize))
    }

    fn compact(&self, flags: &Vec<u32>, positions: &Vec<u32>, n: usize, total: usize) -> Res<Vec<u32>> {
        need("compact", flags, n)?;
        need("compact", positions, n)?;
        let out: Vec<u32> = (0..n).filter(|i| flags[*i] != 0).map(|i| i as u32).collect();
        if out.len() != total {
            return Err(format!("compact: {} flags are set, not {total}", out.len()));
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
    ) -> Res<Vec<u32>> {
        need("project", pairs, found)?;
        let mut out = vec![0; (1 + width) * found];
        for t in 0..found {
            let pair = pairs[t] as usize;
            let r = request_of(plan, pair);
            let head = Head::read(plan, r);
            let row = head.row_start + (pair - head.pair_start);
            out[t] = r as u32;
            for w in 0..head.width.min(width) {
                out[(1 + w) * found + t] = store[plan[head.projection + w] as usize + row];
            }
        }
        Ok(out)
    }

    fn assemble(&self, parts: &[(&Vec<u32>, usize, usize)]) -> Res<Vec<u32>> {
        let mut out = Vec::with_capacity(parts.iter().map(|p| p.2).sum());
        for (buffer, start, len) in parts {
            need("assemble", buffer, start + len)?;
            out.extend_from_slice(&buffer[*start..start + len]);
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
    ) -> Res<Vec<u32>> {
        need("gather", table, rows * cols)?;
        need("gather", index, m)?;
        let mut out = Vec::with_capacity(cols * m);
        for j in 0..cols {
            for i in &index[..m] {
                let i = *i as usize;
                if i >= rows {
                    return Err(format!("gather: index {i} in a table of {rows} rows"));
                }
                out.push(table[j * rows + i]);
            }
        }
        Ok(out)
    }

    fn sort(&self, table: &Vec<u32>, rows: usize, cols: usize) -> Res<Vec<u32>> {
        need("sort", table, rows * cols)?;
        let mut perm: Vec<u32> = (0..rows as u32).collect();
        // A stable sort: equal rows keep their order.
        perm.sort_by(|a, b| {
            row_of(table, rows, cols, *a as usize).cmp(row_of(table, rows, cols, *b as usize))
        });
        Ok(perm)
    }

    fn unique(&self, table: &Vec<u32>, rows: usize, cols: usize) -> Res<Vec<u32>> {
        need("unique", table, rows * cols)?;
        Ok((0..rows)
            .map(|i| u32::from(i == 0 || !row_of(table, rows, cols, i).eq(row_of(table, rows, cols, i - 1))))
            .collect())
    }

    fn join(
        &self,
        a: &Vec<u32>,
        n: usize,
        b: &Vec<u32>,
        m: usize,
        cols: usize,
    ) -> Res<(Vec<u32>, Vec<u32>, usize)> {
        need("join", a, n * cols)?;
        need("join", b, m * cols)?;
        // The rows of `b` with each key, ascending.
        let mut by_key: BTreeMap<Vec<u32>, Vec<u32>> = BTreeMap::new();
        for j in 0..m {
            by_key.entry(row_of(b, m, cols, j).collect()).or_default().push(j as u32);
        }
        // What each row of `a` finds, counted before any pair is written.
        let found: Vec<&[u32]> = (0..n)
            .map(|i| by_key.get(&row_of(a, n, cols, i).collect::<Vec<u32>>()).map_or(&[][..], Vec::as_slice))
            .collect();
        let total: usize = found.iter().map(|rows| rows.len()).sum();
        if total as u64 >= u64::from(NONE) {
            return Err("join: the result does not fit in 32 bits".into());
        }
        let (mut left, mut right) = (Vec::with_capacity(total), Vec::with_capacity(total));
        for (i, rows) in found.into_iter().enumerate() {
            left.resize(left.len() + rows.len(), i as u32);
            right.extend_from_slice(rows);
        }
        Ok((left, right, total))
    }

    fn difference(&self, a: &Vec<u32>, n: usize, b: &Vec<u32>, m: usize, cols: usize) -> Res<Vec<u32>> {
        need("difference", a, n * cols)?;
        need("difference", b, m * cols)?;
        let known: std::collections::BTreeSet<Vec<u32>> =
            (0..m).map(|j| row_of(b, m, cols, j).collect()).collect();
        Ok((0..n).map(|i| u32::from(!known.contains(&row_of(a, n, cols, i).collect::<Vec<u32>>()))).collect())
    }

    fn filter(&self, table: &Vec<u32>, rows: usize, cols: usize, tests: &[u32]) -> Res<Vec<u32>> {
        need("filter", table, rows * cols)?;
        check_tests(tests, cols)?;
        Ok((0..rows).map(|i| u32::from(passes(table, rows, tests, i))).collect())
    }

    fn reduce(
        &self,
        table: &Vec<u32>,
        rows: usize,
        cols: usize,
        keys: usize,
        op: u32,
        value: usize,
    ) -> Res<(Vec<u32>, usize)> {
        need("reduce", table, rows * cols)?;
        check_reduce(cols, keys, op, value)?;
        let starts = group_starts(table, rows, keys);
        let groups = starts.len();
        let mut out = vec![0; (keys + 1) * groups];
        for (g, &start) in starts.iter().enumerate() {
            let end = starts.get(g + 1).copied().unwrap_or(rows);
            for j in 0..keys {
                out[j * groups + g] = table[j * rows + start];
            }
            let elements = (start..end).map(|i| table[value * rows + i]);
            out[keys * groups + g] = aggregate(op, end - start, elements)
                .ok_or("reduce: a count or a sum does not fit in 32 bits")?;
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
    ) -> Res<(Vec<u32>, Vec<u32>)> {
        need("arith", table, rows * cols)?;
        check_arith(cols, op, operands)?;
        let (mut results, mut flags) = (vec![0; rows], vec![0; rows]);
        for i in 0..rows {
            let (a, b) = (operand_of(table, rows, operands, 0, i), operand_of(table, rows, operands, 1, i));
            match arith_of(op, a, b) {
                Ok(Some(e)) => (results[i], flags[i]) = (e, 1),
                Ok(None) => {}
                Err(why) => return Err(why),
            }
        }
        Ok((results, flags))
    }

    fn product(&self, a: &Vec<u32>, b: &Vec<u32>, n: usize) -> Res<Vec<u32>> {
        let w = n.div_ceil(32);
        need("product", a, n * w)?;
        need("product", b, n * w)?;
        let mut out = vec![0; n * w];
        product_rows(a, b, n, 0, &mut out);
        Ok(out)
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{Cores, Host, Parallel};

    /// The devices of the host look at what the memory limit leaves before a table of many
    /// millions of rows, and not for a smaller one. (Nothing is counted in this process, so all
    /// of seven eighths of the limit is left.)
    #[test]
    fn a_large_table_is_made_only_if_the_memory_limit_leaves_room() {
        let cores = Cores::new();
        let host = Parallel(Host);
        assert_eq!((Cpu.room(), host.room(), cores.room()), (None, None, None));
        assert!(affordable(&Cpu, UNASKED + 1, 3, 1 << 40).is_ok());

        streamlog_memory::set_limit(Some(8 << 30));
        let room = Some(7 << 30);
        assert_eq!((Cpu.room(), host.room(), cores.room()), (room, room, room));
        assert!(affordable(&Cpu, UNASKED, 3, 1 << 40).is_ok());
        assert!(affordable(&Cpu, UNASKED + 1, 3, 27).is_ok());
        let why = affordable(&Cpu, UNASKED + 1, 3, 28).expect_err("7 GiB and a row");
        assert_eq!(
            why,
            "a table of 67108865 rows and 3 columns is too large for the device: a step with it may take 7168 MiB, and 7168 MiB are left"
        );
        assert!(affordable(&Cpu, usize::MAX, 3, usize::MAX).is_err());
        // What a dropped buffer had is there for the next one.
        drop(cores.upload(&vec![1; 1 << 20]));
        assert!(cores.room() >= room.map(|room: usize| room + (4 << 20)));
        streamlog_memory::set_limit(None);
        assert_eq!(cores.room(), None);
    }
}
