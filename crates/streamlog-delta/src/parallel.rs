//! The primitives of a device, built from the kernels of [`crate::kernels`]: what Metal,
//! OpenCL and CUDA have in common.
//!
//! A GPU API contributes a [`Launcher`]: buffers, and the launch of a kernel over a grid.
//! [`Parallel`] turns a launcher into a [`Device`] with data-parallel reference
//! algorithms: prefix sums over the sums of blocks, a stable sort digit by digit that counts
//! per block, a merge whose blocks find their place by halving, joins by binary search in the
//! sorted relation followed by a scan and an expansion step. No index waits for another, and
//! none needs atomic operations. Each returns exactly what the `cpu` device returns.
//!
//! [`Host`] is the launcher that runs the kernels in Rust on the calling thread.

use crate::device::{
    CODE, COLUMN, COUNT, Device, EQ, Joined, NONE, Res, TEST, affordable, check_arith, check_reduce,
    check_tests,
};
use crate::kernels::{self, Kernel};
use std::sync::RwLock;

/// A kernel to be run for every index below `n`. No buffer is both an input and an output.
pub struct Launch<'a, B> {
    pub kernel: Kernel,
    pub n: usize,
    pub parameters: Vec<u32>,
    pub inputs: Vec<&'a B>,
    pub outputs: Vec<&'a B>,
}

/// What a GPU API provides.
pub trait Launcher: Send + Sync + 'static {
    type Buffer: Send + Sync + 'static;

    fn name(&self) -> &str;

    /// As [`Device::room`].
    fn room(&self) -> Option<usize> {
        None
    }

    /// A buffer of `len` elements with unspecified contents. The length may be zero.
    fn alloc(&self, len: usize) -> Res<Self::Buffer>;

    fn upload(&self, data: &[u32]) -> Res<Self::Buffer>;

    /// The first `len` elements.
    fn download(&self, buffer: &Self::Buffer, len: usize) -> Res<Vec<u32>>;

    /// One element.
    fn peek(&self, buffer: &Self::Buffer, index: usize) -> Res<u32>;

    /// Runs the launches in their order, after all that were run before, each reading what the ones
    /// before it wrote. An error of any of them is an error of the whole. A GPU only starts them: then it is
    /// [`finish`](Launcher::finish) that waits and has the error, and whoever uses the launcher calls it before anything
    /// is read ([`Queued`](crate::Queued) does). A buffer may be dropped before they are done.
    fn run(&self, launches: &[Launch<'_, Self::Buffer>]) -> Res<()>;

    /// Waits for everything that was run. `Err` if any of it failed since the last time: what the launches
    /// since then have written is nothing then.
    fn finish(&self) -> Res<()> {
        Ok(())
    }

    /// As [`Device::finished`].
    fn finished(&self, _buffer: &Self::Buffer) -> Res<()> {
        self.finish()
    }

    /// As [`Device::rest`].
    fn rest(&self) {}
}

/// The device over a launcher.
#[derive(Clone, Debug, Default)]
pub struct Parallel<L>(pub L);

/// A length or an index as an element. Lengths on a device are below 2³².
fn element(what: &str, n: usize) -> Res<u32> {
    u32::try_from(n).ok().filter(|n| *n != NONE).ok_or_else(|| format!("{what}: {n} does not fit in 32 bits"))
}

/// The elements of a block of the prefix sums, and of the merge.
const BLOCK: usize = 256;
/// The entries of a block of the sort.
const DEALT: usize = 512;
/// The bits of a digit of the sort, at most: the kernels have room for 32 counts.
const DIGIT: u32 = 5;

/// A buffer of a list of launches: one that is there before, or one of its own.
enum Place<'a, B> {
    Given(&'a B),
    Own(usize),
}

impl<B> Clone for Place<'_, B> {
    fn clone(&self) -> Self {
        *self
    }
}

impl<B> Copy for Place<'_, B> {}

type At<'a, L> = Place<'a, <L as Launcher>::Buffer>;

/// A kernel, its grid, its parameters, and the places of its inputs and outputs.
type Step<'a, B> = (Kernel, usize, Vec<u32>, Vec<Place<'a, B>>, Vec<Place<'a, B>>);

/// The launches of a primitive, collected and then run together: to start each of them by itself
/// costs more than most of them take.
struct Steps<'a, L: Launcher> {
    launcher: &'a L,
    own: Vec<Option<L::Buffer>>,
    steps: Vec<Step<'a, L::Buffer>>,
}

/// Room for the prefix sums of a number of elements: for the sums of its blocks, the sums of
/// blocks of those, and so on to one, and for what comes before each block on every level.
struct Room<'a, B> {
    levels: Vec<(Place<'a, B>, Place<'a, B>)>,
}

impl<'a, L: Launcher> Steps<'a, L> {
    fn on(launcher: &'a L) -> Self {
        Steps { launcher, own: Vec::new(), steps: Vec::new() }
    }

    fn keep(&mut self, buffer: L::Buffer) -> At<'a, L> {
        self.own.push(Some(buffer));
        Place::Own(self.own.len() - 1)
    }

    fn alloc(&mut self, len: usize) -> Res<At<'a, L>> {
        let buffer = self.launcher.alloc(len)?;
        Ok(self.keep(buffer))
    }

    fn launch(
        &mut self,
        kernel: Kernel,
        n: usize,
        parameters: &[usize],
        inputs: &[At<'a, L>],
        outputs: &[At<'a, L>],
    ) -> Res<()> {
        element(kernel.name(), n)?;
        let p = parameters.iter().map(|v| element(kernel.name(), *v)).collect::<Res<Vec<u32>>>()?;
        debug_assert_eq!((inputs.len(), outputs.len()), kernel.buffers());
        debug_assert_eq!(p.len(), kernel.parameters());
        if n > 0 {
            self.steps.push((kernel, n, p, inputs.to_vec(), outputs.to_vec()));
        }
        Ok(())
    }

    fn at<'b>(own: &'b [Option<L::Buffer>], place: Place<'b, L::Buffer>) -> Res<&'b L::Buffer> {
        match place {
            Place::Given(buffer) => Ok(buffer),
            Place::Own(i) => own[i].as_ref().ok_or_else(|| "a buffer was used after it was taken".into()),
        }
    }

    /// Runs what was collected since the last run.
    fn run(&mut self) -> Res<()> {
        let steps = std::mem::take(&mut self.steps);
        let mut launches = Vec::with_capacity(steps.len());
        for (kernel, n, parameters, inputs, outputs) in steps {
            let inputs = inputs.into_iter().map(|b| Self::at(&self.own, b)).collect::<Res<_>>()?;
            let outputs = outputs.into_iter().map(|b| Self::at(&self.own, b)).collect::<Res<_>>()?;
            launches.push(Launch { kernel, n, parameters, inputs, outputs });
        }
        if launches.is_empty() { Ok(()) } else { self.launcher.run(&launches) }
    }

    /// An element, after the launches collected so far.
    fn peek(&mut self, place: At<'a, L>, index: usize) -> Res<u32> {
        self.run()?;
        self.launcher.peek(Self::at(&self.own, place)?, index)
    }

    /// A buffer of its own, after the launches collected so far.
    fn take(&mut self, place: At<'a, L>) -> Res<L::Buffer> {
        self.run()?;
        match place {
            Place::Given(_) => Err("a buffer that was lent was taken".into()),
            Place::Own(i) => self.own[i].take().ok_or_else(|| "a buffer was taken twice".into()),
        }
    }

    fn room(&mut self, n: usize) -> Res<Room<'a, L::Buffer>> {
        let mut room = Room { levels: Vec::new() };
        let mut len = n;
        while len > 1 || room.levels.is_empty() {
            let starts = self.alloc(len)?;
            len = len.div_ceil(BLOCK);
            room.levels.push((self.alloc(len)?, starts));
        }
        Ok(room)
    }

    /// The exclusive prefix sums of `n` elements, one at least, and a buffer whose first element
    /// is their total, or 2³² − 1 if it is at least that: the sums of blocks, the sums of
    /// blocks of these, until one is left; then back, every block starting from what comes
    /// before it.
    fn prefix_sums(
        &mut self,
        x: At<'a, L>,
        n: usize,
        room: &Room<'a, L::Buffer>,
    ) -> Res<(At<'a, L>, At<'a, L>)> {
        // What is summed on each level, and how many elements it has.
        let mut levels = Vec::new();
        let (mut from, mut len) = (x, n);
        for (sums, _) in &room.levels {
            levels.push((from, len));
            self.launch(Kernel::Sums, len.div_ceil(BLOCK), &[len, BLOCK, 0, 0], &[from], &[*sums])?;
            (from, len) = (*sums, len.div_ceil(BLOCK));
            if len == 1 {
                break;
            }
        }
        // The last level has one block, before which nothing comes: what it is given for that is not read.
        let (total, mut before) = (from, from);
        for (k, ((from, len), (_, starts))) in levels.into_iter().zip(&room.levels).rev().enumerate() {
            let parameters = [len, BLOCK, usize::from(k > 0)];
            self.launch(Kernel::Prefix, len.div_ceil(BLOCK), &parameters, &[from, before], &[*starts])?;
            before = *starts;
        }
        Ok((before, total))
    }

    /// A buffer whose first element is the bitwise OR of the `n` elements, one at least, from
    /// `from` on.
    fn bits(&mut self, x: At<'a, L>, from: usize, n: usize) -> Res<At<'a, L>> {
        let (mut x, mut from, mut len) = (x, from, n);
        loop {
            let blocks = len.div_ceil(BLOCK);
            let out = self.alloc(blocks)?;
            self.launch(Kernel::Sums, blocks, &[len, BLOCK, from, 1], &[x], &[out])?;
            (x, from, len) = (out, 0, blocks);
            if len == 1 {
                return Ok(x);
            }
        }
    }

    /// The permutation that sorts a table, digit by digit from the last column to the first,
    /// each from its lowest bits to the highest that an element has; every pass keeps the
    /// order of equal digits. Codes are numbered from zero without gaps, so most columns
    /// need a few digits; how many is read back first.
    fn sort(&mut self, table: At<'a, L>, rows: usize, cols: usize) -> Res<At<'a, L>> {
        let (mut order, mut next) = (self.alloc(rows)?, self.alloc(rows)?);
        self.launch(Kernel::Iota, rows, &[rows], &[], &[order])?;
        if rows <= 1 {
            return Ok(order);
        }
        let all = (0..cols).map(|c| self.bits(table, c * rows, rows)).collect::<Res<Vec<_>>>()?;
        let bits = all.into_iter().map(|all| self.peek(all, 0)).collect::<Res<Vec<u32>>>()?;
        let blocks = rows.div_ceil(DEALT);
        let most = blocks << DIGIT;
        let (counts, room) = (self.alloc(most)?, self.room(most)?);
        for c in (0..cols).rev() {
            let bits = u32::BITS - bits[c].leading_zeros();
            // As few passes as the widest digits allow, of digits as even as can be.
            let passes = bits.div_ceil(DIGIT);
            let mut shift = 0;
            for pass in 0..passes {
                let width = (bits - shift).div_ceil(passes - pass);
                let parameters = [rows, DEALT, c * rows, shift as usize, 1 << width];
                self.launch(Kernel::Digits, blocks, &parameters, &[table, order], &[counts])?;
                let (starts, _) = self.prefix_sums(counts, blocks << width, &room)?;
                self.launch(Kernel::Deal, blocks, &parameters, &[table, order, starts], &[next])?;
                std::mem::swap(&mut order, &mut next);
                shift += width;
            }
        }
        Ok(order)
    }
}

impl<L: Launcher> Parallel<L> {
    fn launch(
        &self,
        kernel: Kernel,
        n: usize,
        parameters: &[usize],
        inputs: &[&L::Buffer],
        outputs: &[&L::Buffer],
    ) -> Res<()> {
        let mut steps = Steps::on(&self.0);
        let given = |buffers: &[_]| buffers.iter().map(|b| Place::Given(*b)).collect::<Vec<_>>();
        steps.launch(kernel, n, parameters, &given(inputs), &given(outputs))?;
        steps.run()
    }

    /// `b` is sorted, unless it ascends; a binary search finds, for every row of `a`, the run of equal rows
    /// of `b`; the scan of the run lengths says where the pairs of each row start; and
    /// every pair finds its two rows by a binary search in those starts. `None` if there are more than `most`.
    fn joined(
        &self,
        (a, n): (&L::Buffer, usize),
        (b, m): (&L::Buffer, usize),
        cols: usize,
        ascending: bool,
        most: usize,
    ) -> Res<Option<Joined<L::Buffer>>> {
        if n == 0 || m == 0 {
            return Ok(Some((self.0.alloc(0)?, self.0.alloc(0)?, 0)));
        }
        let mut steps = Steps::on(&self.0);
        let (a, b) = (Place::Given(a), Place::Given(b));
        // Of rows that ascend the kernels read no order, whatever they are given for it.
        let order = if ascending { b } else { steps.sort(b, m, cols)? };
        let (starts, counts) = (steps.alloc(n)?, steps.alloc(n)?);
        let ascending = usize::from(ascending);
        steps.launch(Kernel::Bounds, n, &[n, m, cols, ascending], &[a, b, order], &[starts, counts])?;
        let room = steps.room(n)?;
        let (offsets, total) = steps.prefix_sums(counts, n, &room)?;
        // `NONE` is a number beyond 32 bits.
        let total = steps.peek(total, 0)? as usize;
        if total > most {
            return Ok(None);
        }
        if total == NONE as usize {
            return Err("join: the result does not fit in 32 bits".into());
        }
        affordable(self, total, 2, 2)?;
        let (left, right) = (steps.alloc(total)?, steps.alloc(total)?);
        let parameters = [total, n, ascending];
        steps.launch(Kernel::Expand, total, &parameters, &[offsets, starts, order], &[left, right])?;
        Ok(Some((steps.take(left)?, steps.take(right)?, total)))
    }
}

impl<L: Launcher> Device for Parallel<L> {
    type Buffer = L::Buffer;

    fn name(&self) -> &str {
        self.0.name()
    }

    fn room(&self) -> Option<usize> {
        self.0.room()
    }

    fn upload(&self, data: &[u32]) -> Res<L::Buffer> {
        element("upload", data.len())?;
        self.0.upload(data)
    }

    fn download(&self, buffer: &L::Buffer, len: usize) -> Res<Vec<u32>> {
        self.0.download(buffer, len)
    }

    fn assemble(&self, parts: &[(&L::Buffer, usize, usize)]) -> Res<L::Buffer> {
        let total = parts.iter().map(|p| p.2).sum();
        element("assemble", total)?;
        let mut steps = Steps::on(&self.0);
        let out = steps.alloc(total)?;
        let mut to = 0;
        for (buffer, start, len) in parts {
            element("assemble", start + len)?;
            steps.launch(Kernel::Copy, *len, &[*len, *start, to], &[Place::Given(*buffer)], &[out])?;
            to += len;
        }
        steps.take(out)
    }

    fn matches(&self, store: &L::Buffer, plan: &L::Buffer, pairs: usize) -> Res<L::Buffer> {
        let flags = self.0.alloc(pairs)?;
        self.launch(Kernel::Match, pairs, &[pairs], &[store, plan], &[&flags])?;
        Ok(flags)
    }

    fn scan(&self, x: &L::Buffer, n: usize) -> Res<(L::Buffer, usize)> {
        if n == 0 {
            return Ok((self.0.alloc(0)?, 0));
        }
        let mut steps = Steps::on(&self.0);
        let room = steps.room(n)?;
        let (sums, total) = steps.prefix_sums(Place::Given(x), n, &room)?;
        let total = steps.peek(total, 0)?;
        if total == NONE {
            return Err("scan: the total does not fit in 32 bits".into());
        }
        Ok((steps.take(sums)?, total as usize))
    }

    fn compact(&self, flags: &L::Buffer, positions: &L::Buffer, n: usize, total: usize) -> Res<L::Buffer> {
        let out = self.0.alloc(total)?;
        if total > 0 {
            self.launch(Kernel::Compact, n, &[n], &[flags, positions], &[&out])?;
        }
        Ok(out)
    }

    fn project(
        &self,
        store: &L::Buffer,
        plan: &L::Buffer,
        pairs: &L::Buffer,
        found: usize,
        width: usize,
    ) -> Res<L::Buffer> {
        let size = (1 + width) * found;
        let out = self.0.alloc(size)?;
        self.launch(Kernel::Project, size, &[found, width], &[store, plan, pairs], &[&out])?;
        Ok(out)
    }

    fn gather(
        &self,
        table: &L::Buffer,
        rows: usize,
        cols: usize,
        index: &L::Buffer,
        m: usize,
    ) -> Res<L::Buffer> {
        let out = self.0.alloc(cols * m)?;
        self.launch(Kernel::Gather, cols * m, &[rows, cols, m], &[table, index], &[&out])?;
        Ok(out)
    }

    fn sort(&self, table: &L::Buffer, rows: usize, cols: usize) -> Res<L::Buffer> {
        let mut steps = Steps::on(&self.0);
        let order = steps.sort(Place::Given(table), rows, cols)?;
        steps.take(order)
    }

    fn unique(&self, table: &L::Buffer, rows: usize, cols: usize) -> Res<L::Buffer> {
        let out = self.0.alloc(rows)?;
        self.launch(Kernel::Unique, rows, &[rows, cols], &[table], &[&out])?;
        Ok(out)
    }

    fn join(
        &self,
        a: &L::Buffer,
        n: usize,
        b: &L::Buffer,
        m: usize,
        cols: usize,
    ) -> Res<(L::Buffer, L::Buffer, usize)> {
        Ok(self.joined((a, n), (b, m), cols, false, usize::MAX)?.expect("no limit"))
    }

    fn join_ascending(
        &self,
        a: &L::Buffer,
        n: usize,
        b: &L::Buffer,
        m: usize,
        cols: usize,
    ) -> Res<(L::Buffer, L::Buffer, usize)> {
        Ok(self.joined((a, n), (b, m), cols, true, usize::MAX)?.expect("no limit"))
    }

    fn join_most(
        &self,
        a: (&L::Buffer, usize),
        b: (&L::Buffer, usize),
        cols: usize,
        ascending: bool,
        most: usize,
    ) -> Res<Option<Joined<L::Buffer>>> {
        self.joined(a, b, cols, ascending, most)
    }

    fn difference(&self, a: &L::Buffer, n: usize, b: &L::Buffer, m: usize, cols: usize) -> Res<L::Buffer> {
        let out = self.0.alloc(n)?;
        // Every row counts: there are no flags to read.
        self.launch(Kernel::Difference, n, &[n, m, cols, 0], &[a, b, a], &[&out])?;
        Ok(out)
    }

    /// The flags of `unique`, then those of `difference` for one table after the other, which looks for no
    /// row that is out already; what is left is counted once.
    fn fresh(
        &self,
        table: &L::Buffer,
        rows: usize,
        cols: usize,
        held: &[(&L::Buffer, usize)],
    ) -> Res<Option<(L::Buffer, usize)>> {
        if rows == 0 {
            return Ok(None);
        }
        let mut steps = Steps::on(&self.0);
        let table = Place::Given(table);
        let mut flags = steps.alloc(rows)?;
        steps.launch(Kernel::Unique, rows, &[rows, cols], &[table], &[flags])?;
        for (b, m) in held.iter().filter(|(_, m)| *m > 0) {
            let left = steps.alloc(rows)?;
            let parameters = [rows, *m, cols, 1];
            steps.launch(
                Kernel::Difference,
                rows,
                &parameters,
                &[table, Place::Given(*b), flags],
                &[left],
            )?;
            flags = left;
        }
        let room = steps.room(rows)?;
        let (positions, total) = steps.prefix_sums(flags, rows, &room)?;
        let found = steps.peek(total, 0)? as usize;
        if found == rows {
            return Ok(None);
        }
        affordable(self, found, cols, cols + 1)?;
        let (index, out) = (steps.alloc(found)?, steps.alloc(cols * found)?);
        if found > 0 {
            steps.launch(Kernel::Compact, rows, &[rows], &[flags, positions], &[index])?;
            steps.launch(Kernel::Gather, cols * found, &[rows, cols, found], &[table, index], &[out])?;
        }
        Ok(Some((steps.take(out)?, found)))
    }

    fn merge(&self, a: &L::Buffer, n: usize, b: &L::Buffer, m: usize, cols: usize) -> Res<L::Buffer> {
        let out = self.0.alloc(cols * (n + m))?;
        self.launch(Kernel::Merge, (n + m).div_ceil(BLOCK), &[n, m, cols, BLOCK], &[a, b], &[&out])?;
        Ok(out)
    }

    fn filter(&self, table: &L::Buffer, rows: usize, cols: usize, tests: &[u32]) -> Res<L::Buffer> {
        check_tests(tests, cols)?;
        let out = self.0.alloc(rows)?;
        if rows == 0 {
            return Ok(out);
        }
        // The kernel needs a buffer even for no tests; then it flags every row.
        let list = self.0.upload(if tests.is_empty() { &[0] } else { tests })?;
        self.launch(Kernel::Filter, rows, &[rows, tests.len() / TEST], &[table, &list], &[&out])?;
        Ok(out)
    }

    /// The groups are the rows that `unique` flags on the key columns, found by a scan and a
    /// compaction; then one index per group reads its rows.
    fn reduce(
        &self,
        table: &L::Buffer,
        rows: usize,
        cols: usize,
        keys: usize,
        op: u32,
        value: usize,
    ) -> Res<(L::Buffer, usize)> {
        check_reduce(cols, keys, op, value)?;
        let flags = self.unique(table, rows, keys)?;
        let (positions, groups) = self.scan(&flags, rows)?;
        let starts = self.compact(&flags, &positions, rows, groups)?;
        let size = (keys + 1).checked_mul(groups).ok_or("reduce: the result does not fit")?;
        element("reduce", size)?;
        let (out, over) = (self.0.alloc(size)?, self.0.alloc(groups)?);
        let value = if op == COUNT { 0 } else { value };
        self.launch(
            Kernel::Reduce,
            groups,
            &[rows, keys, op as usize, value, groups],
            &[table, &starts],
            &[&out, &over],
        )?;
        let (_, bad) = self.scan(&over, groups)?;
        if bad > 0 {
            return Err("reduce: a count or a sum does not fit in 32 bits".into());
        }
        Ok((out, groups))
    }

    /// One index per row; the rows that overflow are counted by `filter` and `scan`, and
    /// the flags of the others are those of `filter` too.
    fn arith(
        &self,
        table: &L::Buffer,
        rows: usize,
        cols: usize,
        op: u32,
        operands: &[u32],
    ) -> Res<(L::Buffer, L::Buffer)> {
        check_arith(cols, op, operands)?;
        let (out, flags) = (self.0.alloc(rows)?, self.0.alloc(rows)?);
        if rows == 0 {
            return Ok((out, flags));
        }
        let o = operands.iter().map(|v| *v as usize);
        let parameters: Vec<usize> = [rows, op as usize].into_iter().chain(o).collect();
        self.launch(Kernel::Arith, rows, &parameters, &[table], &[&out, &flags])?;
        let over = self.filter(&flags, rows, 1, &[EQ, COLUMN, 0, CODE, 2])?;
        let (_, overflows) = self.scan(&over, rows)?;
        if overflows > 0 {
            return Err("arith: a result does not fit in 32 bits".into());
        }
        let kept = self.filter(&flags, rows, 1, &[EQ, COLUMN, 0, CODE, 1])?;
        Ok((out, kept))
    }

    /// One index per element of the result (`sl_product`).
    fn product(&self, a: &L::Buffer, b: &L::Buffer, n: usize) -> Res<L::Buffer> {
        self.product_of_rows(a, n, b, n)
    }

    /// An element of the result takes the bits of its own row of `a`, so the grid has as many rows.
    fn product_of_rows(&self, a: &L::Buffer, rows: usize, b: &L::Buffer, n: usize) -> Res<L::Buffer> {
        let w = n.div_ceil(32);
        if rows > n {
            return Err(format!("product: {rows} rows of a matrix that has {n}"));
        }
        let out = self.0.alloc(rows * w)?;
        if rows * w > 0 {
            self.launch(Kernel::Product, rows * w, &[n, w, rows], &[a, b], &[&out])?;
        }
        Ok(out)
    }

    fn finished(&self, buffer: &L::Buffer) -> Res<()> {
        self.0.finished(buffer)
    }

    fn rest(&self) {
        self.0.rest();
    }
}

/// The launcher that runs the kernels in Rust. A fresh buffer is filled with a value that
/// is no code, no flag and no index, so that a kernel which reads what was never written
/// does not go unnoticed; and the indices of a grid are visited from the last to the
/// first, so that no kernel can come to depend on the order. A GPU may run a kernel in whole blocks,
/// so there are indices above the grid here as well: every kernel must do nothing for them.
#[derive(Clone, Copy, Debug, Default)]
pub struct Host;

const UNWRITTEN: u32 = 0xDEAD_BEEF;

/// The indices that [`Host`] runs together, as a GPU does.
const RUN_TOGETHER: usize = 64;

impl Launcher for Host {
    type Buffer = RwLock<Vec<u32>>;

    fn name(&self) -> &str {
        "host"
    }

    fn room(&self) -> Option<usize> {
        streamlog_memory::room()
    }

    fn alloc(&self, len: usize) -> Res<Self::Buffer> {
        Ok(RwLock::new(vec![UNWRITTEN; len]))
    }

    fn upload(&self, data: &[u32]) -> Res<Self::Buffer> {
        Ok(RwLock::new(data.to_vec()))
    }

    fn download(&self, buffer: &Self::Buffer, len: usize) -> Res<Vec<u32>> {
        let data = buffer.read().map_err(|_| "a buffer was abandoned by a failed launch")?;
        data.get(..len)
            .map(<[u32]>::to_vec)
            .ok_or_else(|| format!("download: {len} of {} elements", data.len()))
    }

    fn peek(&self, buffer: &Self::Buffer, index: usize) -> Res<u32> {
        let data = buffer.read().map_err(|_| "a buffer was abandoned by a failed launch")?;
        data.get(index).copied().ok_or_else(|| format!("peek: element {index} of {}", data.len()))
    }

    fn run(&self, launches: &[Launch<'_, Self::Buffer>]) -> Res<()> {
        for Launch { kernel, n, parameters, inputs, outputs } in launches {
            for (i, out) in outputs.iter().enumerate() {
                let twice = inputs.iter().chain(&outputs[..i]).any(|other| std::ptr::eq(*other, *out));
                if twice {
                    return Err(format!("{}: a buffer is read and written in one launch", kernel.name()));
                }
            }
            let abandoned = || format!("{}: a buffer was abandoned by a failed launch", kernel.name());
            let ins =
                inputs.iter().map(|b| b.read()).collect::<Result<Vec<_>, _>>().map_err(|_| abandoned())?;
            let mut outs =
                outputs.iter().map(|b| b.write()).collect::<Result<Vec<_>, _>>().map_err(|_| abandoned())?;
            let ins: Vec<&[u32]> = ins.iter().map(|g| g.as_slice()).collect();
            let mut outs: Vec<&mut [u32]> = outs.iter_mut().map(|g| g.as_mut_slice()).collect();
            for g in (0..(n + 1).next_multiple_of(RUN_TOGETHER) as u32).rev() {
                kernels::host(*kernel, g, parameters, &ins, &mut outs);
            }
        }
        Ok(())
    }
}
