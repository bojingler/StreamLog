//! The primitives of a device, built from the kernels of [`crate::kernels`]: what Metal,
//! OpenCL and CUDA have in common.
//!
//! A GPU API contributes a [`Launcher`]: buffers, and the launch of a kernel over a grid.
//! [`Parallel`] turns a launcher into a [`Device`] with data-parallel reference
//! algorithms: prefix sums by doubling, sorting by a bitonic network over a permutation,
//! joins by binary search in the sorted relation followed by a scan and an expansion
//! step. Each returns exactly what the `cpu` device returns.
//!
//! [`Host`] is the launcher that runs the kernels in Rust on the calling thread.

use crate::device::{
    CODE, COLUMN, COUNT, Device, EQ, NONE, Res, TEST, check_arith, check_reduce, check_tests,
};
use crate::kernels::{self, Kernel};
use std::sync::RwLock;

/// What a GPU API provides.
pub trait Launcher: Send + Sync + 'static {
    type Buffer: Send + Sync + 'static;

    fn name(&self) -> &str;

    /// A buffer of `len` elements with unspecified contents. The length may be zero.
    fn alloc(&self, len: usize) -> Res<Self::Buffer>;

    fn upload(&self, data: &[u32]) -> Res<Self::Buffer>;

    /// The first `len` elements.
    fn download(&self, buffer: &Self::Buffer, len: usize) -> Res<Vec<u32>>;

    /// One element.
    fn peek(&self, buffer: &Self::Buffer, index: usize) -> Res<u32>;

    /// Runs the kernel for every index below `n` and waits for it. No buffer is both an
    /// input and an output.
    fn launch(
        &self,
        kernel: Kernel,
        n: usize,
        parameters: &[u32],
        inputs: &[&Self::Buffer],
        outputs: &[&Self::Buffer],
    ) -> Res<()>;
}

/// The device over a launcher.
#[derive(Clone, Debug, Default)]
pub struct Parallel<L>(pub L);

/// A length or an index as an element. Lengths on a device are below 2³².
fn element(what: &str, n: usize) -> Res<u32> {
    u32::try_from(n).ok().filter(|n| *n != NONE).ok_or_else(|| format!("{what}: {n} does not fit in 32 bits"))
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
        let n32 = element(kernel.name(), n)?;
        let mut p = Vec::with_capacity(parameters.len());
        for v in parameters {
            p.push(element(kernel.name(), *v)?);
        }
        debug_assert_eq!((inputs.len(), outputs.len()), kernel.buffers());
        debug_assert_eq!(p.len(), kernel.parameters());
        if n32 == 0 {
            return Ok(());
        }
        self.0.launch(kernel, n, &p, inputs, outputs)
    }
}

impl<L: Launcher> Device for Parallel<L> {
    type Buffer = L::Buffer;

    fn name(&self) -> &str {
        self.0.name()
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
        let out = self.0.alloc(total)?;
        let mut to = 0;
        for (buffer, start, len) in parts {
            element("assemble", start + len)?;
            self.launch(Kernel::Copy, *len, &[*len, *start, to], &[buffer], &[&out])?;
            to += len;
        }
        Ok(out)
    }

    fn matches(&self, store: &L::Buffer, plan: &L::Buffer, pairs: usize) -> Res<L::Buffer> {
        let flags = self.0.alloc(pairs)?;
        self.launch(Kernel::Match, pairs, &[pairs], &[store, plan], &[&flags])?;
        Ok(flags)
    }

    /// By doubling: after the round with distance `d`, element `i` holds the sum of the
    /// `2d` elements that end at `i`. The exclusive sums are the inclusive ones less the
    /// element itself.
    fn scan(&self, x: &L::Buffer, n: usize) -> Res<(L::Buffer, usize)> {
        if n == 0 {
            return Ok((self.0.alloc(0)?, 0));
        }
        let mut inclusive: Option<L::Buffer> = None;
        let mut d = 1;
        while d < n {
            let next = self.0.alloc(n)?;
            self.launch(Kernel::ScanStep, n, &[n, d], &[inclusive.as_ref().unwrap_or(x)], &[&next])?;
            inclusive = Some(next);
            d *= 2;
        }
        let inclusive = inclusive.as_ref().unwrap_or(x);
        let total = self.0.peek(inclusive, n - 1)? as usize;
        let exclusive = self.0.alloc(n)?;
        self.launch(Kernel::Minus, n, &[n], &[inclusive, x], &[&exclusive])?;
        Ok((exclusive, total))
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

    /// A bitonic network over a permutation that is padded to a power of two; the padding
    /// sorts behind every row, so the first `rows` entries are the result.
    fn sort(&self, table: &L::Buffer, rows: usize, cols: usize) -> Res<L::Buffer> {
        let size = rows.next_power_of_two();
        let mut order = self.0.alloc(if rows == 0 { 0 } else { size })?;
        if rows == 0 {
            return Ok(order);
        }
        self.launch(Kernel::Iota, size, &[size], &[], &[&order])?;
        if size == 1 {
            return Ok(order);
        }
        let mut next = self.0.alloc(size)?;
        let mut k = 2;
        while k <= size {
            let mut j = k / 2;
            while j > 0 {
                self.launch(Kernel::SortStep, size, &[rows, cols, size, k, j], &[table, &order], &[&next])?;
                std::mem::swap(&mut order, &mut next);
                j /= 2;
            }
            k *= 2;
        }
        Ok(order)
    }

    fn unique(&self, table: &L::Buffer, rows: usize, cols: usize) -> Res<L::Buffer> {
        let out = self.0.alloc(rows)?;
        self.launch(Kernel::Unique, rows, &[rows, cols], &[table], &[&out])?;
        Ok(out)
    }

    /// `b` is sorted; a binary search finds, for every row of `a`, the run of equal rows
    /// of `b`; the scan of the run lengths says where the pairs of each row start; and
    /// every pair finds its two rows by a binary search in those starts.
    fn join(
        &self,
        a: &L::Buffer,
        n: usize,
        b: &L::Buffer,
        m: usize,
        cols: usize,
    ) -> Res<(L::Buffer, L::Buffer, usize)> {
        if n == 0 || m == 0 {
            return Ok((self.0.alloc(0)?, self.0.alloc(0)?, 0));
        }
        let order = self.sort(b, m, cols)?;
        let (starts, counts) = (self.0.alloc(n)?, self.0.alloc(n)?);
        self.launch(Kernel::Bounds, n, &[n, m, cols], &[a, b, &order], &[&starts, &counts])?;
        // The number of pairs may exceed what a scan can count: it is added up here first.
        let pairs: u64 = self.0.download(&counts, n)?.iter().map(|c| u64::from(*c)).sum();
        if pairs >= u64::from(NONE) {
            return Err("join: the result does not fit in 32 bits".into());
        }
        let (offsets, total) = self.scan(&counts, n)?;
        let (left, right) = (self.0.alloc(total)?, self.0.alloc(total)?);
        self.launch(Kernel::Expand, total, &[total, n], &[&offsets, &starts, &order], &[&left, &right])?;
        Ok((left, right, total))
    }

    fn difference(&self, a: &L::Buffer, n: usize, b: &L::Buffer, m: usize, cols: usize) -> Res<L::Buffer> {
        let out = self.0.alloc(n)?;
        self.launch(Kernel::Difference, n, &[n, m, cols], &[a, b], &[&out])?;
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
        let w = n.div_ceil(32);
        let out = self.0.alloc(n * w)?;
        if w == 0 {
            return Ok(out);
        }
        self.launch(Kernel::Product, n * w, &[n, w], &[a, b], &[&out])?;
        Ok(out)
    }
}

/// The launcher that runs the kernels in Rust. A fresh buffer is filled with a value that
/// is no code, no flag and no index, so that a kernel which reads what was never written
/// does not go unnoticed; and the indices of a grid are visited from the last to the
/// first, so that no kernel can come to depend on the order.
#[derive(Clone, Copy, Debug, Default)]
pub struct Host;

const UNWRITTEN: u32 = 0xDEAD_BEEF;

impl Launcher for Host {
    type Buffer = RwLock<Vec<u32>>;

    fn name(&self) -> &str {
        "host"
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

    fn launch(
        &self,
        kernel: Kernel,
        n: usize,
        parameters: &[u32],
        inputs: &[&Self::Buffer],
        outputs: &[&Self::Buffer],
    ) -> Res<()> {
        for (i, out) in outputs.iter().enumerate() {
            let twice = inputs.iter().chain(&outputs[..i]).any(|other| std::ptr::eq(*other, *out));
            if twice {
                return Err(format!("{}: a buffer is read and written in one launch", kernel.name()));
            }
        }
        let abandoned = || format!("{}: a buffer was abandoned by a failed launch", kernel.name());
        let ins = inputs.iter().map(|b| b.read()).collect::<Result<Vec<_>, _>>().map_err(|_| abandoned())?;
        let mut outs =
            outputs.iter().map(|b| b.write()).collect::<Result<Vec<_>, _>>().map_err(|_| abandoned())?;
        let ins: Vec<&[u32]> = ins.iter().map(|g| g.as_slice()).collect();
        let mut outs: Vec<&mut [u32]> = outs.iter_mut().map(|g| g.as_mut_slice()).collect();
        for g in (0..n as u32).rev() {
            kernels::host(kernel, g, parameters, &ins, &mut outs);
        }
        Ok(())
    }
}
