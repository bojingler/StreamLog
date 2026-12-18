//! The kernels that every GPU device runs (`docs/device-abi.md`, *Kernels*).
//!
//! A kernel is run once for every index `g` of a grid. It reads a short array of
//! parameters and some buffers and writes one or two buffers; every element it writes is
//! written by one index only, so the result does not depend on the order of the indices.
//!
//! There is one source for all devices, [`SOURCE`], in a restricted C dialect: functions
//! over arrays of unsigned 32-bit integers with loops and conditionals, no pointers other
//! than the buffers passed in, no recursion, no floating point and no library calls. A
//! short prelude per API ([`METAL`], [`OPENCL`], [`CUDA`]) supplies the qualifiers and the
//! index of the current element.
//!
//! [`host`] is the same kernels in Rust, one for one. It lets the algorithms that are
//! built from the kernels be tested on any machine; a GPU device runs the C text, and the
//! conformance tests of the device compare both with the `cpu` device.

/// A kernel. The buffers of a launch are bound in this order: the parameters, the inputs,
/// the outputs.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Kernel {
    /// Parameters `[pairs]`; inputs store, plan; output the flags.
    Match,
    /// One round of the prefix sums. Parameters `[n, d]`; input `x`; output
    /// `xᵢ + xᵢ₋d`, or `xᵢ` for `i < d`.
    ScanStep,
    /// Parameters `[n]`; inputs `a`, `b`; output `aᵢ − bᵢ`.
    Minus,
    /// Parameters `[n]`; inputs flags, positions; output: `i` at `positions[i]` for every
    /// set flag.
    Compact,
    /// Parameters `[found, width]`; inputs store, plan, pairs; output a table of
    /// `1 + width` columns. The grid is the elements of the table.
    Project,
    /// Parameters `[rows, cols, m]`; inputs table, index; output a table of `m` rows. The
    /// grid is the elements of the output.
    Gather,
    /// Parameters `[n]`; output `i` at `i`.
    Iota,
    /// One round of the sorting network over a permutation of `size` entries, a power of
    /// two. Parameters `[n, cols, size, k, j]`; inputs table, permutation; output the
    /// permutation after the round.
    SortStep,
    /// Parameters `[rows, cols]`; input table; output the flags of first rows.
    Unique,
    /// For every row of `a`, where the equal rows of `b` start in the sorted order of `b`,
    /// and how many there are. Parameters `[n, m, cols]`; inputs `a`, `b`, the permutation
    /// that sorts `b`; outputs the starts, the counts.
    Bounds,
    /// Parameters `[total, n]`; inputs the scan of the counts, the starts, the permutation
    /// of `b`; outputs the row of `a` and the row of `b` of every pair.
    Expand,
    /// Parameters `[n, m, cols]`; inputs `a`, `b`; output: 1 if the row of `a` is no row
    /// of `b`.
    Difference,
    /// Parameters `[n, from, to]`; input `src`; output: `src[from + i]` at `to + i`. The
    /// other elements of the output are left as they are.
    Copy,
    /// Parameters `[rows, count]`; inputs table, tests; output: 1 if the row passes every
    /// test (`Device::filter`).
    Filter,
    /// One index per group (`Device::reduce`). Parameters `[rows, keys, op, value,
    /// groups]`; inputs table, the first row of every group; outputs the table of the
    /// groups (`keys + 1` columns), and per group 1 if its count or sum is no number of 32
    /// bits.
    Reduce,
    /// Parameters `[rows, op, kind, value, kind, value]`; input table; outputs the
    /// result of every row, and its flag: 1 for a result, 0 for a division by zero, 2 for
    /// a result that is no number of 32 bits (`Device::arith`).
    Arith,
    /// One index per element of the result (`Device::product`). Parameters `[n, w]`;
    /// inputs the bit matrices `a` and `b`; output their Boolean product.
    Product,
}

impl Kernel {
    pub const ALL: [Kernel; 17] = [
        Kernel::Match,
        Kernel::ScanStep,
        Kernel::Minus,
        Kernel::Compact,
        Kernel::Project,
        Kernel::Gather,
        Kernel::Iota,
        Kernel::SortStep,
        Kernel::Unique,
        Kernel::Bounds,
        Kernel::Expand,
        Kernel::Difference,
        Kernel::Copy,
        Kernel::Filter,
        Kernel::Reduce,
        Kernel::Arith,
        Kernel::Product,
    ];

    /// The name of the kernel in [`SOURCE`].
    pub fn name(self) -> &'static str {
        match self {
            Kernel::Match => "sl_match",
            Kernel::ScanStep => "sl_scan_step",
            Kernel::Minus => "sl_minus",
            Kernel::Compact => "sl_compact",
            Kernel::Project => "sl_project",
            Kernel::Gather => "sl_gather",
            Kernel::Iota => "sl_iota",
            Kernel::SortStep => "sl_sort_step",
            Kernel::Unique => "sl_unique",
            Kernel::Bounds => "sl_bounds",
            Kernel::Expand => "sl_expand",
            Kernel::Difference => "sl_difference",
            Kernel::Copy => "sl_copy",
            Kernel::Filter => "sl_filter",
            Kernel::Reduce => "sl_reduce",
            Kernel::Arith => "sl_arith",
            Kernel::Product => "sl_product",
        }
    }

    /// The number of inputs and of outputs, after the parameters.
    pub fn buffers(self) -> (usize, usize) {
        match self {
            Kernel::Match => (2, 1),
            Kernel::ScanStep => (1, 1),
            Kernel::Minus => (2, 1),
            Kernel::Compact => (2, 1),
            Kernel::Project => (3, 1),
            Kernel::Gather => (2, 1),
            Kernel::Iota => (0, 1),
            Kernel::SortStep => (2, 1),
            Kernel::Unique => (1, 1),
            Kernel::Bounds => (3, 2),
            Kernel::Expand => (3, 2),
            Kernel::Difference => (2, 1),
            Kernel::Copy => (1, 1),
            Kernel::Filter => (2, 1),
            Kernel::Reduce => (2, 2),
            Kernel::Arith => (1, 2),
            Kernel::Product => (2, 1),
        }
    }

    /// The number of parameters.
    pub fn parameters(self) -> usize {
        match self {
            Kernel::Match | Kernel::Minus | Kernel::Compact | Kernel::Iota => 1,
            Kernel::ScanStep
            | Kernel::Project
            | Kernel::Unique
            | Kernel::Expand
            | Kernel::Filter
            | Kernel::Product => 2,
            Kernel::Gather | Kernel::Bounds | Kernel::Difference | Kernel::Copy => 3,
            Kernel::SortStep | Kernel::Reduce => 5,
            Kernel::Arith => 6,
        }
    }
}

/// The prelude for the Metal Shading Language.
pub const METAL: &str = r"#include <metal_stdlib>
using namespace metal;
typedef uint u32;
typedef long i64;
#define FN static inline
#define RO const device u32*
#define RO_ARG(i, name) const device u32* name [[buffer(i)]]
#define RW_ARG(i, name) device u32* name [[buffer(i)]]
#define KERNEL(name) kernel void name(
#define END_ARGS , uint sl_gid [[thread_position_in_grid]])
#define GID sl_gid
";

/// The prelude for OpenCL C.
pub const OPENCL: &str = r"typedef uint u32;
typedef long i64;
#define FN static inline
#define RO __global const u32*
#define RO_ARG(i, name) __global const u32* name
#define RW_ARG(i, name) __global u32* name
#define KERNEL(name) __kernel void name(
#define END_ARGS )
#define GID ((u32)get_global_id(0))
";

/// The prelude for CUDA C++.
pub const CUDA: &str = r#"typedef unsigned int u32;
typedef long long i64;
#define FN __device__ static inline
#define RO const u32*
#define RO_ARG(i, name) const u32* name
#define RW_ARG(i, name) u32* name
#define KERNEL(name) extern "C" __global__ void name(
#define END_ARGS )
#define GID (blockIdx.x * blockDim.x + threadIdx.x)
"#;

/// The kernels, for all devices.
pub const SOURCE: &str = r"
/* The request to which a pair of the plan belongs: the last one that starts at or
   before the pair. The head of request r is at 1 + 7 r. */
FN u32 sl_request_of(RO plan, u32 pair)
{
    u32 low = 0;
    u32 high = plan[0];
    while (high - low > 1) {
        u32 mid = low + (high - low) / 2;
        if (plan[1 + 7 * mid] <= pair) { low = mid; } else { high = mid; }
    }
    return low;
}

/* Row p of the table a (ra rows) against row q of the table b (rb rows), over cols
   columns: 0 if it is smaller, 1 if they are equal, 2 if it is greater. */
FN u32 sl_compare(RO a, u32 ra, u32 p, RO b, u32 rb, u32 q, u32 cols)
{
    for (u32 j = 0; j < cols; j++) {
        u32 x = a[j * ra + p];
        u32 y = b[j * rb + q];
        if (x < y) { return 0; }
        if (x > y) { return 2; }
    }
    return 1;
}

/* Whether entry p of a permutation comes before entry q in the sorted order of the
   table. An entry at or above n is padding and comes after every row. Equal rows come
   in the order of their numbers, so the order is total and the sort keeps the order of
   equal rows. */
FN u32 sl_before(RO table, u32 n, u32 cols, u32 p, u32 q)
{
    if (p >= n || q >= n) { return p < q ? 1 : 0; }
    u32 c = sl_compare(table, n, p, table, n, q, cols);
    if (c != 1) { return c == 0 ? 1 : 0; }
    return p < q ? 1 : 0;
}

KERNEL(sl_match) RO_ARG(0, P), RO_ARG(1, store), RO_ARG(2, plan), RW_ARG(3, dst) END_ARGS
{
    u32 g = GID;
    if (g >= P[0]) { return; }
    u32 h = 1 + 7 * sl_request_of(plan, g);
    u32 row = plan[h + 1] + (g - plan[h]);
    u32 pattern = plan[h + 3];
    u32 arity = plan[h + 4];
    u32 fits = 1;
    for (u32 j = 0; j < arity; j++) {
        u32 here = store[plan[pattern + 3 * j] + row];
        u32 kind = plan[pattern + 3 * j + 1];
        u32 value = plan[pattern + 3 * j + 2];
        if (kind == 1 && here != value) { fits = 0; }
        if (kind == 2 && here != store[value + row]) { fits = 0; }
    }
    dst[g] = fits;
}

KERNEL(sl_scan_step) RO_ARG(0, P), RO_ARG(1, src), RW_ARG(2, dst) END_ARGS
{
    u32 g = GID;
    if (g >= P[0]) { return; }
    u32 d = P[1];
    u32 v = src[g];
    if (g >= d) { v = v + src[g - d]; }
    dst[g] = v;
}

KERNEL(sl_minus) RO_ARG(0, P), RO_ARG(1, a), RO_ARG(2, b), RW_ARG(3, dst) END_ARGS
{
    u32 g = GID;
    if (g >= P[0]) { return; }
    dst[g] = a[g] - b[g];
}

KERNEL(sl_compact) RO_ARG(0, P), RO_ARG(1, flags), RO_ARG(2, positions), RW_ARG(3, dst) END_ARGS
{
    u32 g = GID;
    if (g >= P[0]) { return; }
    if (flags[g] != 0) { dst[positions[g]] = g; }
}

KERNEL(sl_project) RO_ARG(0, P), RO_ARG(1, store), RO_ARG(2, plan), RO_ARG(3, pairs), RW_ARG(4, dst) END_ARGS
{
    u32 g = GID;
    u32 found = P[0];
    u32 width = P[1];
    if (g >= found * (1 + width)) { return; }
    u32 w = g / found;
    u32 pair = pairs[g % found];
    u32 r = sl_request_of(plan, pair);
    u32 h = 1 + 7 * r;
    u32 v = 0;
    if (w == 0) {
        v = r;
    } else if (w - 1 < plan[h + 6]) {
        u32 row = plan[h + 1] + (pair - plan[h]);
        v = store[plan[plan[h + 5] + (w - 1)] + row];
    }
    dst[g] = v;
}

KERNEL(sl_gather) RO_ARG(0, P), RO_ARG(1, table), RO_ARG(2, idx), RW_ARG(3, dst) END_ARGS
{
    u32 g = GID;
    u32 rows = P[0];
    u32 m = P[2];
    if (g >= P[1] * m) { return; }
    u32 i = idx[g % m];
    u32 v = 0xFFFFFFFFu;
    if (i < rows) { v = table[(g / m) * rows + i]; }
    dst[g] = v;
}

KERNEL(sl_iota) RO_ARG(0, P), RW_ARG(1, dst) END_ARGS
{
    u32 g = GID;
    if (g >= P[0]) { return; }
    dst[g] = g;
}

/* One round of the bitonic network: the element at g and its partner at g ^ j are put
   in order, ascending in the blocks where bit k of the lower index is clear and
   descending in the others. */
KERNEL(sl_sort_step) RO_ARG(0, P), RO_ARG(1, table), RO_ARG(2, src), RW_ARG(3, dst) END_ARGS
{
    u32 g = GID;
    if (g >= P[2]) { return; }
    u32 partner = g ^ P[4];
    u32 x = src[g];
    u32 y = src[partner];
    u32 lower = g < partner ? 1 : 0;
    u32 ascending = ((lower == 1 ? g : partner) & P[3]) == 0 ? 1 : 0;
    u32 first = sl_before(table, P[0], P[1], x, y) == 1 ? x : y;
    u32 second = first == x ? y : x;
    dst[g] = lower == ascending ? first : second;
}

KERNEL(sl_unique) RO_ARG(0, P), RO_ARG(1, table), RW_ARG(2, dst) END_ARGS
{
    u32 g = GID;
    u32 rows = P[0];
    if (g >= rows) { return; }
    u32 flag = 1;
    if (g > 0 && sl_compare(table, rows, g, table, rows, g - 1, P[1]) == 1) { flag = 0; }
    dst[g] = flag;
}

/* filter: one flag per row, 1 if the row passes every test. P[0] rows, P[1] the number of
   tests. A test is five elements: the operation (0 <, 1 <=, 2 ==, 3 !=), then per operand
   a kind (0: the column of that number, 1: the code itself) and a value. */
KERNEL(sl_filter) RO_ARG(0, P), RO_ARG(1, table), RO_ARG(2, tests), RW_ARG(3, dst) END_ARGS
{
    u32 g = GID;
    u32 rows = P[0];
    if (g >= rows) { return; }
    u32 flag = 1;
    for (u32 k = 0; k < P[1]; k++) {
        u32 t = 5 * k;
        u32 a = tests[t + 1] == 0 ? table[tests[t + 2] * rows + g] : tests[t + 2];
        u32 b = tests[t + 3] == 0 ? table[tests[t + 4] * rows + g] : tests[t + 4];
        u32 op = tests[t];
        if (op == 0 && !(a < b)) { flag = 0; }
        if (op == 1 && !(a <= b)) { flag = 0; }
        if (op == 2 && a != b) { flag = 0; }
        if (op == 3 && a == b) { flag = 0; }
    }
    dst[g] = flag;
}

/* reduce: one index per group. The parameters are the rows, the keys, the aggregate (0
   the count, 1 the sum, 2 the least, 3 the greatest element), the value column and the
   number of groups. starts holds the first row of every group. The key columns and the aggregate of the
   group go to dst, a table of P[1] + 1 columns; over gets 1 if a count or a sum is no
   number from -2^31 to 2^31 - 2, whose element is the number plus 2^31. */
KERNEL(sl_reduce) RO_ARG(0, P), RO_ARG(1, table), RO_ARG(2, starts), RW_ARG(3, dst), RW_ARG(4, over) END_ARGS
{
    u32 g = GID;
    u32 rows = P[0];
    u32 keys = P[1];
    u32 op = P[2];
    u32 groups = P[4];
    if (g >= groups) { return; }
    u32 start = starts[g];
    u32 end = g + 1 < groups ? starts[g + 1] : rows;
    for (u32 j = 0; j < keys; j++) {
        dst[j * groups + g] = table[j * rows + start];
    }
    u32 at = P[3] * rows;
    u32 result = 0;
    u32 bad = 0;
    if (op == 0) {
        u32 count = end - start;
        if (count > 2147483646u) { bad = 1; } else { result = count + 2147483648u; }
    } else if (op == 1) {
        i64 zero = (i64)2147483648u;
        i64 sum = 0;
        for (u32 i = start; i < end; i++) {
            sum += (i64)table[at + i] - zero;
        }
        if (sum < -zero || sum > zero - 2) { bad = 1; } else { result = (u32)(sum + zero); }
    } else {
        result = table[at + start];
        for (u32 i = start + 1; i < end; i++) {
            u32 x = table[at + i];
            if (op == 2 && x < result) { result = x; }
            if (op == 3 && x > result) { result = x; }
        }
    }
    dst[keys * groups + g] = result;
    over[g] = bad;
}

/* arith: one index per row. The parameters are the rows, the operation (0 +, 1 -, 2 *,
   3 the quotient and 4 the remainder of a division rounded towards negative infinity),
   and two operands, each a kind (0: the column of that number, 1: the element itself) and
   a value. The operands and the result are numbers, elements minus 2^31. flags gets 1
   for a result, 0 for a division by zero, 2 for a result outside -2^31 .. 2^31 - 2. */
FN i64 sl_operand(RO table, u32 rows, u32 kind, u32 value, u32 g)
{
    u32 element = kind == 0 ? table[value * rows + g] : value;
    return (i64)element - (i64)2147483648u;
}

KERNEL(sl_arith) RO_ARG(0, P), RO_ARG(1, table), RW_ARG(2, dst), RW_ARG(3, flags) END_ARGS
{
    u32 g = GID;
    u32 rows = P[0];
    if (g >= rows) { return; }
    u32 op = P[1];
    i64 a = sl_operand(table, rows, P[2], P[3], g);
    i64 b = sl_operand(table, rows, P[4], P[5], g);
    i64 n = 0;
    u32 flag = 1;
    if (op == 0) { n = a + b; }
    if (op == 1) { n = a - b; }
    if (op == 2) { n = a * b; }
    if (op >= 3) {
        if (b == 0) {
            flag = 0;
        } else {
            i64 q = a / b;
            i64 r = a % b;
            if (r != 0 && ((r < 0) != (b < 0))) { q = q - 1; r = r + b; }
            n = op == 3 ? q : r;
        }
    }
    i64 zero = (i64)2147483648u;
    if (flag == 1 && (n < -zero || n > zero - 2)) { flag = 2; }
    dst[g] = flag == 1 ? (u32)(n + zero) : 0;
    flags[g] = flag;
}

/* product: one index per element of the result, n rows of w = ceil(n / 32) elements. The
   parameters are n and w. Element j of row i is the OR of element j of every row k of b
   whose bit k is set in row i of a; the bits of the last element at n or beyond are
   cleared. */
KERNEL(sl_product) RO_ARG(0, P), RO_ARG(1, a), RO_ARG(2, b), RW_ARG(3, dst) END_ARGS
{
    u32 g = GID;
    u32 n = P[0];
    u32 w = P[1];
    if (g >= n * w) { return; }
    u32 i = g / w;
    u32 j = g - i * w;
    u32 c = 0u;
    for (u32 k = 0u; k < n; k++) {
        if (((a[i * w + k / 32u] >> (k % 32u)) & 1u) != 0u) { c = c | b[k * w + j]; }
    }
    if (j == w - 1u && (n % 32u) != 0u) { c = c & ((1u << (n % 32u)) - 1u); }
    dst[g] = c;
}

KERNEL(sl_bounds) RO_ARG(0, P), RO_ARG(1, a), RO_ARG(2, b), RO_ARG(3, order), RW_ARG(4, starts), RW_ARG(5, counts) END_ARGS
{
    u32 g = GID;
    u32 n = P[0];
    u32 m = P[1];
    u32 cols = P[2];
    if (g >= n) { return; }
    /* The first position whose row of b is not smaller than the row of a. */
    u32 low = 0;
    u32 high = m;
    while (low < high) {
        u32 mid = low + (high - low) / 2;
        if (sl_compare(b, m, order[mid], a, n, g, cols) == 0) { low = mid + 1; } else { high = mid; }
    }
    u32 start = low;
    /* The first position whose row of b is greater. */
    high = m;
    while (low < high) {
        u32 mid = low + (high - low) / 2;
        if (sl_compare(b, m, order[mid], a, n, g, cols) == 2) { high = mid; } else { low = mid + 1; }
    }
    starts[g] = start;
    counts[g] = low - start;
}

KERNEL(sl_expand) RO_ARG(0, P), RO_ARG(1, offsets), RO_ARG(2, starts), RO_ARG(3, order), RW_ARG(4, left), RW_ARG(5, right) END_ARGS
{
    u32 g = GID;
    if (g >= P[0]) { return; }
    /* The last row of a whose pairs start at or before g. */
    u32 low = 0;
    u32 high = P[1];
    while (high - low > 1) {
        u32 mid = low + (high - low) / 2;
        if (offsets[mid] <= g) { low = mid; } else { high = mid; }
    }
    left[g] = low;
    right[g] = order[starts[low] + (g - offsets[low])];
}

KERNEL(sl_difference) RO_ARG(0, P), RO_ARG(1, a), RO_ARG(2, b), RW_ARG(3, dst) END_ARGS
{
    u32 g = GID;
    u32 n = P[0];
    u32 m = P[1];
    u32 cols = P[2];
    if (g >= n) { return; }
    u32 low = 0;
    u32 high = m;
    while (low < high) {
        u32 mid = low + (high - low) / 2;
        if (sl_compare(b, m, mid, a, n, g, cols) == 0) { low = mid + 1; } else { high = mid; }
    }
    u32 flag = 1;
    if (low < m && sl_compare(b, m, low, a, n, g, cols) == 1) { flag = 0; }
    dst[g] = flag;
}

KERNEL(sl_copy) RO_ARG(0, P), RO_ARG(1, src), RW_ARG(2, dst) END_ARGS
{
    u32 g = GID;
    if (g >= P[0]) { return; }
    dst[P[2] + g] = src[P[1] + g];
}
";

// -- the same kernels in Rust -----------------------------------------------------------

fn request_of(plan: &[u32], pair: u32) -> u32 {
    let (mut low, mut high) = (0, plan[0]);
    while high - low > 1 {
        let mid = low + (high - low) / 2;
        if plan[(1 + 7 * mid) as usize] <= pair {
            low = mid;
        } else {
            high = mid;
        }
    }
    low
}

fn compare(a: &[u32], ra: u32, p: u32, b: &[u32], rb: u32, q: u32, cols: u32) -> u32 {
    for j in 0..cols {
        let x = a[(j * ra + p) as usize];
        let y = b[(j * rb + q) as usize];
        if x < y {
            return 0;
        }
        if x > y {
            return 2;
        }
    }
    1
}

fn before(table: &[u32], n: u32, cols: u32, p: u32, q: u32) -> bool {
    if p >= n || q >= n {
        return p < q;
    }
    match compare(table, n, p, table, n, q, cols) {
        1 => p < q,
        c => c == 0,
    }
}

/// The kernel at index `g`: `p` are the parameters, `ins` the inputs and `outs` the
/// outputs, in the order of [`SOURCE`].
pub fn host(kernel: Kernel, g: u32, p: &[u32], ins: &[&[u32]], outs: &mut [&mut [u32]]) {
    let at = |i: u32| i as usize;
    match kernel {
        Kernel::Match => {
            let (store, plan) = (ins[0], ins[1]);
            if g >= p[0] {
                return;
            }
            let h = at(1 + 7 * request_of(plan, g));
            let row = plan[h + 1] + (g - plan[h]);
            let (pattern, arity) = (at(plan[h + 3]), at(plan[h + 4]));
            let mut fits = 1;
            for j in 0..arity {
                let here = store[at(plan[pattern + 3 * j] + row)];
                let (kind, value) = (plan[pattern + 3 * j + 1], plan[pattern + 3 * j + 2]);
                if kind == 1 && here != value {
                    fits = 0;
                }
                if kind == 2 && here != store[at(value + row)] {
                    fits = 0;
                }
            }
            outs[0][at(g)] = fits;
        }
        Kernel::ScanStep => {
            if g >= p[0] {
                return;
            }
            let d = p[1];
            let mut v = ins[0][at(g)];
            if g >= d {
                v = v.wrapping_add(ins[0][at(g - d)]);
            }
            outs[0][at(g)] = v;
        }
        Kernel::Minus => {
            if g >= p[0] {
                return;
            }
            outs[0][at(g)] = ins[0][at(g)].wrapping_sub(ins[1][at(g)]);
        }
        Kernel::Compact => {
            if g >= p[0] {
                return;
            }
            if ins[0][at(g)] != 0 {
                outs[0][at(ins[1][at(g)])] = g;
            }
        }
        Kernel::Project => {
            let (store, plan, pairs) = (ins[0], ins[1], ins[2]);
            let (found, width) = (p[0], p[1]);
            if g >= found * (1 + width) {
                return;
            }
            let w = g / found;
            let pair = pairs[at(g % found)];
            let r = request_of(plan, pair);
            let h = at(1 + 7 * r);
            let mut v = 0;
            if w == 0 {
                v = r;
            } else if w - 1 < plan[h + 6] {
                let row = plan[h + 1] + (pair - plan[h]);
                v = store[at(plan[at(plan[h + 5] + (w - 1))] + row)];
            }
            outs[0][at(g)] = v;
        }
        Kernel::Gather => {
            let (rows, m) = (p[0], p[2]);
            if g >= p[1] * m {
                return;
            }
            let i = ins[1][at(g % m)];
            let mut v = 0xFFFF_FFFF;
            if i < rows {
                v = ins[0][at((g / m) * rows + i)];
            }
            outs[0][at(g)] = v;
        }
        Kernel::Iota => {
            if g >= p[0] {
                return;
            }
            outs[0][at(g)] = g;
        }
        Kernel::SortStep => {
            if g >= p[2] {
                return;
            }
            let partner = g ^ p[4];
            let (x, y) = (ins[1][at(g)], ins[1][at(partner)]);
            let lower = g < partner;
            let ascending = (if lower { g } else { partner }) & p[3] == 0;
            let first = if before(ins[0], p[0], p[1], x, y) { x } else { y };
            let second = if first == x { y } else { x };
            outs[0][at(g)] = if lower == ascending { first } else { second };
        }
        Kernel::Unique => {
            let rows = p[0];
            if g >= rows {
                return;
            }
            let mut flag = 1;
            if g > 0 && compare(ins[0], rows, g, ins[0], rows, g - 1, p[1]) == 1 {
                flag = 0;
            }
            outs[0][at(g)] = flag;
        }
        Kernel::Bounds => {
            let (a, b, order) = (ins[0], ins[1], ins[2]);
            let (n, m, cols) = (p[0], p[1], p[2]);
            if g >= n {
                return;
            }
            let (mut low, mut high) = (0, m);
            while low < high {
                let mid = low + (high - low) / 2;
                if compare(b, m, order[at(mid)], a, n, g, cols) == 0 {
                    low = mid + 1;
                } else {
                    high = mid;
                }
            }
            let start = low;
            high = m;
            while low < high {
                let mid = low + (high - low) / 2;
                if compare(b, m, order[at(mid)], a, n, g, cols) == 2 {
                    high = mid;
                } else {
                    low = mid + 1;
                }
            }
            outs[0][at(g)] = start;
            outs[1][at(g)] = low - start;
        }
        Kernel::Expand => {
            let (offsets, starts, order) = (ins[0], ins[1], ins[2]);
            if g >= p[0] {
                return;
            }
            let (mut low, mut high) = (0, p[1]);
            while high - low > 1 {
                let mid = low + (high - low) / 2;
                if offsets[at(mid)] <= g {
                    low = mid;
                } else {
                    high = mid;
                }
            }
            outs[0][at(g)] = low;
            outs[1][at(g)] = order[at(starts[at(low)] + (g - offsets[at(low)]))];
        }
        Kernel::Difference => {
            let (a, b) = (ins[0], ins[1]);
            let (n, m, cols) = (p[0], p[1], p[2]);
            if g >= n {
                return;
            }
            let (mut low, mut high) = (0, m);
            while low < high {
                let mid = low + (high - low) / 2;
                if compare(b, m, mid, a, n, g, cols) == 0 {
                    low = mid + 1;
                } else {
                    high = mid;
                }
            }
            let mut flag = 1;
            if low < m && compare(b, m, low, a, n, g, cols) == 1 {
                flag = 0;
            }
            outs[0][at(g)] = flag;
        }
        Kernel::Copy => {
            if g >= p[0] {
                return;
            }
            outs[0][at(p[2] + g)] = ins[0][at(p[1] + g)];
        }
        Kernel::Filter => {
            let (table, tests) = (ins[0], ins[1]);
            let rows = p[0];
            if g >= rows {
                return;
            }
            let mut flag = 1;
            for k in 0..p[1] {
                let t = at(5 * k);
                let a = if tests[t + 1] == 0 { table[at(tests[t + 2] * rows + g)] } else { tests[t + 2] };
                let b = if tests[t + 3] == 0 { table[at(tests[t + 4] * rows + g)] } else { tests[t + 4] };
                let holds = match tests[t] {
                    0 => a < b,
                    1 => a <= b,
                    2 => a == b,
                    _ => a != b,
                };
                if !holds {
                    flag = 0;
                }
            }
            outs[0][at(g)] = flag;
        }
        Kernel::Reduce => {
            let (table, starts) = (ins[0], ins[1]);
            let (rows, keys, op, groups) = (p[0], p[1], p[2], p[4]);
            if g >= groups {
                return;
            }
            let start = starts[at(g)];
            let end = if g + 1 < groups { starts[at(g + 1)] } else { rows };
            for j in 0..keys {
                outs[0][at(j * groups + g)] = table[at(j * rows + start)];
            }
            let column = p[3] * rows;
            let (mut result, mut bad) = (0, 0);
            if op == 0 {
                let count = end - start;
                if count > 2_147_483_646 {
                    bad = 1;
                } else {
                    result = count + 2_147_483_648;
                }
            } else if op == 1 {
                let zero = 2_147_483_648_i64;
                let mut sum = 0_i64;
                for i in start..end {
                    sum += i64::from(table[at(column + i)]) - zero;
                }
                if sum < -zero || sum > zero - 2 {
                    bad = 1;
                } else {
                    result = (sum + zero) as u32;
                }
            } else {
                result = table[at(column + start)];
                for i in start + 1..end {
                    let x = table[at(column + i)];
                    if (op == 2 && x < result) || (op == 3 && x > result) {
                        result = x;
                    }
                }
            }
            outs[0][at(keys * groups + g)] = result;
            outs[1][at(g)] = bad;
        }
        Kernel::Arith => {
            let table = ins[0];
            let rows = p[0];
            if g >= rows {
                return;
            }
            let zero = 2_147_483_648_i64;
            let operand = |kind: u32, value: u32| {
                i64::from(if kind == 0 { table[at(value * rows + g)] } else { value }) - zero
            };
            let (a, b) = (operand(p[2], p[3]), operand(p[4], p[5]));
            let (mut n, mut flag) = (0_i64, 1);
            match p[1] {
                0 => n = a + b,
                1 => n = a - b,
                2 => n = a * b,
                _ if b == 0 => flag = 0,
                op => {
                    // Rust's `/` and `%` truncate, as C's do.
                    let (mut q, mut r) = (a / b, a % b);
                    if r != 0 && ((r < 0) != (b < 0)) {
                        q -= 1;
                        r += b;
                    }
                    n = if op == 3 { q } else { r };
                }
            }
            if flag == 1 && (n < -zero || n > zero - 2) {
                flag = 2;
            }
            outs[0][at(g)] = if flag == 1 { (n + zero) as u32 } else { 0 };
            outs[1][at(g)] = flag;
        }
        Kernel::Product => {
            let (a, b) = (ins[0], ins[1]);
            let (n, w) = (p[0], p[1]);
            if g >= n * w {
                return;
            }
            let (i, j) = (g / w, g % w);
            let mut c = 0;
            for k in 0..n {
                if a[at(i * w + k / 32)] >> (k % 32) & 1 == 1 {
                    c |= b[at(k * w + j)];
                }
            }
            if j == w - 1 && n % 32 != 0 {
                c &= (1 << (n % 32)) - 1;
            }
            outs[0][at(g)] = c;
        }
    }
}
