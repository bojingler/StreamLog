//! The kernels that every GPU device runs (`docs/implementation/device-contract.md`, *Kernels*).
//!
//! A kernel is run once for every index `g` of a grid. It reads a short array of
//! parameters and some buffers and writes one or two buffers; every element it writes is
//! written by one index only, so the result does not depend on the order of the indices.
//!
//! There is one source for all devices, [`SOURCE`], in a restricted C dialect: functions
//! over arrays of unsigned 32-bit integers with loops and conditionals, no pointers other
//! than the buffers passed in, short arrays of a fixed length, no recursion, no floating
//! point and no library calls. A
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
    /// One index per block of `size` elements. Parameters `[n, size, from, or]`; input `x`;
    /// output the sum of every block of the `n` elements that start at `from`, 2³² − 1 if it
    /// is at least that, or, if `or` is 1, their bitwise OR.
    Sums,
    /// One index per block of `size` elements. Parameters `[n, size, after]`; inputs `x` and what comes
    /// before every block, which is only read if `after` is 1: else nothing comes before the one
    /// block that there is; output the exclusive prefix sums.
    Prefix,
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
    /// One index per block of `size` entries of a permutation. Parameters `[n, size, from,
    /// shift, digits]`; inputs table, permutation; output how often each digit occurs in the
    /// block: the count of digit `d` in block `g` at `d * blocks + g`. The digit of a row is its
    /// element in the column that starts at `from`, shifted right by `shift`, modulo `digits`, a
    /// power of two, 32 at most.
    Digits,
    /// The same blocks and parameters; inputs table, permutation, the exclusive prefix sums
    /// of the counts; output the permutation, sorted by the digit, equal digits in the
    /// order they had.
    Deal,
    /// Parameters `[rows, cols]`; input table; output the flags of first rows.
    Unique,
    /// For every row of `a`, where the equal rows of `b` start in the sorted order of `b`,
    /// and how many there are. Parameters `[n, m, cols, sorted]`; inputs `a`, `b`, the permutation
    /// that sorts `b`, which is not read if `sorted` is 1; outputs the starts, the counts.
    Bounds,
    /// Parameters `[total, n, sorted]`; inputs the scan of the counts, the starts, the permutation
    /// of `b`, as for `Bounds`; outputs the row of `a` and the row of `b` of every pair.
    Expand,
    /// Parameters `[n, m, cols, only]`; inputs `a`, `b`, flags; output: 1 if the row of `a` is no row
    /// of `b` and, if `only` is 1, its flag is not 0. Else the flags are not read.
    Difference,
    /// One index per block of `size` rows of the result. Parameters `[n, m, cols, size]`;
    /// inputs the ascending tables `a`, `b`; output their rows in one ascending table.
    Merge,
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
    pub const ALL: [Kernel; 19] = [
        Kernel::Match,
        Kernel::Sums,
        Kernel::Prefix,
        Kernel::Compact,
        Kernel::Project,
        Kernel::Gather,
        Kernel::Iota,
        Kernel::Digits,
        Kernel::Deal,
        Kernel::Unique,
        Kernel::Bounds,
        Kernel::Expand,
        Kernel::Difference,
        Kernel::Merge,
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
            Kernel::Sums => "sl_sums",
            Kernel::Prefix => "sl_prefix",
            Kernel::Compact => "sl_compact",
            Kernel::Project => "sl_project",
            Kernel::Gather => "sl_gather",
            Kernel::Iota => "sl_iota",
            Kernel::Digits => "sl_digits",
            Kernel::Deal => "sl_deal",
            Kernel::Unique => "sl_unique",
            Kernel::Bounds => "sl_bounds",
            Kernel::Expand => "sl_expand",
            Kernel::Difference => "sl_difference",
            Kernel::Merge => "sl_merge",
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
            Kernel::Sums => (1, 1),
            Kernel::Prefix => (2, 1),
            Kernel::Compact => (2, 1),
            Kernel::Project => (3, 1),
            Kernel::Gather => (2, 1),
            Kernel::Iota => (0, 1),
            Kernel::Digits => (2, 1),
            Kernel::Deal => (3, 1),
            Kernel::Unique => (1, 1),
            Kernel::Bounds => (3, 2),
            Kernel::Expand => (3, 2),
            Kernel::Difference => (3, 1),
            Kernel::Merge => (2, 1),
            Kernel::Copy => (1, 1),
            Kernel::Filter => (2, 1),
            Kernel::Reduce => (2, 2),
            Kernel::Arith => (1, 2),
            Kernel::Product => (2, 1),
        }
    }

    /// The most parameters that a kernel has: OpenCL and CUDA take them by value, always so many.
    pub const PARAMETERS: usize = 6;

    /// The number of parameters.
    pub fn parameters(self) -> usize {
        match self {
            Kernel::Match | Kernel::Compact | Kernel::Iota => 1,
            Kernel::Project | Kernel::Unique | Kernel::Filter => 2,
            Kernel::Prefix | Kernel::Gather | Kernel::Expand | Kernel::Copy | Kernel::Product => 3,
            Kernel::Sums | Kernel::Merge | Kernel::Difference | Kernel::Bounds => 4,
            Kernel::Digits | Kernel::Deal | Kernel::Reduce => 5,
            Kernel::Arith => 6,
        }
    }
}

/// The parameters of a kernel as the structure that OpenCL and CUDA take by value (`sl_parameters`).
pub fn by_value(parameters: &[u32]) -> Result<[u32; Kernel::PARAMETERS], String> {
    let mut values = [0; Kernel::PARAMETERS];
    let some = values.get_mut(..parameters.len()).ok_or("a kernel has too many parameters")?;
    some.copy_from_slice(parameters);
    Ok(values)
}

/// The prelude for the Metal Shading Language.
pub const METAL: &str = r"#include <metal_stdlib>
using namespace metal;
typedef uint u32;
typedef long i64;
#define FN static inline
#define RO const device u32*
#define PARAMETERS const device u32* sl_p [[buffer(0)]]
#define P(i) sl_p[i]
#define RO_ARG(i, name) const device u32* name [[buffer(i)]]
#define RW_ARG(i, name) device u32* name [[buffer(i)]]
#define KERNEL(name) kernel void name(
#define END_ARGS , uint sl_gid [[thread_position_in_grid]])
#define GID sl_gid
#define LOWEST(x) (31u - clz((x) & (0u - (x))))
";

/// The prelude for OpenCL C.
pub const OPENCL: &str = r"typedef uint u32;
typedef long i64;
#define FN static inline
#define RO __global const u32*
typedef struct { u32 v[6]; } sl_parameters;
#define PARAMETERS const sl_parameters sl_p
#define P(i) sl_p.v[i]
#define RO_ARG(i, name) __global const u32* name
#define RW_ARG(i, name) __global u32* name
#define KERNEL(name) __kernel void name(
#define END_ARGS )
#define GID ((u32)get_global_id(0))
#define LOWEST(x) (31u - clz((x) & (0u - (x))))
";

/// The prelude for CUDA C++.
pub const CUDA: &str = r#"typedef unsigned int u32;
typedef long long i64;
#define FN __device__ static inline
#define RO const u32*
struct sl_parameters { u32 v[6]; };
#define PARAMETERS const sl_parameters sl_p
#define P(i) sl_p.v[i]
#define RO_ARG(i, name) const u32* name
#define RW_ARG(i, name) u32* name
#define KERNEL(name) extern "C" __global__ void name(
#define END_ARGS )
#define GID (blockIdx.x * blockDim.x + threadIdx.x)
#define LOWEST(x) (31u - (u32)__clz((x) & (0u - (x))))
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

/* The blocks of size elements that n elements have; n is at least 1. */
FN u32 sl_blocks(u32 n, u32 size)
{
    return (n - 1) / size + 1;
}

/* Where the block that starts at the element at ends. */
FN u32 sl_end(u32 n, u32 size, u32 at)
{
    return n - at < size ? n : at + size;
}

KERNEL(sl_match) PARAMETERS, RO_ARG(1, store), RO_ARG(2, plan), RW_ARG(3, dst) END_ARGS
{
    u32 g = GID;
    if (g >= P(0)) { return; }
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

KERNEL(sl_sums) PARAMETERS, RO_ARG(1, src), RW_ARG(2, dst) END_ARGS
{
    u32 g = GID;
    u32 n = P(0);
    u32 size = P(1);
    if (g >= sl_blocks(n, size)) { return; }
    u32 end = sl_end(n, size, g * size);
    u32 v = 0;
    for (u32 i = g * size; i < end; i++) {
        u32 x = src[P(2) + i];
        u32 sum = v + x;
        v = P(3) == 1 ? (v | x) : (sum < v ? 0xFFFFFFFF : sum);
    }
    dst[g] = v;
}

KERNEL(sl_prefix) PARAMETERS, RO_ARG(1, src), RO_ARG(2, starts), RW_ARG(3, dst) END_ARGS
{
    u32 g = GID;
    u32 n = P(0);
    u32 size = P(1);
    if (g >= sl_blocks(n, size)) { return; }
    u32 end = sl_end(n, size, g * size);
    u32 v = P(2) == 0 ? 0 : starts[g];
    for (u32 i = g * size; i < end; i++) {
        dst[i] = v;
        v = v + src[i];
    }
}

KERNEL(sl_compact) PARAMETERS, RO_ARG(1, flags), RO_ARG(2, positions), RW_ARG(3, dst) END_ARGS
{
    u32 g = GID;
    if (g >= P(0)) { return; }
    if (flags[g] != 0) { dst[positions[g]] = g; }
}

KERNEL(sl_project) PARAMETERS, RO_ARG(1, store), RO_ARG(2, plan), RO_ARG(3, pairs), RW_ARG(4, dst) END_ARGS
{
    u32 g = GID;
    u32 found = P(0);
    u32 width = P(1);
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

KERNEL(sl_gather) PARAMETERS, RO_ARG(1, table), RO_ARG(2, idx), RW_ARG(3, dst) END_ARGS
{
    u32 g = GID;
    u32 rows = P(0);
    u32 m = P(2);
    if (g >= P(1) * m) { return; }
    u32 i = idx[g % m];
    u32 v = 0xFFFFFFFFu;
    if (i < rows) { v = table[(g / m) * rows + i]; }
    dst[g] = v;
}

KERNEL(sl_iota) PARAMETERS, RW_ARG(1, dst) END_ARGS
{
    u32 g = GID;
    if (g >= P(0)) { return; }
    dst[g] = g;
}

KERNEL(sl_digits) PARAMETERS, RO_ARG(1, table), RO_ARG(2, order), RW_ARG(3, dst) END_ARGS
{
    u32 g = GID;
    u32 n = P(0);
    u32 size = P(1);
    u32 digits = P(4);
    u32 blocks = sl_blocks(n, size);
    if (g >= blocks) { return; }
    u32 count[32];
    for (u32 d = 0; d < digits; d++) { count[d] = 0; }
    u32 end = sl_end(n, size, g * size);
    for (u32 i = g * size; i < end; i++) {
        u32 d = (table[P(2) + order[i]] >> P(3)) & (digits - 1);
        count[d] = count[d] + 1;
    }
    for (u32 d = 0; d < digits; d++) { dst[d * blocks + g] = count[d]; }
}

/* An entry goes behind all entries with smaller digits, and behind those with its own digit
   that are in earlier blocks or earlier in its block: the prefix sums of the counts say
   where the first of its block with its digit goes. */
KERNEL(sl_deal) PARAMETERS, RO_ARG(1, table), RO_ARG(2, order), RO_ARG(3, starts), RW_ARG(4, dst) END_ARGS
{
    u32 g = GID;
    u32 n = P(0);
    u32 size = P(1);
    u32 digits = P(4);
    u32 blocks = sl_blocks(n, size);
    if (g >= blocks) { return; }
    u32 next[32];
    for (u32 d = 0; d < digits; d++) { next[d] = starts[d * blocks + g]; }
    u32 end = sl_end(n, size, g * size);
    for (u32 i = g * size; i < end; i++) {
        u32 r = order[i];
        u32 d = (table[P(2) + r] >> P(3)) & (digits - 1);
        dst[next[d]] = r;
        next[d] = next[d] + 1;
    }
}

KERNEL(sl_unique) PARAMETERS, RO_ARG(1, table), RW_ARG(2, dst) END_ARGS
{
    u32 g = GID;
    u32 rows = P(0);
    if (g >= rows) { return; }
    u32 flag = 1;
    if (g > 0 && sl_compare(table, rows, g, table, rows, g - 1, P(1)) == 1) { flag = 0; }
    dst[g] = flag;
}

/* filter: one flag per row, 1 if the row passes every test. P(0) rows, P(1) the number of
   tests. A test is five elements: the operation (0 <, 1 <=, 2 ==, 3 !=), then per operand
   a kind (0: the column of that number, 1: the code itself) and a value. */
KERNEL(sl_filter) PARAMETERS, RO_ARG(1, table), RO_ARG(2, tests), RW_ARG(3, dst) END_ARGS
{
    u32 g = GID;
    u32 rows = P(0);
    if (g >= rows) { return; }
    u32 flag = 1;
    for (u32 k = 0; k < P(1); k++) {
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
   group go to dst, a table of P(1) + 1 columns; over gets 1 if a count or a sum is no
   number from -2^31 to 2^31 - 2, whose element is the number plus 2^31. */
KERNEL(sl_reduce) PARAMETERS, RO_ARG(1, table), RO_ARG(2, starts), RW_ARG(3, dst), RW_ARG(4, over) END_ARGS
{
    u32 g = GID;
    u32 rows = P(0);
    u32 keys = P(1);
    u32 op = P(2);
    u32 groups = P(4);
    if (g >= groups) { return; }
    u32 start = starts[g];
    u32 end = g + 1 < groups ? starts[g + 1] : rows;
    for (u32 j = 0; j < keys; j++) {
        dst[j * groups + g] = table[j * rows + start];
    }
    u32 at = P(3) * rows;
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

KERNEL(sl_arith) PARAMETERS, RO_ARG(1, table), RW_ARG(2, dst), RW_ARG(3, flags) END_ARGS
{
    u32 g = GID;
    u32 rows = P(0);
    if (g >= rows) { return; }
    u32 op = P(1);
    i64 a = sl_operand(table, rows, P(2), P(3), g);
    i64 b = sl_operand(table, rows, P(4), P(5), g);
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
   cleared. Once every bit it can have is set, no further row changes it. */
KERNEL(sl_product) PARAMETERS, RO_ARG(1, a), RO_ARG(2, b), RW_ARG(3, dst) END_ARGS
{
    u32 g = GID;
    u32 n = P(0);
    u32 w = P(1);
    if (g >= P(2) * w) { return; }
    u32 i = g / w;
    u32 j = g - i * w;
    u32 last = 0xFFFFFFFFu;
    if ((n % 32u) != 0u) { last = (1u << (n % 32u)) - 1u; }
    u32 full = 0xFFFFFFFFu;
    if (j == w - 1u) { full = last; }
    u32 c = 0u;
    for (u32 e = 0u; e < w && c != full; e++) {
        u32 bits = a[i * w + e];
        if (e == w - 1u) { bits = bits & last; }
        while (bits != 0u) {
            u32 k = e * 32u + LOWEST(bits);
            bits = bits & (bits - 1u);
            c = c | (b[k * w + j] & full);
        }
    }
    dst[g] = c;
}

KERNEL(sl_bounds) PARAMETERS, RO_ARG(1, a), RO_ARG(2, b), RO_ARG(3, order), RW_ARG(4, starts), RW_ARG(5, counts) END_ARGS
{
    u32 g = GID;
    u32 n = P(0);
    u32 m = P(1);
    u32 cols = P(2);
    if (g >= n) { return; }
    /* The first position whose row of b is not smaller than the row of a. */
    u32 low = 0;
    u32 high = m;
    while (low < high) {
        u32 mid = low + (high - low) / 2;
        u32 q = P(3) == 1 ? mid : order[mid];
        if (sl_compare(b, m, q, a, n, g, cols) == 0) { low = mid + 1; } else { high = mid; }
    }
    u32 start = low;
    /* The first position whose row of b is greater. */
    high = m;
    while (low < high) {
        u32 mid = low + (high - low) / 2;
        u32 q = P(3) == 1 ? mid : order[mid];
        if (sl_compare(b, m, q, a, n, g, cols) == 2) { high = mid; } else { low = mid + 1; }
    }
    starts[g] = start;
    counts[g] = low - start;
}

KERNEL(sl_expand) PARAMETERS, RO_ARG(1, offsets), RO_ARG(2, starts), RO_ARG(3, order), RW_ARG(4, left), RW_ARG(5, right) END_ARGS
{
    u32 g = GID;
    if (g >= P(0)) { return; }
    /* The last row of a whose pairs start at or before g. */
    u32 low = 0;
    u32 high = P(1);
    while (high - low > 1) {
        u32 mid = low + (high - low) / 2;
        if (offsets[mid] <= g) { low = mid; } else { high = mid; }
    }
    left[g] = low;
    u32 at = starts[low] + (g - offsets[low]);
    right[g] = P(2) == 1 ? at : order[at];
}

KERNEL(sl_difference) PARAMETERS, RO_ARG(1, a), RO_ARG(2, b), RO_ARG(3, before), RW_ARG(4, dst) END_ARGS
{
    u32 g = GID;
    u32 n = P(0);
    u32 m = P(1);
    u32 cols = P(2);
    if (g >= n) { return; }
    if (P(3) == 1 && before[g] == 0) {
        dst[g] = 0;
        return;
    }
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

/* Row k of the result comes from a if, of its first k + 1 rows, more come from a than of its
   first k. How many of the first k come from a is found by halving: the largest i for which
   row i - 1 of a is not above row k - i of b. From there on the block is merged row by row; of
   equal rows the one of a comes first. */
KERNEL(sl_merge) PARAMETERS, RO_ARG(1, a), RO_ARG(2, b), RW_ARG(3, dst) END_ARGS
{
    u32 g = GID;
    u32 n = P(0);
    u32 m = P(1);
    u32 cols = P(2);
    u32 rows = n + m;
    if (g >= sl_blocks(rows, P(3))) { return; }
    u32 k = g * P(3);
    u32 end = sl_end(rows, P(3), k);
    u32 low = k > m ? k - m : 0;
    u32 high = k < n ? k : n;
    while (low < high) {
        u32 mid = low + (high - low + 1) / 2;
        if (sl_compare(a, n, mid - 1, b, m, k - mid, cols) != 2) { low = mid; } else { high = mid - 1; }
    }
    u32 i = low;
    u32 j = k - low;
    for (; k < end; k++) {
        u32 first = j >= m ? 1 : 0;
        if (i < n && j < m && sl_compare(a, n, i, b, m, j, cols) != 2) { first = 1; }
        for (u32 c = 0; c < cols; c++) {
            dst[c * rows + k] = first == 1 ? a[c * n + i] : b[c * m + j];
        }
        if (first == 1) { i++; } else { j++; }
    }
}

KERNEL(sl_copy) PARAMETERS, RO_ARG(1, src), RW_ARG(2, dst) END_ARGS
{
    u32 g = GID;
    if (g >= P(0)) { return; }
    dst[P(2) + g] = src[P(1) + g];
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

/// The elements of block `g` of `size` elements, if `n` elements have it, and how many
/// blocks they have.
fn block(n: u32, size: u32, g: u32) -> Option<(std::ops::Range<u32>, u32)> {
    let blocks = (n - 1) / size + 1;
    (g < blocks).then(|| (g * size..(g * size).saturating_add(size).min(n), blocks))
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
        Kernel::Sums => {
            let Some((block, _)) = block(p[0], p[1], g) else { return };
            let elements = block.map(|i| ins[0][at(p[2] + i)]);
            outs[0][at(g)] = elements.fold(0u32, |v, x| if p[3] == 1 { v | x } else { v.saturating_add(x) });
        }
        Kernel::Prefix => {
            let Some((block, _)) = block(p[0], p[1], g) else { return };
            let mut v = if p[2] == 0 { 0 } else { ins[1][at(g)] };
            for i in block {
                outs[0][at(i)] = v;
                v = v.wrapping_add(ins[0][at(i)]);
            }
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
        Kernel::Digits => {
            let Some((block, blocks)) = block(p[0], p[1], g) else { return };
            let mut count = [0; 32];
            for i in block {
                count[at((ins[0][at(p[2] + ins[1][at(i)])] >> p[3]) & (p[4] - 1))] += 1;
            }
            for d in 0..p[4] {
                outs[0][at(d * blocks + g)] = count[at(d)];
            }
        }
        Kernel::Deal => {
            let Some((block, blocks)) = block(p[0], p[1], g) else { return };
            let mut next = [0; 32];
            for d in 0..p[4] {
                next[at(d)] = ins[2][at(d * blocks + g)];
            }
            for i in block {
                let r = ins[1][at(i)];
                let d = at((ins[0][at(p[2] + r)] >> p[3]) & (p[4] - 1));
                outs[0][at(next[d])] = r;
                next[d] += 1;
            }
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
            let q = |mid: u32| if p[3] == 1 { mid } else { order[at(mid)] };
            if g >= n {
                return;
            }
            let (mut low, mut high) = (0, m);
            while low < high {
                let mid = low + (high - low) / 2;
                if compare(b, m, q(mid), a, n, g, cols) == 0 {
                    low = mid + 1;
                } else {
                    high = mid;
                }
            }
            let start = low;
            high = m;
            while low < high {
                let mid = low + (high - low) / 2;
                if compare(b, m, q(mid), a, n, g, cols) == 2 {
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
            let place = starts[at(low)] + (g - offsets[at(low)]);
            outs[1][at(g)] = if p[2] == 1 { place } else { order[at(place)] };
        }
        Kernel::Difference => {
            let (a, b) = (ins[0], ins[1]);
            let (n, m, cols) = (p[0], p[1], p[2]);
            if g >= n {
                return;
            }
            if p[3] == 1 && ins[2][at(g)] == 0 {
                outs[0][at(g)] = 0;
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
        Kernel::Merge => {
            let (a, b) = (ins[0], ins[1]);
            let (n, m, cols) = (p[0], p[1], p[2]);
            let rows = n + m;
            let Some((block, _)) = block(rows, p[3], g) else { return };
            let k = block.start;
            let (mut low, mut high) = (k.saturating_sub(m), k.min(n));
            while low < high {
                let mid = low + (high - low).div_ceil(2);
                if compare(a, n, mid - 1, b, m, k - mid, cols) != 2 {
                    low = mid;
                } else {
                    high = mid - 1;
                }
            }
            let (mut i, mut j) = (low, k - low);
            for k in block {
                let first = j >= m || (i < n && compare(a, n, i, b, m, j, cols) != 2);
                for c in 0..cols {
                    outs[0][at(c * rows + k)] = if first { a[at(c * n + i)] } else { b[at(c * m + j)] };
                }
                if first {
                    i += 1;
                } else {
                    j += 1;
                }
            }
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
            if g >= p[2] * w {
                return;
            }
            let (i, j) = (g / w, g % w);
            let last = if n % 32 == 0 { u32::MAX } else { (1 << (n % 32)) - 1 };
            let full = if j == w - 1 { last } else { u32::MAX };
            let (mut c, mut e) = (0, 0);
            while e < w && c != full {
                let mut bits = a[at(i * w + e)];
                if e == w - 1 {
                    bits &= last;
                }
                while bits != 0 {
                    let k = e * 32 + bits.trailing_zeros();
                    bits &= bits - 1;
                    c |= b[at(k * w + j)] & full;
                }
                e += 1;
            }
            outs[0][at(g)] = c;
        }
    }
}
