//! Integers of any size: the values of the base type `int` (§1.2).
//!
//! The specification makes `int` the set of all integers. There is no largest or smallest
//! integer, the arithmetic of the built-ins `int::add`, `sub`, `mul`, `div` and `mod` is exact
//! (§1.8), and a result is never wrapped, saturated, truncated or approximated (§5, "Built-ins").
//! [`Integer`] is that set.
//!
//! Almost every integer a program meets fits in a machine word, so an [`Integer`] holds such a
//! value as an `i64`, and only a value outside that range as a sign and a magnitude on the
//! heap. The form is canonical: a value in the range of `i64` is always held as an `i64`. Two
//! equal values therefore have the same representation, which is what makes the derived
//! equality and hash agree with numeric equality. The order is numeric, as the canonical order
//! `≺` on `int` requires (§1.2).
//!
//! The algorithms are the classical ones: checked machine arithmetic when both operands are
//! small; otherwise schoolbook addition, subtraction and multiplication on 64-bit limbs, and
//! Knuth's Algorithm D for division (The Art of Computer Programming, vol. 2, §4.3.1). Decimal
//! conversion works in chunks of nineteen digits, the largest power of ten that fits in a limb.

use std::cmp::Ordering;
use std::fmt::{self, Write as _};
use std::ops::{Add, Mul, Neg, Sub};
use std::sync::Arc;

/// An integer of any size (§1.2): the value of an `int` term.
///
/// The type is two words wide. Cloning is cheap: a small value is copied, and a large one
/// shares its limbs. `Display` and `Debug` both write the decimal numeral of `string::of_int`
/// (§1.8); [`Integer::parse`] reads what `string::to_int` accepts.
#[derive(Clone, PartialEq, Eq, Hash)]
pub struct Integer(Repr);

#[derive(Clone, PartialEq, Eq, Hash)]
enum Repr {
    /// Every value in the range of `i64`, and only those.
    Small(i64),
    /// Every value outside the range of `i64`.
    Big(Arc<Big>),
}

/// A value outside the range of `i64`: its sign and its magnitude in base 2^64, least
/// significant limb first, without leading zero limbs. The magnitude is at least 2^63, and
/// exactly 2^63 only for a positive value (−2^63 is `i64::MIN`, a small value).
#[derive(PartialEq, Eq, Hash)]
struct Big {
    negative: bool,
    mag: Box<[u64]>,
}

/// 10^19, the largest power of ten below 2^64. Decimal conversion works in chunks of
/// [`CHUNK_DIGITS`] digits, one chunk per division or multiplication by this number.
const CHUNK: u64 = 10_000_000_000_000_000_000;
const CHUNK_DIGITS: usize = 19;

impl Integer {
    /// The integer `0`.
    pub const ZERO: Integer = Integer(Repr::Small(0));

    /// The integer `n`; the same as `Integer::from(n)`, usable in constants.
    pub const fn from_i64(n: i64) -> Integer {
        Integer(Repr::Small(n))
    }

    /// The value as an `i64`, if it lies in the range of `i64`.
    pub fn small(&self) -> Option<i64> {
        match self.0 {
            Repr::Small(n) => Some(n),
            Repr::Big(_) => None,
        }
    }

    /// Whether the value is less than zero.
    pub fn is_negative(&self) -> bool {
        match &self.0 {
            Repr::Small(n) => *n < 0,
            Repr::Big(big) => big.negative,
        }
    }

    /// Reads a decimal numeral: an optional `-` followed by one or more of the digits `0` to
    /// `9`, and nothing else. Leading zeros and `-0` are accepted; a sign `+`, spaces and
    /// every other character are not. This is exactly the acceptance of `string::to_int`
    /// (§1.8, "Strings"), which makes `parse` a left inverse of `Display`.
    pub fn parse(s: &str) -> Option<Integer> {
        let (negative, digits) = match s.strip_prefix('-') {
            Some(rest) => (true, rest.as_bytes()),
            None => (false, s.as_bytes()),
        };
        if digits.is_empty() || !digits.iter().all(u8::is_ascii_digit) {
            return None;
        }
        // Eighteen digits stay below 10^18 < 2^63: no check is needed on the way.
        if digits.len() <= 18 {
            let n = digits.iter().fold(0i64, |n, d| n * 10 + i64::from(d - b'0'));
            return Some(Integer(Repr::Small(if negative { -n } else { n })));
        }
        // Longer numerals are read in chunks of nineteen digits from the left; the first chunk
        // takes the remainder, so that every later one is full.
        let first = match digits.len() % CHUNK_DIGITS {
            0 => CHUNK_DIGITS,
            r => r,
        };
        let mut mag = Vec::with_capacity(digits.len() / CHUNK_DIGITS + 1);
        let (head, tail) = digits.split_at(first);
        for chunk in std::iter::once(head).chain(tail.chunks(CHUNK_DIGITS)) {
            let value = chunk.iter().fold(0u64, |n, d| n * 10 + u64::from(d - b'0'));
            mul_add_limb(&mut mag, CHUNK, value);
        }
        Some(from_parts(negative, mag))
    }

    /// The sum `self + other` (`int::add`, §1.8).
    pub fn add(&self, other: &Integer) -> Integer {
        if let (Repr::Small(a), Repr::Small(b)) = (&self.0, &other.0) {
            return match a.checked_add(*b) {
                Some(c) => Integer(Repr::Small(c)),
                None => Integer::from(i128::from(*a) + i128::from(*b)),
            };
        }
        let (mut x, mut y) = ([0], [0]);
        let (a_neg, a) = self.parts(&mut x);
        let (b_neg, b) = other.parts(&mut y);
        signed_add(a_neg, a, b_neg, b)
    }

    /// The difference `self − other` (`int::sub`, §1.8).
    pub fn sub(&self, other: &Integer) -> Integer {
        if let (Repr::Small(a), Repr::Small(b)) = (&self.0, &other.0) {
            return match a.checked_sub(*b) {
                Some(c) => Integer(Repr::Small(c)),
                None => Integer::from(i128::from(*a) - i128::from(*b)),
            };
        }
        let (mut x, mut y) = ([0], [0]);
        let (a_neg, a) = self.parts(&mut x);
        let (b_neg, b) = other.parts(&mut y);
        signed_add(a_neg, a, !b_neg, b)
    }

    /// The product `self · other` (`int::mul`, §1.8).
    pub fn mul(&self, other: &Integer) -> Integer {
        if let (Repr::Small(a), Repr::Small(b)) = (&self.0, &other.0) {
            // The product of two `i64` has magnitude at most 2^126 and always fits in `i128`.
            return match a.checked_mul(*b) {
                Some(c) => Integer(Repr::Small(c)),
                None => Integer::from(i128::from(*a) * i128::from(*b)),
            };
        }
        let (mut x, mut y) = ([0], [0]);
        let (a_neg, a) = self.parts(&mut x);
        let (b_neg, b) = other.parts(&mut y);
        from_parts(a_neg != b_neg, mag_mul(a, b))
    }

    /// The negation `−self`.
    pub fn neg(&self) -> Integer {
        match &self.0 {
            Repr::Small(n) => match n.checked_neg() {
                Some(m) => Integer(Repr::Small(m)),
                None => Integer::from(-i128::from(*n)),
            },
            Repr::Big(big) => from_parts(!big.negative, big.mag.to_vec()),
        }
    }

    /// The floored quotient `⌊self / divisor⌋` (`int::div`, §1.8); `None` iff the divisor is
    /// zero.
    pub fn div_floor(&self, divisor: &Integer) -> Option<Integer> {
        self.div_mod_floor(divisor).map(|(q, _)| q)
    }

    /// The remainder of floored division, `self − divisor · ⌊self / divisor⌋` (`int::mod`,
    /// §1.8): zero or of the sign of the divisor. `None` iff the divisor is zero.
    pub fn mod_floor(&self, divisor: &Integer) -> Option<Integer> {
        self.div_mod_floor(divisor).map(|(_, r)| r)
    }

    /// The floored quotient `q` and remainder `r` together; `None` iff the divisor is zero.
    ///
    /// Floored division rounds the quotient toward minus infinity (§1.8, "Integers"). So
    /// `self = divisor · q + r`, with `0 ≤ r < divisor` for a positive divisor and
    /// `divisor < r ≤ 0` for a negative one.
    pub fn div_mod_floor(&self, divisor: &Integer) -> Option<(Integer, Integer)> {
        if let (Repr::Small(a), Repr::Small(b)) = (&self.0, &divisor.0) {
            let (a, b) = (*a, *b);
            if b == 0 {
                return None;
            }
            // The one quotient of two `i64` that does not fit: −2^63 / −1 = 2^63.
            if a == i64::MIN && b == -1 {
                return Some((Integer::from(-i128::from(i64::MIN)), Integer::ZERO));
            }
            // Rust's `/` truncates toward zero. When the remainder is not zero and its sign
            // differs from the divisor's, the floored quotient is one less and the remainder
            // moves by one divisor. Neither step overflows: `|b| ≥ 2` here, so `|q| ≤ 2^62`,
            // and `r + b` lies strictly between `0` and `b`.
            let (mut q, mut r) = (a / b, a % b);
            if r != 0 && (r < 0) != (b < 0) {
                q -= 1;
                r += b;
            }
            return Some((Integer(Repr::Small(q)), Integer(Repr::Small(r))));
        }
        let (mut x, mut y) = ([0], [0]);
        let (a_neg, a) = self.parts(&mut x);
        let (b_neg, b) = divisor.parts(&mut y);
        if b.is_empty() {
            return None;
        }
        // Divide the magnitudes; this is truncated division of the magnitudes, the quotient
        // taking the sign `a_neg != b_neg` and the remainder the sign of the dividend.
        let (q, r) = mag_divrem(a, b);
        if a_neg != b_neg && !r.is_empty() {
            // The signs differ and the division is not exact: the truncated quotient `−|q|`
            // becomes `−(|q| + 1)`, and the remainder `±|r|` becomes `±|r| + divisor`, of
            // magnitude `|divisor| − |r|` and of the divisor's sign.
            Some((from_parts(true, mag_add(&q, &[1])), from_parts(b_neg, mag_sub(b, &r))))
        } else {
            Some((from_parts(a_neg != b_neg, q), from_parts(a_neg, r)))
        }
    }

    /// The sign and the magnitude of the value, the magnitude empty for zero. A small value
    /// puts its magnitude into `buf`, so that both forms are seen as limbs without allocating.
    fn parts<'a>(&'a self, buf: &'a mut [u64; 1]) -> (bool, &'a [u64]) {
        match &self.0 {
            Repr::Small(n) => {
                buf[0] = n.unsigned_abs();
                (*n < 0, if *n == 0 { &buf[..0] } else { &buf[..] })
            }
            Repr::Big(big) => (big.negative, &big.mag),
        }
    }
}

/// The integer with the given sign and magnitude, in canonical form: leading zero limbs are
/// dropped, zero is never negative, and a value in the range of `i64` becomes small.
fn from_parts(negative: bool, mut mag: Vec<u64>) -> Integer {
    trim(&mut mag);
    match *mag.as_slice() {
        [] => Integer::ZERO,
        [m] if !negative && m <= i64::MAX as u64 => Integer(Repr::Small(m as i64)),
        // `m ≤ 2^63`, so `−m` is in range; for `m = 2^63` it is `i64::MIN`.
        [m] if negative && m <= 1 << 63 => Integer(Repr::Small(0i64.wrapping_sub_unsigned(m))),
        _ => Integer(Repr::Big(Arc::new(Big { negative, mag: mag.into_boxed_slice() }))),
    }
}

/// The sum of two signed magnitudes.
fn signed_add(a_neg: bool, a: &[u64], b_neg: bool, b: &[u64]) -> Integer {
    if a_neg == b_neg {
        return from_parts(a_neg, mag_add(a, b));
    }
    // Opposite signs: the larger magnitude wins and gives its sign.
    match mag_cmp(a, b) {
        Ordering::Less => from_parts(b_neg, mag_sub(b, a)),
        Ordering::Equal | Ordering::Greater => from_parts(a_neg, mag_sub(a, b)),
    }
}

// Magnitudes: unsigned integers as slices of 64-bit limbs, least significant first. The
// arguments carry no leading zero limbs, and every result has them removed.

fn trim(mag: &mut Vec<u64>) {
    while mag.last() == Some(&0) {
        mag.pop();
    }
}

fn mag_cmp(a: &[u64], b: &[u64]) -> Ordering {
    a.len().cmp(&b.len()).then_with(|| a.iter().rev().cmp(b.iter().rev()))
}

fn mag_add(a: &[u64], b: &[u64]) -> Vec<u64> {
    let (long, short) = if a.len() >= b.len() { (a, b) } else { (b, a) };
    let mut out = Vec::with_capacity(long.len() + 1);
    let mut carry = false;
    for (i, &x) in long.iter().enumerate() {
        let (s, c1) = x.overflowing_add(short.get(i).copied().unwrap_or(0));
        let (s, c2) = s.overflowing_add(u64::from(carry));
        out.push(s);
        carry = c1 || c2;
    }
    if carry {
        out.push(1);
    }
    out
}

/// `a − b`, for `a ≥ b`.
fn mag_sub(a: &[u64], b: &[u64]) -> Vec<u64> {
    debug_assert!(mag_cmp(a, b) != Ordering::Less);
    let mut out = Vec::with_capacity(a.len());
    let mut borrow = false;
    for (i, &x) in a.iter().enumerate() {
        let (d, b1) = x.overflowing_sub(b.get(i).copied().unwrap_or(0));
        let (d, b2) = d.overflowing_sub(u64::from(borrow));
        out.push(d);
        borrow = b1 || b2;
    }
    debug_assert!(!borrow);
    trim(&mut out);
    out
}

/// Schoolbook multiplication. Every intermediate `x · y + out + carry` is at most
/// `(2^64 − 1)^2 + 2 (2^64 − 1) = 2^128 − 1`, so it fits in a `u128`.
fn mag_mul(a: &[u64], b: &[u64]) -> Vec<u64> {
    if a.is_empty() || b.is_empty() {
        return Vec::new();
    }
    let mut out = vec![0u64; a.len() + b.len()];
    for (i, &x) in a.iter().enumerate() {
        if x == 0 {
            continue;
        }
        let mut carry = 0u64;
        for (j, &y) in b.iter().enumerate() {
            let t = u128::from(x) * u128::from(y) + u128::from(out[i + j]) + u128::from(carry);
            out[i + j] = t as u64;
            carry = (t >> 64) as u64;
        }
        // Rows before this one reached only up to limb `i − 1 + b.len()`.
        out[i + b.len()] = carry;
    }
    trim(&mut out);
    out
}

/// `mag ← mag · m + a`, in place.
fn mul_add_limb(mag: &mut Vec<u64>, m: u64, a: u64) {
    let mut carry = a;
    for limb in mag.iter_mut() {
        let t = u128::from(*limb) * u128::from(m) + u128::from(carry);
        *limb = t as u64;
        carry = (t >> 64) as u64;
    }
    if carry != 0 {
        mag.push(carry);
    }
}

/// `mag ← ⌊mag / d⌋` in place, returning the remainder; `d` is not zero. Each step divides a
/// two-limb number whose upper limb, the running remainder, is below `d`, so every quotient
/// limb fits in a limb.
fn divrem_limb(mag: &mut Vec<u64>, d: u64) -> u64 {
    let d = u128::from(d);
    let mut rem = 0u128;
    for limb in mag.iter_mut().rev() {
        let num = (rem << 64) | u128::from(*limb);
        *limb = (num / d) as u64;
        rem = num % d;
    }
    trim(mag);
    rem as u64
}

#[cfg(test)]
thread_local! {
    /// How often the add-back step (D6) of Algorithm D ran on this thread. That step is rare
    /// on random limbs, and the tests check that they reach it.
    static ADD_BACKS: std::cell::Cell<usize> = const { std::cell::Cell::new(0) };
}

/// Truncated division of magnitudes: the quotient `⌊u / v⌋` and the remainder `u − v ⌊u / v⌋`.
/// `v` is not zero.
///
/// A divisor of one limb is handled by [`divrem_limb`]; a longer one by Knuth's Algorithm D
/// (TAOCP vol. 2, §4.3.1), whose steps D1 to D8 are marked below.
fn mag_divrem(u: &[u64], v: &[u64]) -> (Vec<u64>, Vec<u64>) {
    debug_assert!(v.last().is_some_and(|&top| top != 0));
    if mag_cmp(u, v) == Ordering::Less {
        return (Vec::new(), u.to_vec());
    }
    if let [d] = *v {
        let mut q = u.to_vec();
        let r = divrem_limb(&mut q, d);
        return (q, if r == 0 { Vec::new() } else { vec![r] });
    }
    const B: u128 = 1 << 64;
    let n = v.len();
    let m = u.len() - n;

    // D1. Normalize: shift both operands left until the top bit of the divisor's top limb is
    // set. The divisor keeps its length; the dividend gains one limb, `un[m + n]`, which may
    // be zero. The quotient is unchanged and the remainder comes out shifted.
    let shift = v[n - 1].leading_zeros();
    let mut vn = shl(v, shift);
    let spill = vn.pop();
    debug_assert_eq!(spill, Some(0));
    let mut un = shl(u, shift);
    let (v1, v2) = (u128::from(vn[n - 1]), u128::from(vn[n - 2]));

    let mut q = vec![0u64; m + 1];
    // D2, D7. One quotient limb per position `j`, from the top. Throughout, the window
    // `un[j ..= j + n]` is less than `B · vn`, so its top limb is at most `v1`.
    for j in (0..=m).rev() {
        // D3. Estimate the quotient limb from the top two limbs of the window and the top
        // limb of the divisor. As `v1 ≥ B / 2` and `un[j + n] ≤ v1`, the estimate `qhat` is
        // at most `B + 1` and at most two more than the true limb. The test against the
        // second limb `v2` removes every estimate that is two too large and most that are one
        // too large; it ends with `qhat < B`. All products stay below `B^2`: `qhat · v2 ≤
        // (B + 1)(B − 1)`, and `rhat < B` whenever `rhat · B` is formed.
        let top = (u128::from(un[j + n]) << 64) | u128::from(un[j + n - 1]);
        let mut qhat = top / v1;
        let mut rhat = top % v1;
        while qhat >= B || qhat * v2 > ((rhat << 64) | u128::from(un[j + n - 2])) {
            qhat -= 1;
            rhat += v1;
            if rhat >= B {
                break;
            }
        }
        debug_assert!(qhat < B);

        // D4. Multiply and subtract: `window ← window − qhat · vn`. Each product plus carry is
        // at most `(B − 1)^2 + (B − 1) < B^2`.
        let window = &mut un[j..=j + n];
        let mut carry = 0u64;
        let mut borrow = false;
        for (w, &y) in window.iter_mut().zip(&vn) {
            let p = qhat * u128::from(y) + u128::from(carry);
            carry = (p >> 64) as u64;
            let (d, b1) = w.overflowing_sub(p as u64);
            let (d, b2) = d.overflowing_sub(u64::from(borrow));
            *w = d;
            borrow = b1 || b2;
        }
        let (d, b1) = window[n].overflowing_sub(carry);
        let (d, b2) = d.overflowing_sub(u64::from(borrow));
        window[n] = d;

        // D5, D6. A borrow out of the top limb means `qhat` was one too large (it is never two
        // too large after D3): the window went negative, wrapped modulo `B^(n + 1)`. Take one
        // from `qhat` and add the divisor back; the carry out of the top limb cancels the
        // borrow and is dropped.
        if b1 || b2 {
            #[cfg(test)]
            ADD_BACKS.with(|count| count.set(count.get() + 1));
            qhat -= 1;
            let mut carry = false;
            for (w, &y) in window.iter_mut().zip(&vn) {
                let (s, c1) = w.overflowing_add(y);
                let (s, c2) = s.overflowing_add(u64::from(carry));
                *w = s;
                carry = c1 || c2;
            }
            window[n] = window[n].wrapping_add(u64::from(carry));
        }
        q[j] = qhat as u64;
    }

    // D8. Unnormalize: the remainder is the low `n` limbs of `un`, shifted back. The limbs
    // above them are zero, and so are the bits shifted out at the bottom.
    un.truncate(n);
    let mut r = shr(&un, shift);
    trim(&mut q);
    trim(&mut r);
    (q, r)
}

/// `a · 2^shift`, for `shift < 64`, as exactly `a.len() + 1` limbs (the last possibly zero).
fn shl(a: &[u64], shift: u32) -> Vec<u64> {
    let mut out = Vec::with_capacity(a.len() + 1);
    if shift == 0 {
        out.extend_from_slice(a);
        out.push(0);
        return out;
    }
    let mut prev = 0u64;
    for &x in a {
        out.push((x << shift) | (prev >> (64 - shift)));
        prev = x;
    }
    out.push(prev >> (64 - shift));
    out
}

/// `⌊a / 2^shift⌋`, for `shift < 64`, as `a.len()` limbs (the last possibly zero).
fn shr(a: &[u64], shift: u32) -> Vec<u64> {
    if shift == 0 {
        return a.to_vec();
    }
    let mut out = Vec::with_capacity(a.len());
    for (i, &x) in a.iter().enumerate() {
        let next = a.get(i + 1).copied().unwrap_or(0);
        out.push((x >> shift) | (next << (64 - shift)));
    }
    out
}

impl PartialOrd for Integer {
    fn partial_cmp(&self, other: &Integer) -> Option<Ordering> {
        Some(self.cmp(other))
    }
}

/// Numeric order: the canonical order `≺` on `int` (§1.2).
impl Ord for Integer {
    fn cmp(&self, other: &Integer) -> Ordering {
        if let (Repr::Small(a), Repr::Small(b)) = (&self.0, &other.0) {
            return a.cmp(b);
        }
        let (mut x, mut y) = ([0], [0]);
        let (a_neg, a) = self.parts(&mut x);
        let (b_neg, b) = other.parts(&mut y);
        match (a_neg, b_neg) {
            (false, true) => Ordering::Greater,
            (true, false) => Ordering::Less,
            (false, false) => mag_cmp(a, b),
            (true, true) => mag_cmp(b, a),
        }
    }
}

/// The decimal numeral of `string::of_int` (§1.8): digits without leading zeros, `0` for
/// zero, `-` in front of a negative number. Width, fill and the flag `+` are honoured as for
/// the primitive integers.
impl fmt::Display for Integer {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        let big = match &self.0 {
            Repr::Small(n) => return fmt::Display::fmt(n, f),
            Repr::Big(big) => big,
        };
        // Split the magnitude into chunks of nineteen digits, least significant first. The
        // first chunk written is the most significant and gets no leading zeros; every other
        // one is padded to its nineteen digits.
        let mut mag = big.mag.to_vec();
        let mut chunks = Vec::with_capacity(mag.len() * 64 / 63 + 1);
        while !mag.is_empty() {
            chunks.push(divrem_limb(&mut mag, CHUNK));
        }
        let mut digits = String::with_capacity(chunks.len() * CHUNK_DIGITS);
        let mut from_top = chunks.iter().rev();
        if let Some(top) = from_top.next() {
            write!(digits, "{top}")?;
        }
        for chunk in from_top {
            write!(digits, "{chunk:019}")?;
        }
        f.pad_integral(!big.negative, "", &digits)
    }
}

impl fmt::Debug for Integer {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        fmt::Display::fmt(self, f)
    }
}

impl From<i64> for Integer {
    fn from(n: i64) -> Integer {
        Integer(Repr::Small(n))
    }
}

impl From<i32> for Integer {
    fn from(n: i32) -> Integer {
        Integer(Repr::Small(i64::from(n)))
    }
}

impl From<u32> for Integer {
    fn from(n: u32) -> Integer {
        Integer(Repr::Small(i64::from(n)))
    }
}

impl From<u64> for Integer {
    fn from(n: u64) -> Integer {
        match i64::try_from(n) {
            Ok(n) => Integer(Repr::Small(n)),
            Err(_) => Integer(Repr::Big(Arc::new(Big { negative: false, mag: Box::new([n]) }))),
        }
    }
}

/// For counts and lengths (`string::length`, `set::card`, §1.8).
impl From<usize> for Integer {
    fn from(n: usize) -> Integer {
        Integer::from(n as u64)
    }
}

impl From<i128> for Integer {
    fn from(n: i128) -> Integer {
        match i64::try_from(n) {
            Ok(n) => Integer(Repr::Small(n)),
            Err(_) => {
                let m = n.unsigned_abs();
                from_parts(n < 0, vec![m as u64, (m >> 64) as u64])
            }
        }
    }
}

// The operators are implemented for references only. An implementation for `Integer` itself
// would take its operands by value, and a method call such as `x.add(&y)` or `x.neg()` would
// then pick it over the inherent method of the same name and move `x`.

impl Add for &Integer {
    type Output = Integer;
    fn add(self, other: &Integer) -> Integer {
        Integer::add(self, other)
    }
}

impl Sub for &Integer {
    type Output = Integer;
    fn sub(self, other: &Integer) -> Integer {
        Integer::sub(self, other)
    }
}

impl Mul for &Integer {
    type Output = Integer;
    fn mul(self, other: &Integer) -> Integer {
        Integer::mul(self, other)
    }
}

impl Neg for &Integer {
    type Output = Integer;
    fn neg(self) -> Integer {
        Integer::neg(self)
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::collections::hash_map::RandomState;
    use std::hash::BuildHasher;

    /// splitmix64: a small deterministic generator, so that every run tests the same values.
    struct Rng(u64);

    impl Rng {
        fn next(&mut self) -> u64 {
            self.0 = self.0.wrapping_add(0x9e37_79b9_7f4a_7c15);
            let mut z = self.0;
            z = (z ^ (z >> 30)).wrapping_mul(0xbf58_476d_1ce4_e5b9);
            z = (z ^ (z >> 27)).wrapping_mul(0x94d0_49bb_1331_11eb);
            z ^ (z >> 31)
        }
        fn below(&mut self, n: u64) -> u64 {
            self.next() % n
        }
    }

    fn int(n: i128) -> Integer {
        Integer::from(n)
    }

    fn num(s: &str) -> Integer {
        Integer::parse(s).unwrap()
    }

    /// The value as an `i128`, read from the representation directly, if it fits.
    fn to_i128(x: &Integer) -> Option<i128> {
        match &x.0 {
            Repr::Small(n) => Some(i128::from(*n)),
            Repr::Big(big) => {
                let m = match *big.mag {
                    [lo] => u128::from(lo),
                    [lo, hi] => u128::from(lo) | (u128::from(hi) << 64),
                    _ => return None,
                };
                // `0 − m` reaches `i128::MIN`, which `−(m as i128)` would not.
                if big.negative { 0i128.checked_sub_unsigned(m) } else { i128::try_from(m).ok() }
            }
        }
    }

    /// Fails unless the representation is canonical.
    fn assert_canonical(x: &Integer) {
        if let Repr::Big(big) = &x.0 {
            assert!(big.mag.last().is_some_and(|&top| top != 0), "leading zero limb in {x}");
            let in_range = match *big.mag {
                [m] => m <= if big.negative { 1 << 63 } else { i64::MAX as u64 },
                _ => false,
            };
            assert!(!in_range, "{x} is big but in the range of i64");
        }
    }

    /// Floored division in `i128`, the reference for the small cases.
    fn floored(a: i128, b: i128) -> (i128, i128) {
        let (mut q, mut r) = (a / b, a % b);
        if r != 0 && (r < 0) != (b < 0) {
            q -= 1;
            r += b;
        }
        (q, r)
    }

    /// An operand for the comparison with `i128`: special values near the limits of `i64`
    /// and `u64`, or a random value of random bit length up to 100.
    fn random_i128(rng: &mut Rng) -> i128 {
        const SPECIAL: [i128; 16] = [
            0,
            1,
            -1,
            2,
            -2,
            i64::MAX as i128,
            i64::MIN as i128,
            i64::MAX as i128 - 1,
            i64::MIN as i128 + 1,
            i64::MAX as i128 + 1,
            i64::MIN as i128 - 1,
            u64::MAX as i128,
            -(u64::MAX as i128),
            1 << 64,
            -(1 << 64),
            (1 << 100) - 1,
        ];
        if rng.below(8) == 0 {
            return SPECIAL[rng.below(SPECIAL.len() as u64) as usize];
        }
        let bits = rng.below(101) as u32;
        let wide = (u128::from(rng.next()) << 64) | u128::from(rng.next());
        let m = if bits == 0 { 0 } else { (wide >> (128 - bits)) as i128 };
        if rng.below(2) == 0 { m } else { -m }
    }

    #[test]
    fn agrees_with_i128() {
        let mut rng = Rng(1);
        for _ in 0..20_000 {
            let (a, b) = (random_i128(&mut rng), random_i128(&mut rng));
            let (x, y) = (int(a), int(b));
            assert_canonical(&x);
            assert_eq!(x.small(), i64::try_from(a).ok());
            assert_eq!(to_i128(&x), Some(a));
            let sum = x.add(&y);
            assert_canonical(&sum);
            assert_eq!(to_i128(&sum), Some(a + b), "{a} + {b}");
            let diff = x.sub(&y);
            assert_canonical(&diff);
            assert_eq!(to_i128(&diff), Some(a - b), "{a} - {b}");
            if let Some(p) = a.checked_mul(b) {
                let prod = x.mul(&y);
                assert_canonical(&prod);
                assert_eq!(to_i128(&prod), Some(p), "{a} * {b}");
            }
            if b == 0 {
                assert_eq!(x.div_floor(&y), None);
                assert_eq!(x.mod_floor(&y), None);
            } else {
                let (q, r) = floored(a, b);
                let (fq, fr) = x.div_mod_floor(&y).unwrap();
                assert_canonical(&fq);
                assert_canonical(&fr);
                assert_eq!(to_i128(&fq), Some(q), "{a} div {b}");
                assert_eq!(to_i128(&fr), Some(r), "{a} mod {b}");
                assert_eq!(x.div_floor(&y), Some(fq));
                assert_eq!(x.mod_floor(&y), Some(fr));
            }
            assert_eq!(to_i128(&x.neg()), Some(-a));
            assert_eq!(x.cmp(&y), a.cmp(&b), "{a} cmp {b}");
            assert_eq!(x == y, a == b);
            assert_eq!(x.is_negative(), a < 0);
            assert_eq!(x.to_string(), a.to_string());
            assert_eq!(format!("{x:?}"), a.to_string());
            assert_eq!(Integer::parse(&a.to_string()), Some(x));
        }
    }

    /// A limb for the large operands: random, or one of the values at which carries,
    /// borrows and the estimates of Algorithm D go wrong if they can.
    fn random_limb(rng: &mut Rng) -> u64 {
        const SPECIAL: [u64; 7] = [0, 1, 2, (1 << 63) - 1, 1 << 63, u64::MAX - 1, u64::MAX];
        if rng.below(2) == 0 { rng.next() } else { SPECIAL[rng.below(SPECIAL.len() as u64) as usize] }
    }

    /// A random value of up to `limbs` limbs; sometimes its top limb is small, which gives a
    /// large normalization shift in Algorithm D.
    fn random_big(rng: &mut Rng, limbs: usize) -> Integer {
        let mut mag: Vec<u64> = (0..limbs).map(|_| random_limb(rng)).collect();
        if let Some(top) = mag.last_mut().filter(|_| rng.below(4) == 0) {
            *top = rng.below(4) + 1;
        }
        from_parts(rng.below(2) == 0, mag)
    }

    #[test]
    fn large_operands_satisfy_the_laws() {
        let hasher = RandomState::new();
        let zero = Integer::ZERO;
        let mut rng = Rng(2);
        ADD_BACKS.with(|count| count.set(0));
        for _ in 0..3_000 {
            let a_limbs = rng.below(51) as usize;
            let a = random_big(&mut rng, a_limbs);
            let b_limbs = match rng.below(4) {
                0 => 1,
                1 => 2,
                _ => 1 + rng.below(50) as usize,
            };
            let b = random_big(&mut rng, b_limbs);
            assert_canonical(&a);
            assert_canonical(&b);

            let back = a.add(&b).sub(&b);
            assert_canonical(&back);
            assert_eq!(back, a);
            assert_eq!(hasher.hash_one(&back), hasher.hash_one(&a));
            assert_eq!(a.sub(&b).add(&b), a);
            assert_eq!(a.add(&b), b.add(&a));
            assert_eq!(a.mul(&b), b.mul(&a));
            assert_eq!(&(&a - &b) + &(&b - &a), zero);
            assert_eq!(&a + &a.neg(), zero);

            let diff = a.sub(&b);
            assert_eq!(a.cmp(&b), diff.cmp(&zero));
            assert_eq!(a == b, diff == zero);

            assert_eq!(Integer::parse(&a.to_string()), Some(a.clone()));
            assert_eq!(Integer::parse(&b.to_string()), Some(b.clone()));

            if b == zero {
                assert_eq!(a.div_mod_floor(&b), None);
                continue;
            }
            let prod = &a * &b;
            assert_canonical(&prod);
            assert_eq!(prod.div_floor(&b), Some(a.clone()));
            assert_eq!(prod.mod_floor(&b), Some(zero.clone()));

            let (q, r) = a.div_mod_floor(&b).unwrap();
            assert_canonical(&q);
            assert_canonical(&r);
            assert_eq!(&(&b * &q) + &r, a, "{a} = {b} * {q} + {r}");
            if b > zero {
                assert!(zero <= r && r < b, "{a} mod {b} = {r}");
            } else {
                assert!(b < r && r <= zero, "{a} mod {b} = {r}");
            }
            // A remainder added to the product shifts nothing in the quotient.
            if !r.is_negative() && b > zero {
                assert_eq!((&prod + &r).div_mod_floor(&b), Some((a.clone(), r.clone())));
            }
        }
        let add_backs = ADD_BACKS.with(|count| count.get());
        assert!(add_backs > 0, "the add-back step of Algorithm D was never reached");
    }

    #[test]
    fn algorithm_d_adds_back() {
        // The add-back case of Hacker's Delight (divmnu, 16-bit digits), on 64-bit limbs:
        // the estimate of the low quotient limb is `B − 1` and passes the test of D3, but the
        // subtraction goes negative and the true limb is `B − 2`.
        let h = 1u64 << 63;
        let u = [0, 0, h, h - 1];
        let v = [1, 0, h];
        let before = ADD_BACKS.with(|count| count.get());
        let (q, r) = mag_divrem(&u, &v);
        assert_eq!(ADD_BACKS.with(|count| count.get()), before + 1);
        assert_eq!(q, vec![u64::MAX - 1]);
        assert_eq!(r, vec![2, u64::MAX, h - 1]);
        let (u, v) = (from_parts(false, u.to_vec()), from_parts(false, v.to_vec()));
        assert_eq!(&(&from_parts(false, q) * &v) + &from_parts(false, r), u);
    }

    #[test]
    fn decimal_numerals_of_powers() {
        // Powers of two against a digit-by-digit doubling, powers of ten and their neighbours
        // against their spelling: these check the chunks of nineteen digits and their padding.
        let mut power = Integer::from(1);
        let mut digits = vec![1u8]; // least significant first
        for k in 0..=700 {
            let spelled: String = digits.iter().rev().map(|d| char::from(b'0' + d)).collect();
            assert_eq!(power.to_string(), spelled, "2^{k}");
            assert_eq!(power.neg().to_string(), format!("-{spelled}"));
            power = &power + &power;
            let mut carry = 0;
            for d in &mut digits {
                let t = *d * 2 + carry;
                *d = t % 10;
                carry = t / 10;
            }
            if carry > 0 {
                digits.push(carry);
            }
        }
        let ten = Integer::from(10);
        let one = Integer::from(1);
        let mut power = one.clone();
        for k in 0..=200 {
            assert_eq!(power.to_string(), format!("1{}", "0".repeat(k)));
            assert_eq!(power.sub(&one).to_string(), if k == 0 { "0".into() } else { "9".repeat(k) });
            assert_eq!(
                power.add(&one).to_string(),
                if k == 0 { "2".into() } else { format!("1{}1", "0".repeat(k - 1)) }
            );
            assert_eq!(power.neg().to_string(), format!("-1{}", "0".repeat(k)));
            assert_eq!(num(&format!("1{}", "0".repeat(k))), power);
            power = power.mul(&ten);
        }
        assert_eq!(format!("{:>25}", num("18446744073709551616")), "     18446744073709551616");
        assert_eq!(format!("{:+}", num("18446744073709551616")), "+18446744073709551616");
    }

    #[test]
    fn edge_cases_of_i64() {
        let min = Integer::from(i64::MIN);
        let max = Integer::from(i64::MAX);
        assert_eq!(min.to_string(), "-9223372036854775808");
        assert_eq!(max.to_string(), "9223372036854775807");
        assert_eq!(min.small(), Some(i64::MIN));
        assert_eq!(max.small(), Some(i64::MAX));

        let two_63 = min.neg();
        assert_canonical(&two_63);
        assert_eq!(two_63.small(), None);
        assert_eq!(two_63.to_string(), "9223372036854775808");
        assert_eq!(-&two_63, min);
        assert_eq!((-&two_63).small(), Some(i64::MIN));
        assert_eq!(min.div_floor(&Integer::from(-1)), Some(two_63.clone()));
        assert_eq!(min.mod_floor(&Integer::from(-1)), Some(Integer::ZERO));
        assert_eq!(min.mul(&Integer::from(-1)), two_63);
        assert_eq!(Integer::from(0).sub(&min), two_63);
        assert_eq!(max.add(&Integer::from(1)), two_63);
        assert_eq!(two_63.sub(&Integer::from(1)).small(), Some(i64::MAX));
        assert_eq!(min.sub(&Integer::from(1)).add(&Integer::from(1)).small(), Some(i64::MIN));
        assert!(min < max && max < two_63 && -&two_63 == min);
        assert!(min.sub(&Integer::from(1)) < min);

        // Results that come back into the range of i64 are small again, and equal and hash
        // equal to the same value made directly.
        let hasher = RandomState::new();
        let two_64 = num("18446744073709551616");
        let zero = two_64.sub(&two_64);
        assert_eq!(zero.small(), Some(0));
        assert_eq!(zero, Integer::from(0));
        assert_eq!(hasher.hash_one(&zero), hasher.hash_one(Integer::from(0)));
        let five = two_64.add(&Integer::from(5)).sub(&two_64);
        assert_eq!(five.small(), Some(5));
        assert_eq!(hasher.hash_one(&five), hasher.hash_one(Integer::from(5)));
        assert_eq!(two_64.div_floor(&two_64), Some(Integer::from(1)));
        assert_eq!(two_64.neg().mod_floor(&two_64).and_then(|r| r.small()), Some(0));
        assert_eq!(two_64.div_floor(&Integer::from(-4)).unwrap().to_string(), "-4611686018427387904");

        assert_eq!(Integer::from(u64::MAX).to_string(), "18446744073709551615");
        assert_eq!(Integer::from(usize::MAX).to_string(), usize::MAX.to_string());
        assert_eq!(Integer::from(i128::MIN).to_string(), i128::MIN.to_string());
        assert_eq!(Integer::from(i128::MAX).to_string(), i128::MAX.to_string());
        assert_eq!(Integer::from(-7i32), Integer::from_i64(-7));
        assert_eq!(Integer::from(7u32), Integer::from(7i64));
        assert!(std::mem::size_of::<Integer>() <= 16);
    }

    #[test]
    fn parse_accepts_exactly_the_numerals() {
        assert_eq!(Integer::parse("-0"), Some(Integer::ZERO));
        assert_eq!(Integer::parse("0"), Some(Integer::ZERO));
        assert_eq!(Integer::parse("007"), Some(Integer::from(7)));
        assert_eq!(Integer::parse("-007"), Some(Integer::from(-7)));
        let long_zeros = format!("-{}42", "0".repeat(60));
        assert_eq!(Integer::parse(&long_zeros).and_then(|x| x.small()), Some(-42));
        assert_eq!(Integer::parse("9223372036854775807"), Some(Integer::from(i64::MAX)));
        assert_eq!(Integer::parse("-9223372036854775808"), Some(Integer::from(i64::MIN)));
        assert_eq!(Integer::parse("9223372036854775808").and_then(|x| x.small()), None);
        for bad in ["", "-", "+1", " 1", "1 ", "1a", "--1", "-+1", "1-", "١", "1_000", "0x10", "1.0"] {
            assert_eq!(Integer::parse(bad), None, "{bad:?}");
        }
        let long_bad = format!("{}a", "1".repeat(40));
        assert_eq!(Integer::parse(&long_bad), None);
    }

    #[test]
    fn cases_of_the_specification() {
        // B10: no overflow.
        let x = num("4294967296");
        assert_eq!(x.mul(&x).to_string(), "18446744073709551616");
        // B11: no quotient and no remainder for the divisor 0.
        assert_eq!(Integer::from(7).div_floor(&Integer::ZERO), None);
        assert_eq!(Integer::from(7).mod_floor(&Integer::ZERO), None);
        assert_eq!(num("18446744073709551616").div_mod_floor(&Integer::ZERO), None);
        // B12: floored division, negative dividend.
        assert_eq!(Integer::from(-7).div_floor(&Integer::from(2)), Some(Integer::from(-4)));
        assert_eq!(Integer::from(-7).mod_floor(&Integer::from(2)), Some(Integer::from(1)));
        // B13: floored division, negative divisor.
        assert_eq!(Integer::from(7).div_floor(&Integer::from(-2)), Some(Integer::from(-4)));
        assert_eq!(Integer::from(7).mod_floor(&Integer::from(-2)), Some(Integer::from(-1)));
        // The same with large operands: 2^64 · (−7) and 2^64 · 2.
        let b = num("18446744073709551616");
        let (a, d) = (b.mul(&Integer::from(-7)), b.mul(&Integer::from(2)));
        assert_eq!(a.div_floor(&d), Some(Integer::from(-4)));
        assert_eq!(a.mod_floor(&d), Some(b.clone()));
        let (a, d) = (b.mul(&Integer::from(7)), b.mul(&Integer::from(-2)));
        assert_eq!(a.div_floor(&d), Some(Integer::from(-4)));
        assert_eq!(a.mod_floor(&d), Some(b.neg()));
        // "-007" gives −7, and of_int then gives "-7" (§1.8, "Strings").
        assert_eq!(num("-007").to_string(), "-7");
    }
}
