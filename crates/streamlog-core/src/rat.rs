//! Exact rationals (specification v0.10, §1.2 and §1.8).
//!
//! `rat` is the set ℚ, and **the integers are among the rationals**: the rational with
//! denominator one *is* the integer. So a value of type `rat` is either an [`Integer`] or a
//! [`Rational`], which holds only the rationals that are not integers. One value has one
//! representation, so equality of terms is equality of numbers, and the canonical order is
//! the numeric order on both number types (`canon_cmp`).
//!
//! The arithmetic is exact: numerators and denominators have no size limit, and nothing is
//! rounded. Results are reduced to lowest terms with a positive denominator, which is the
//! unique written form of §1.2.

use crate::Integer;
use std::cmp::Ordering;
use std::fmt;

/// A rational number that is not an integer: `num/den` in lowest terms, `den ≥ 2`.
#[derive(Clone, PartialEq, Eq, Hash, Debug)]
pub struct Rational {
    num: Integer,
    den: Integer,
}

/// A number of type `rat`: an integer, or a rational that is not one.
#[derive(Clone, PartialEq, Eq, Debug)]
pub enum Number {
    Int(Integer),
    Rat(Rational),
}

const ONE: Integer = Integer::from_i64(1);

/// `|n|`.
fn abs(n: &Integer) -> Integer {
    if n.is_negative() { n.neg() } else { n.clone() }
}

/// The greatest common divisor of `|a|` and `|b|`; `gcd(0, 0) = 0`.
pub fn gcd(a: &Integer, b: &Integer) -> Integer {
    let (mut a, mut b) = (abs(a), abs(b));
    while b != Integer::ZERO {
        let r = a.mod_floor(&b).expect("b is not zero");
        a = std::mem::replace(&mut b, r);
    }
    a
}

impl Rational {
    /// The numerator, of the sign of the number.
    pub fn num(&self) -> &Integer {
        &self.num
    }

    /// The denominator, at least two.
    pub fn den(&self) -> &Integer {
        &self.den
    }
}

impl Number {
    /// The quotient `n / d` in lowest terms with a positive denominator (`rat::make`);
    /// `None` iff `d = 0`.
    pub fn make(n: &Integer, d: &Integer) -> Option<Number> {
        if *d == Integer::ZERO {
            return None;
        }
        let g = gcd(n, d);
        let (mut num, mut den) = (n.div_floor(&g)?, d.div_floor(&g)?);
        if den.is_negative() {
            num = num.neg();
            den = den.neg();
        }
        Some(if den == ONE { Number::Int(num) } else { Number::Rat(Rational { num, den }) })
    }

    /// The numerator and the denominator in lowest terms; the denominator is positive.
    pub fn ratio(&self) -> (Integer, Integer) {
        match self {
            Number::Int(n) => (n.clone(), ONE),
            Number::Rat(q) => (q.num.clone(), q.den.clone()),
        }
    }

    pub fn add(&self, other: &Number) -> Number {
        let ((a, b), (c, d)) = (self.ratio(), other.ratio());
        Number::make(&a.mul(&d).add(&c.mul(&b)), &b.mul(&d)).expect("denominators are positive")
    }

    pub fn sub(&self, other: &Number) -> Number {
        let ((a, b), (c, d)) = (self.ratio(), other.ratio());
        Number::make(&a.mul(&d).sub(&c.mul(&b)), &b.mul(&d)).expect("denominators are positive")
    }

    pub fn mul(&self, other: &Number) -> Number {
        let ((a, b), (c, d)) = (self.ratio(), other.ratio());
        Number::make(&a.mul(&c), &b.mul(&d)).expect("denominators are positive")
    }

    /// `self / other`; `None` iff `other = 0` (`rat::div`).
    pub fn div(&self, other: &Number) -> Option<Number> {
        let ((a, b), (c, d)) = (self.ratio(), other.ratio());
        Number::make(&a.mul(&d), &b.mul(&c))
    }

    /// `⌊self⌋`, the greatest integer not above it (`rat::floor`).
    pub fn floor(&self) -> Integer {
        match self {
            Number::Int(n) => n.clone(),
            Number::Rat(q) => q.num.div_floor(&q.den).expect("the denominator is not zero"),
        }
    }

    /// The numeric order.
    pub fn cmp_num(&self, other: &Number) -> Ordering {
        match (self, other) {
            (Number::Int(a), Number::Int(b)) => a.cmp(b),
            _ => {
                let ((a, b), (c, d)) = (self.ratio(), other.ratio());
                a.mul(&d).cmp(&c.mul(&b))
            }
        }
    }
}

impl fmt::Display for Rational {
    /// The written form of §1.2: `n/d`, the sign in front.
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "{}/{}", self.num, self.den)
    }
}

impl fmt::Display for Number {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Number::Int(n) => write!(f, "{n}"),
            Number::Rat(q) => write!(f, "{q}"),
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn n(i: i64) -> Integer {
        Integer::from(i)
    }

    fn q(a: i64, b: i64) -> Number {
        Number::make(&n(a), &n(b)).unwrap()
    }

    #[test]
    fn lowest_terms_and_positive_denominator() {
        assert_eq!(q(2, 4).to_string(), "1/2");
        assert_eq!(q(-1, -2).to_string(), "1/2");
        assert_eq!(q(3, -6).to_string(), "-1/2");
        assert_eq!(q(4, 2), Number::Int(n(2)));
        assert_eq!(q(0, -5), Number::Int(n(0)));
        assert!(Number::make(&n(1), &Integer::ZERO).is_none());
    }

    #[test]
    fn arithmetic_is_exact() {
        assert_eq!(q(1, 2).add(&q(1, 3)).to_string(), "5/6");
        assert_eq!(q(-1, 2).mul(&Number::Int(n(-4))), Number::Int(n(2)));
        assert_eq!(q(1, 2).sub(&q(1, 2)), Number::Int(n(0)));
        assert_eq!(q(1, 2).div(&q(1, 4)), Some(Number::Int(n(2))));
        assert_eq!(q(1, 2).div(&Number::Int(n(0))), None);
    }

    #[test]
    fn floor_agrees_with_floored_division() {
        assert_eq!(q(-7, 2).floor(), n(-4));
        assert_eq!(q(7, 2).floor(), n(3));
        assert_eq!(Number::Int(n(-3)).floor(), n(-3));
    }

    #[test]
    fn order_is_numeric_across_both_kinds() {
        assert_eq!(q(1, 3).cmp_num(&q(1, 2)), Ordering::Less);
        assert_eq!(Number::Int(n(0)).cmp_num(&q(1, 3)), Ordering::Less);
        assert_eq!(q(-1, 2).cmp_num(&Number::Int(n(-1))), Ordering::Greater);
    }
}
