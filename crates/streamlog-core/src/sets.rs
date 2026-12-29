//! The operations on set values that take their arguments along.
//!
//! A set value never changes while somebody can see it. But most of the sets that a program changes are of no use to
//! it afterwards: it builds a set one element after the other, or a round gives the next one a set with one
//! element more. Whoever calls an operation with the only reference to a set hands over its elements with it, and
//! the result is made of them ([`Arc::try_unwrap`]). If anybody else holds the set, a task, a message, or a cache of
//! the bulk engine, they are copied, once. A weak reference holds nothing: it finds the set gone, and the result is
//! another allocation, so that nobody who remembers a set by its place takes the result for it.
//!
//! None of them is inlined: `Builtin::complete`, which calls them, also does all arithmetic that is not done in a few
//! instructions, and would pay for their frame.

use crate::term::{Term, canon_cmp};
use std::cmp::Ordering;
use std::sync::Arc;

/// The elements of a set value: ascending in `≺`, without duplicates.
pub type Elems = Arc<Vec<Term>>;

/// Up to so many elements are put into a set, or taken out of it, one by one, each time moving those behind it.
const FEW: usize = 16;

/// Where the value is in the set, or where it belongs.
fn place(set: &[Term], v: &Term) -> Result<usize, usize> {
    set.binary_search_by(|e| canon_cmp(e, v))
}

/// Whether to look for each of `few` elements among `many` takes fewer steps than to go through both.
fn is_small(few: usize, many: usize) -> bool {
    few.saturating_mul(many.checked_ilog2().unwrap_or(0) as usize + 2) < many
}

/// `{v} ∪ set`
#[inline(never)]
pub fn insert(v: Term, set: Elems) -> Elems {
    let Err(at) = place(&set, &v) else { return set };
    Arc::new(match Arc::try_unwrap(set) {
        Ok(mut elems) => {
            elems.insert(at, v);
            elems
        }
        Err(set) => {
            let mut elems = Vec::with_capacity(set.len() + 1);
            elems.extend_from_slice(&set[..at]);
            elems.push(v);
            elems.extend_from_slice(&set[at..]);
            elems
        }
    })
}

/// `x ∪ y`
#[inline(never)]
pub fn union(x: Elems, y: Elems) -> Elems {
    // Equal elements are one value, so it is the same from which set one is taken.
    let (large, small) = if x.len() < y.len() { (y, x) } else { (x, y) };
    if !is_small(small.len(), large.len()) {
        return Arc::new(merge(&large, &small, [true, true, true]));
    }
    // Where each new element belongs among the old ones.
    let new: Vec<(usize, &Term)> = small.iter().filter_map(|v| Some((place(&large, v).err()?, v))).collect();
    if new.is_empty() {
        return large;
    }
    let size = large.len() + new.len();
    Arc::new(match Arc::try_unwrap(large) {
        Ok(mut elems) if new.len() <= FEW => {
            elems.reserve(new.len());
            // The last one first: the places of the others stay what they are.
            new.iter().rev().for_each(|(at, v)| elems.insert(*at, (*v).clone()));
            elems
        }
        Ok(elems) => {
            let (mut out, mut from) = (Vec::with_capacity(size), 0);
            let mut old = elems.into_iter();
            for (at, v) in new {
                out.extend(old.by_ref().take(at - from));
                out.push(v.clone());
                from = at;
            }
            out.extend(old);
            out
        }
        Err(large) => {
            let (mut out, mut from) = (Vec::with_capacity(size), 0);
            for (at, v) in new {
                out.extend_from_slice(&large[from..at]);
                out.push(v.clone());
                from = at;
            }
            out.extend_from_slice(&large[from..]);
            out
        }
    })
}

/// `x \ y`
#[inline(never)]
pub fn diff(x: Elems, y: &[Term]) -> Elems {
    if !is_small(y.len(), x.len()) {
        return Arc::new(merge(&x, y, [true, false, false]));
    }
    // Where the elements that go are.
    let gone: Vec<usize> = y.iter().filter_map(|v| place(&x, v).ok()).collect();
    if gone.is_empty() {
        return x;
    }
    Arc::new(match Arc::try_unwrap(x) {
        Ok(mut elems) if gone.len() <= FEW => {
            gone.iter().rev().for_each(|at| drop(elems.remove(*at)));
            elems
        }
        Ok(mut elems) => {
            let (mut at, mut next) = (0, gone.iter().peekable());
            elems.retain(|_| {
                at += 1;
                next.next_if(|gone| **gone + 1 == at).is_none()
            });
            elems
        }
        Err(x) => {
            let (mut out, mut from) = (Vec::with_capacity(x.len() - gone.len()), 0);
            for at in gone {
                out.extend_from_slice(&x[from..at]);
                from = at + 1;
            }
            out.extend_from_slice(&x[from..]);
            out
        }
    })
}

/// One pass over two sets: keeps the elements only in the first, those in both, and those only in the second, as the
/// flags say. The result is ascending and has no duplicates, so it is a set value as it stands (§1.3).
#[inline(never)]
pub fn merge(x: &[Term], y: &[Term], [left, both, right]: [bool; 3]) -> Vec<Term> {
    let (mut i, mut j) = (0, 0);
    let mut out = Vec::new();
    while i < x.len() && j < y.len() {
        match canon_cmp(&x[i], &y[j]) {
            Ordering::Less => {
                if left {
                    out.push(x[i].clone());
                }
                i += 1;
            }
            Ordering::Greater => {
                if right {
                    out.push(y[j].clone());
                }
                j += 1;
            }
            Ordering::Equal => {
                if both {
                    out.push(x[i].clone());
                }
                i += 1;
                j += 1;
            }
        }
    }
    if left {
        out.extend_from_slice(&x[i..]);
    }
    if right {
        out.extend_from_slice(&y[j..]);
    }
    out
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::collections::BTreeSet;

    /// Numbers from a small state (xorshift).
    struct Numbers(u64);

    impl Numbers {
        fn below(&mut self, n: u64) -> u64 {
            self.0 ^= self.0 << 13;
            self.0 ^= self.0 >> 7;
            self.0 ^= self.0 << 17;
            self.0 % n
        }

        fn set(&mut self, size: u64, range: u64) -> BTreeSet<i64> {
            (0..size).map(|_| self.below(range) as i64).collect()
        }
    }

    /// An element with something below it, or an integer: ascending as the numbers do.
    fn element(n: i64, deep: bool) -> Term {
        if deep {
            Term::Tup(vec![Term::int(n), Term::Str(format!("e{n}").into())].into())
        } else {
            Term::int(n)
        }
    }

    fn elements(set: &BTreeSet<i64>, deep: bool) -> Elems {
        Arc::new(set.iter().map(|n| element(*n, deep)).collect())
    }

    /// Every operation gives what it gives on sets of numbers, whether the caller hands over the only reference, keeps one, or
    /// somebody remembers the set; and a set that somebody else holds stays what it is.
    #[test]
    fn the_operations_are_those_on_sets_and_change_nothing_that_is_held() {
        let mut numbers = Numbers(0x9E37_79B9_7F4A_7C15);
        let mut results = [0; 3];
        for round in 0..3000u64 {
            let deep = round % 3 == 0;
            let size = [3, 40, 400][(round % 7 % 3) as usize];
            let (a, b) = (numbers.set(size, 2 * size), numbers.set(1 + round % 29, 2 * size));
            // The large one comes first or second.
            let (a, b) = if round % 5 == 4 { (b, a) } else { (a, b) };
            let one = numbers.below(2 * size) as i64;
            let ops: [(&str, BTreeSet<i64>); 3] = [
                ("insert", a.iter().copied().chain([one]).collect()),
                ("union", a.union(&b).copied().collect()),
                ("diff", a.difference(&b).copied().collect()),
            ];
            for (i, (name, wanted)) in ops.iter().enumerate() {
                for held in ["by nobody", "by another", "weakly"] {
                    let (x, y) = (elements(&a, deep), elements(&b, deep));
                    let (before, others) = (x.as_ptr(), Arc::new(x.to_vec()));
                    let (strong, weak) = match held {
                        "by another" => (Some((x.clone(), y.clone())), None),
                        "weakly" => (None, Some((Arc::downgrade(&x), Arc::as_ptr(&x)))),
                        _ => (None, None),
                    };
                    let result = match *name {
                        "insert" => insert(element(one, deep), x),
                        "union" => union(x, y),
                        _ => diff(x, &y),
                    };
                    let what = format!("round {round}: {name}, held {held}");
                    assert_eq!(result, elements(wanted, deep), "{what}");
                    if let Some((x, y)) = strong {
                        assert_eq!((&x, &y), (&others, &elements(&b, deep)), "{what}");
                    }
                    if let Some((weak, place)) = weak {
                        // It finds the set as it was, or nothing; and nothing else is in its place.
                        match weak.upgrade() {
                            Some(x) => assert_eq!(x, others, "{what}"),
                            None => assert_ne!(Arc::as_ptr(&result), place, "{what}"),
                        }
                    }
                    // Without another owner the elements mostly stay where they are; to add some they may need more room.
                    results[i] += usize::from(held == "by nobody" && result.as_ptr() == before);
                }
            }
        }
        let [inserted, united, less] = results;
        assert!(inserted > 500 && united > 20 && less > 500, "{results:?} sets stayed where they were");
    }
}
