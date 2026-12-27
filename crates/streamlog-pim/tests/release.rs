//! Releasing a value takes no memory to speak of. What the count says does not show that: the cells of a list give back
//! more than a stack of its elements takes. But the system's allocator keeps them, so the process would grow. A process
//! of its own, since its size is looked at.

use streamlog_core::{Ctor, Symbol, Term};
use streamlog_memory::{Counting, in_use};

#[global_allocator]
static MEMORY: Counting = Counting;

fn ctor(name: &str, args: Vec<Term>) -> Term {
    Term::Ctor(Ctor { name: Symbol::new(name), idx: 0 }, args.into())
}

/// The most memory that the process had, in KiB, since `forget`; where the system says it in a file.
fn most() -> Option<usize> {
    let status = std::fs::read_to_string("/proc/self/status").ok()?;
    let line = status.lines().find_map(|line| line.strip_prefix("VmHWM:"))?;
    line.split_whitespace().next()?.parse().ok()
}

/// The most is what there is now.
fn forget() -> bool {
    std::fs::write("/proc/self/clear_refs", "5").is_ok()
}

/// Drops the term, which has some 200,000 elements.
fn release(what: &str, term: Term) {
    let there = forget();
    let (before, most_before) = (in_use(), most());
    drop(term);
    assert!(in_use() < before / 2, "{what}: {before} bytes, then {}", in_use());
    // A stack of the elements would have 56 bytes for each, 11 MB in all.
    if let (true, Some(before), Some(after)) = (there, most_before, most()) {
        assert!(after < before + 4096, "{what}: the process grew from {before} KiB to {after} KiB");
    }
}

#[test]
fn a_large_value_is_released_without_further_memory() {
    const N: i64 = 200_000;
    let int = Term::int;
    let pair = |i: i64| ctor("pair", vec![int(i), int(i + 1)]);
    let nil = || ctor("nil", vec![]);
    let list =
        |element: &dyn Fn(i64) -> Term| (0..N).fold(nil(), |rest, i| ctor("cons", vec![element(i), rest]));
    release("a list of numbers", list(&int));
    release("a list of pairs", list(&pair));
    release("a list of lists", list(&|i| ctor("cons", vec![pair(i), ctor("cons", vec![pair(i), nil()])])));
    release("a set of pairs", Term::set((0..N).map(pair).collect()));
    release(
        "a list that grows to the left",
        (0..N).fold(int(0), |rest, i| ctor("snoc", vec![rest, pair(i)])),
    );
    // The parts that somebody else has stay.
    let shared = pair(0);
    release("a list of one pair", list(&|_| shared.clone()));
    assert_eq!(shared, pair(0));
}
