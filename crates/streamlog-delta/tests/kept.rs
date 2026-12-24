//! What is kept for relation instances ([`streamlog_delta::Cache`]): one instance is computed
//! by one thread, outside the lock; who needs it waits, everybody else goes on; and what is kept
//! aside stays within its bound.

use std::sync::atomic::{AtomicUsize, Ordering::SeqCst};
use std::sync::mpsc::{Receiver, Sender, channel};
use std::time::Duration;
use streamlog_core::{Symbol, Term};
use streamlog_delta::conformance::constant;
use streamlog_delta::{Cache, Instance, Kept};

const WATCH: Duration = Duration::from_secs(60);
/// How long a thread that must wait is watched to see that it does.
const PATIENCE: Duration = Duration::from_millis(100);

fn inst(p: &str, i: usize) -> Instance {
    (Symbol::new(p), vec![constant(i)])
}

/// Asks for `of`, whose computation tells `begun`, waits for `go`, and keeps `n` for each of
/// `makes`, itself among them.
fn slowly(
    cache: &Cache<usize>,
    of: &Instance,
    makes: &[Instance],
    begun: Sender<()>,
    go: Receiver<Result<usize, String>>,
) -> Result<usize, String> {
    cache.ask(
        of,
        || Ok(((), makes.to_vec())),
        |(), claim| {
            begun.send(()).unwrap();
            let n = go.recv_timeout(WATCH).unwrap()?;
            for i in makes {
                claim.keep(i, n, (i != of).then_some(1));
            }
            Ok(n)
        },
    )
}

/// Asks for `of`, computed as `n` at once unless it is there.
fn quickly(cache: &Cache<usize>, of: &Instance, n: usize) -> Result<usize, String> {
    let plan = || Ok(((), vec![of.clone()]));
    cache.ask(of, plan, |(), claim| {
        claim.keep(of, n, None);
        Ok(n)
    })
}

#[test]
fn an_instance_is_computed_outside_the_lock_and_once() {
    let cache = &Cache::new(usize::MAX);
    let (p, q, r) = (inst("p", 0), inst("q", 0), inst("r", 0));
    std::thread::scope(|s| {
        let (begun, has_begun) = channel();
        let (go, goes) = channel();
        let (p, q, r) = (&p, &q, &r);
        let first = s.spawn(move || slowly(cache, p, &[p.clone(), q.clone()], begun, goes));
        has_begun.recv_timeout(WATCH).unwrap();
        // While `p` and with it `q` are computed, another instance is not held up.
        let (tell, told) = channel();
        let other = tell.clone();
        s.spawn(move || other.send(("r", quickly(cache, r, 7))).unwrap());
        assert_eq!(told.recv_timeout(WATCH), Ok(("r", Ok(7))));
        // Who asks for one of the two waits, and gets what the first thread made.
        for i in [p, q] {
            let tell = tell.clone();
            s.spawn(move || tell.send(("p or q", quickly(cache, i, 8))).unwrap());
        }
        assert!(told.recv_timeout(PATIENCE).is_err(), "nobody waited for the first thread");
        go.send(Ok(5)).unwrap();
        for _ in 0..2 {
            assert_eq!(told.recv_timeout(WATCH), Ok(("p or q", Ok(5))));
        }
        assert_eq!(first.join().unwrap(), Ok(5));
    });
    assert_eq!(cache.len(), 3);
}

/// A computation that needs an instance that another one is making waits for that instance, and
/// not for the rest; then it reads it.
#[test]
fn who_needs_a_part_of_a_computation_waits_for_that_part() {
    let cache = &Cache::new(usize::MAX);
    let (p, q, part) = (inst("p", 0), inst("q", 0), inst("part", 0));
    std::thread::scope(|s| {
        let (p, q, part) = (&p, &q, &part);
        let (begun, has_begun) = channel();
        let (go, goes) = channel::<()>();
        let first = s.spawn(move || {
            let plan = || Ok(((), vec![p.clone(), part.clone()]));
            cache.ask(p, plan, |(), claim| {
                for step in 0..2 {
                    begun.send(()).unwrap();
                    goes.recv_timeout(WATCH).unwrap();
                    let (i, n) = [(part, 1), (p, 2)][step];
                    claim.keep(i, n, (step == 0).then_some(1));
                }
                Ok(2)
            })
        });
        has_begun.recv_timeout(WATCH).unwrap();
        let (tell, told) = channel();
        s.spawn(move || {
            // `q` is made from the part: from the one that is there, or else from its own.
            let plan = || {
                let there = cache.read(part);
                let makes = if there.is_some() { vec![q.clone()] } else { vec![q.clone(), part.clone()] };
                Ok((there, makes))
            };
            let made = cache.ask(q, plan, |there, claim| {
                let n = 10 + there.ok_or("the part was not there")?;
                claim.keep(q, n, None);
                Ok(n)
            });
            tell.send(made).unwrap();
        });
        assert!(told.recv_timeout(PATIENCE).is_err(), "`q` did not wait for its part");
        go.send(()).unwrap();
        // `p` itself is still being computed.
        has_begun.recv_timeout(WATCH).unwrap();
        assert_eq!(told.recv_timeout(WATCH), Ok(Ok(11)));
        go.send(()).unwrap();
        assert_eq!(first.join().unwrap(), Ok(2));
    });
}

/// What was kept while a plan was made is read and not computed again: the plan is made anew.
#[test]
fn a_plan_that_is_out_of_date_is_made_again() {
    let cache = &Cache::new(usize::MAX);
    let (q, part) = (inst("q", 0), inst("part", 0));
    let plans = AtomicUsize::new(0);
    let plan = || {
        let there = cache.read(&part);
        if plans.fetch_add(1, SeqCst) == 0 {
            // Another request comes first, after this plan has looked.
            assert_eq!(quickly(cache, &part, 1), Ok(1));
        }
        let makes = if there.is_some() { vec![q.clone()] } else { vec![q.clone(), part.clone()] };
        Ok((there, makes))
    };
    let made = cache.ask(&q, plan, |there, claim| {
        let n = 10 + there.ok_or("the part is computed a second time")?;
        claim.keep(&q, n, None);
        Ok(n)
    });
    assert_eq!((made, plans.load(SeqCst), cache.len()), (Ok(11), 2, 2));
}

/// A computation that fails or panics gives back what it had claimed: whoever waited computes
/// for itself.
#[test]
fn a_computation_that_fails_holds_nobody_up() {
    let p = inst("p", 0);
    for panics in [false, true] {
        let cache = &Cache::new(usize::MAX);
        std::thread::scope(|s| {
            let p = &p;
            let (begun, has_begun) = channel();
            let (go, goes) = channel();
            let first = s.spawn(move || slowly(cache, p, std::slice::from_ref(p), begun, goes));
            has_begun.recv_timeout(WATCH).unwrap();
            let (tell, told) = channel();
            s.spawn(move || tell.send(quickly(cache, p, 9)).unwrap());
            assert!(told.recv_timeout(PATIENCE).is_err());
            if panics {
                drop(go);
                assert!(first.join().is_err(), "the thread panics when nobody tells it to go on");
            } else {
                go.send(Err("the device failed".into())).unwrap();
                assert_eq!(first.join().unwrap(), Err("the device failed".into()));
            }
            assert_eq!(told.recv_timeout(WATCH), Ok(Ok(9)));
        });
    }
}

/// What no request asked for is kept up to a size, the last read ones; what a request asked for
/// stays, whatever its size.
#[test]
fn what_is_kept_aside_has_a_bound() {
    let mut kept: Kept<usize> = Kept::default();
    kept.insert(&inst("asked", 0), 0, None);
    for i in 1..=4 {
        kept.insert(&inst("aside", i), i, Some(10));
    }
    assert_eq!(kept.trim(40), Vec::<usize>::new());
    // The first is read again, so the second and the third are the oldest.
    assert_eq!(kept.read(&inst("aside", 1)), Some(&1));
    let mut gone = kept.trim(25);
    gone.sort_unstable();
    assert_eq!((gone, kept.len()), (vec![2, 3], 3));
    // One that a request asks for later is not aside any more.
    assert_eq!(kept.ask(&inst("aside", 4)), Some(&4));
    assert_eq!(kept.trim(0), vec![1]);
    assert_eq!(kept.trim(0), Vec::<usize>::new());
    assert_eq!(kept.ask(&inst("asked", 0)), Some(&0));
    assert_eq!(kept.len(), 2);

    // Through the cache, whose bound is 25: the instance asked for stays, and two of the others.
    let cache = Cache::new(25);
    let others: Vec<Instance> = (0..4).map(|i| inst("aside", i)).collect();
    let root = inst("asked", 0);
    let makes: Vec<Instance> = others.iter().chain([&root]).cloned().collect();
    let computed = AtomicUsize::new(0);
    let asked = cache.ask(
        &root,
        || Ok(((), makes.clone())),
        |(), claim| {
            computed.fetch_add(1, SeqCst);
            for i in &others {
                claim.keep(i, 1, Some(10));
            }
            claim.keep(&root, 2, None);
            Ok(2)
        },
    );
    assert_eq!((asked, cache.len(), computed.load(SeqCst)), (Ok(2), 3, 1));
    assert_eq!((cache.read(&others[0]), cache.read(&others[3])), (None, Some(1)));
}

/// An instance goes when no task holds one of its sets, and only then.
#[test]
fn an_instance_goes_with_any_of_its_sets() {
    let set = |i: usize| Term::set(vec![constant(i)]);
    let mut kept: Kept<usize> = Kept::default();
    let (s, t) = (set(1), set(2));
    let of = |sets: &[&Term]| -> Instance { (Symbol::new("p"), sets.iter().map(|s| (*s).clone()).collect()) };
    kept.insert(&of(&[&s, &t]), 0, None);
    kept.insert(&of(&[&s]), 1, Some(5));
    kept.insert(&of(&[]), 2, Some(5));
    assert_eq!(kept.release(), Vec::<usize>::new());
    // An equal set of another task reads the second one, and keeps it alive when `s` is gone.
    let equal = set(1);
    assert_eq!(kept.read(&of(&[&equal])), Some(&1));
    drop(s);
    assert_eq!(kept.release(), vec![0]);
    drop(equal);
    assert_eq!(kept.release(), vec![1]);
    assert_eq!((kept.release(), kept.len()), (Vec::new(), 1), "one without sets stays");
    drop(t);
}
