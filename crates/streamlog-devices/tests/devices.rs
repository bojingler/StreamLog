//! The devices that this machine has, against the reference device. A device that cannot
//! be opened is reported and skipped: whether a machine has a GPU is not a property of
//! the code. A device that opens must pass.

use std::sync::Arc;
use streamlog_core::{Symbol, Table};
use streamlog_delta::conformance::{self, Rng, constant};
use streamlog_delta::datalog::{self, Atom, Rule, Rules, Slot};
use streamlog_delta::{Cores, Cpu, Pace, Work};
use streamlog_devices::{
    Measured, NAMES, check, check_large_plan, cuda_devices, cuda_ordinal, extensions, known, probe, usable,
    xpu_batches, xpu_dense, xpu_extensions, xpu_members, xpu_rounds,
};

/// Runs the conformance tests on the device if the machine has it. Returns whether it ran.
fn conforms(name: &str, rounds: usize, most: usize) -> bool {
    match probe(name) {
        Err(why) => {
            eprintln!("`{name}` is not available here and was not tested: {why}");
            false
        }
        Ok(what) => {
            eprintln!("`{name}`: {what}");
            match check(name, 2026, rounds, most) {
                Ok(n) => assert_eq!(n, rounds),
                Err(difference) => panic!("`{name}` does not conform: {difference}"),
            }
            true
        }
    }
}

#[test]
fn the_devices_without_hardware_always_run() {
    assert!(conforms("cpu", 100, 1000));
    assert!(conforms("host", 100, 1000));
    assert!(conforms("cores", 100, 1000));
    assert!(check("rows", 0, 1, 1).is_err());
    assert!(check("abacus", 0, 1, 1).is_err());
    assert!(probe("abacus").is_err());
    assert_eq!(NAMES[0], "cpu");
}

/// `cores` hands the parts of its steps to the pool of the process. With parts of a single
/// element, every step of every primitive is cut into as many parts as there are threads,
/// and its results must still be those of `cpu`.
#[test]
fn cores_conforms_on_the_pool_with_every_step_cut_into_parts() {
    let pooled = Cores::with_workers(16, 1, streamlog_devices::pool::pool());
    assert_eq!(conformance::check(&pooled, 2026, 60, 3000), Ok(60));
    let few = Cores::with_workers(3, 7, std::sync::Arc::new(streamlog_devices::pool::Pool::new(2)));
    assert_eq!(conformance::check(&few, 7, 60, 3000), Ok(60));
}

#[test]
fn metal_conforms_where_there_is_a_metal_device() {
    let ran = conforms("metal", 150, 1000);
    // On the machine this is developed on, the device must be there; a Mac of GitHub's
    // runners is a virtual machine and may have no GPU.
    if cfg!(all(target_os = "macos", target_arch = "aarch64")) && std::env::var_os("GITHUB_ACTIONS").is_none()
    {
        assert!(ran, "an Apple silicon Mac has a Metal device");
    }
}

#[test]
fn ane_conforms_where_there_is_a_neural_engine() {
    let ran = conforms("ane", 60, 1000);
    // The machines this is developed on have one (Apple silicon, macOS 14.4 or later); a
    // Mac of GitHub's runners is a virtual machine and has none.
    if cfg!(all(target_os = "macos", target_arch = "aarch64")) && std::env::var_os("GITHUB_ACTIONS").is_none()
    {
        assert!(ran, "an Apple silicon Mac has a Neural Engine");
    }
}

#[test]
fn opencl_conforms_where_the_system_has_opencl() {
    conforms("opencl", 150, 1000);
}

#[test]
fn cuda_conforms_where_there_is_a_cuda_device_and_says_so_where_there_is_none() {
    let ran = conforms("cuda", 150, 1000);
    if cfg!(target_os = "macos") {
        // No Mac has a CUDA driver: the device must say that it cannot be opened, and why.
        assert!(!ran);
        let why = probe("cuda").unwrap_err();
        assert!(why.contains("the CUDA driver is not installed"), "{why}");
        assert!(check("cuda", 0, 1, 1).is_err());
    }
}

/// A machine with several NVIDIA GPUs has a CUDA device for each: `cuda` is the first,
/// `cuda:1`, `cuda:2`, … the others, and each conforms on its own. The names are known
/// everywhere; a GPU the machine does not have cannot be opened.
#[test]
fn every_cuda_gpu_is_a_device_of_its_own() {
    assert_eq!(cuda_ordinal("cuda"), Some(0));
    assert_eq!(cuda_ordinal("cuda:2"), Some(2));
    assert_eq!(cuda_ordinal("cuda:0"), None);
    assert!(known("cuda:1") && known("cuda:15") && !known("cuda:16") && !known("cuda:x"));
    let here = cuda_devices();
    eprintln!("CUDA devices here: {here:?}");
    if cfg!(target_os = "macos") {
        assert!(here.is_empty());
    }
    for (ordinal, name) in here.iter().enumerate() {
        assert_eq!(cuda_ordinal(name), Some(ordinal));
        assert!(conforms(name, 150, 1000), "`{name}` is listed but does not open");
        assert!(xpu_members().contains(name), "`{name}` is not a member of `xpu`");
    }
    let absent = streamlog_devices::CUDA_DEVICES[here.len()];
    assert!(probe(absent).is_err(), "`{absent}` opens, but the driver reports {} GPUs", here.len());
}

/// `xpu`: the check runs on each member, and `ext(p)` with its components spread over the
/// members (the GPUs of this machine included), and moving between them after their rounds, is
/// the result of `cpu` on generated rules, rounds and inferences included.
#[test]
fn xpu_conforms_and_spreads_ext_over_its_members() {
    let members = xpu_members();
    assert_eq!(members[0], "cores");
    eprintln!("`xpu`: members {members:?}");
    // OpenCL is a member only for a GPU that no other member has.
    if let Ok(opencl) = probe("opencl") {
        let others = ["metal"].into_iter().chain(cuda_devices());
        let again = others.filter_map(|name| probe(name).ok()).any(|gpu| gpu == opencl);
        assert_eq!(members.contains(&"opencl"), !again, "{opencl}");
    }
    let dense = xpu_dense();
    eprintln!("`xpu`: dense rounds on the fastest of {dense:?}");
    assert_eq!(dense[0], "cores");
    let checked = members.len() + usize::from(dense.contains(&"ane"));
    match check("xpu", 2026, 50, 1000) {
        Ok(n) => assert_eq!(n, 50 * checked),
        Err(difference) => panic!("`xpu` does not conform: {difference}"),
    }
    // Each member has a larger fixed part than the one before it and takes less for a row: the
    // first is the cheapest for a row or two, the last for many.
    let paces: Vec<(&str, Arc<Pace>)> = members
        .iter()
        .enumerate()
        .map(|(i, m)| {
            (*m, Arc::new(Pace::measured(&[(0, 2.0 * i as f64), (8, 2.0 * i as f64 + 8.0 / (1 + i) as f64)])))
        })
        .collect();
    let mut ended = vec![0; members.len()];
    let mut moves = 0;
    for seed in 0..300 {
        let rules = conformance::rules(&mut Rng::new(seed));
        let alone = datalog::evaluate(&Cpu, &rules).unwrap_or_else(|why| panic!("seed {seed}: {why}"));
        assert_eq!(extensions("xpu", &rules).as_ref(), Ok(&alone), "seed {seed}: `xpu` differs from `cpu`");
        let spread = xpu_extensions(&paces, &rules);
        assert_eq!(
            spread,
            Ok(alone),
            "seed {seed}: spread over the members it differs from `cpu`\n{rules:?}"
        );
        for c in &spread.unwrap().components {
            ended[c.site] += 1;
            moves += c.moves.len();
        }
    }
    eprintln!("`xpu`: components that ended on each member {ended:?}; {moves} moves");
    if members.len() > 1 {
        assert!(ended.iter().all(|n| *n > 0) && moves > 20, "{ended:?}, {moves} moves");
    }
}

/// The closure of a random graph.
fn closure(nodes: usize, edges: usize) -> Rules {
    let rng = &mut Rng::new(nodes as u64);
    let (edge, path) = (Symbol::new("edge"), Symbol::new("path"));
    let atom = |p: &Symbol, a, b| Atom::new(p, vec![Slot::Var(a), Slot::Var(b)]);
    let rows = (0..edges).map(|_| vec![constant(rng.below(nodes)), constant(rng.below(nodes))]);
    Rules {
        tables: [(edge.clone(), Table::from(rows.collect::<Vec<_>>()).into())].into(),
        arity: [(edge.clone(), 2), (path.clone(), 2)].into(),
        rules: vec![
            Rule { head: atom(&path, 0, 1), body: vec![atom(&edge, 0, 1)] },
            Rule { head: atom(&path, 0, 2), body: vec![atom(&edge, 0, 1), atom(&path, 1, 2)] },
        ],
        ..Rules::default()
    }
}

/// What `xpu` measured of its members: a time for every size, and a closure that is too large
/// to be left to `cores` without a question is the one of `cpu`, wherever its rounds ran.
#[test]
fn xpu_measures_its_members_and_computes_a_large_closure() {
    assert_eq!(usable("xpu"), Ok(()));
    assert!(usable("abacus").is_err());
    for (what, fit) in [("rounds", xpu_rounds()), ("batches", xpu_batches())] {
        let names: Vec<&str> = fit.members.iter().map(|m| m.name).collect();
        assert_eq!(names, xpu_members(), "{what}: a member could not be measured");
        for Measured { name, points, pace } in &fit.members {
            eprintln!("`{name}`, {what}: {points:?}; {:.3} s for all", fit.seconds);
            assert!(points.len() >= 2 && points.iter().all(|(_, s)| s.is_finite() && *s > 0.0));
            assert!(points.windows(2).all(|p| p[0].0 < p[1].0));
            // Beside other work the larger sizes may have been measured as the faster ones, and then
            // the line is level.
            assert!(pace.alone(Work::rows(1 << 24)) >= pace.alone(Work::rows(1)));
            assert!(pace.carries(1 << 20) > 0.0);
        }
    }
    let rules = closure(300, 750);
    let alone = datalog::evaluate(&Cpu, &rules).unwrap();
    assert!(alone.ext.values().any(|rows| rows.len() > 1 << 15));
    let found = extensions("xpu", &rules).unwrap();
    assert_eq!(found, alone);
    eprintln!("`xpu`: the closure of 750 edges moved {:?}", found.components[0].moves);
}

#[test]
fn xpu_gives_the_products_of_the_dense_plan_to_its_devices() {
    // A closure over 600 constants with so many arcs that each constant reaches every other: every
    // pair is joined once with the arcs that go on from it. `Dense::Auto` takes the plan, and the
    // products have enough bits for a device.
    let n = 600;
    let rng = &mut Rng::new(n as u64);
    let (edge, path) = (Symbol::new("edge"), Symbol::new("path"));
    let atom = |p: &Symbol, a, b| Atom::new(p, vec![Slot::Var(a), Slot::Var(b)]);
    let mut arcs: Vec<_> = (0..n * n / 3).map(|_| (rng.below(n), rng.below(n))).collect();
    arcs.sort_unstable();
    arcs.dedup();
    let rows = arcs.iter().map(|(a, b)| vec![constant(*a), constant(*b)]);
    let mut rules = Rules {
        tables: [(edge.clone(), Table::from(rows.collect::<Vec<_>>()).into())].into(),
        arity: [(edge.clone(), 2), (path.clone(), 2)].into(),
        ..Rules::default()
    };
    rules.rules.push(Rule { head: atom(&path, 0, 1), body: vec![atom(&edge, 0, 1)] });
    rules.rules.push(Rule { head: atom(&path, 0, 2), body: vec![atom(&path, 0, 1), atom(&edge, 1, 2)] });
    let found = extensions("xpu", &rules).unwrap();
    let rows = &found.ext[&path];
    assert_eq!((rows.len(), found.inferences), (n * n, ((n + 1) * arcs.len()) as u64));
    for i in (0..n * n).step_by(601).chain([n * n - 1]) {
        let row = [0, 1].map(|w| rows.constant(i, w).into_owned());
        assert_eq!(row, [constant(i / n), constant(i % n)], "row {i}");
    }
    let dense = found.components.iter().find_map(|c| c.dense.clone()).expect("the dense plan is taken");
    eprintln!("`xpu`: the products at n = {} on {}", dense.n, dense.products);
    let devices = xpu_dense();
    assert!(dense.products.split(", ").all(|d| devices.contains(&d)), "{} of {devices:?}", dense.products);
}

/// A plan whose result is known, on every device there is: of a million pairs, and that one
/// that no buffer can hold is refused.
#[test]
fn a_plan_of_many_requests_gives_what_is_known() {
    for name in ["cpu", "cores", "metal", "opencl", "cuda"] {
        match probe(name) {
            Err(why) => eprintln!("`{name}` is not available here and was not tested: {why}"),
            Ok(_) => {
                assert_eq!(check_large_plan(name, 1_000_000), Ok(()), "`{name}`");
                assert!(check_large_plan(name, 1 << 32).is_err(), "`{name}`");
            }
        }
    }
}

/// The same with as many pairs as `STREAMLOG_PAIRS` says, on the device that `STREAMLOG_DEVICE`
/// names. It takes 8 bytes of the device's memory for each pair: 2³¹ need 16 GiB.
#[test]
#[ignore = "takes the memory of a whole GPU"]
fn a_plan_as_large_as_asked_for_gives_what_is_known() {
    let name = std::env::var("STREAMLOG_DEVICE").expect("STREAMLOG_DEVICE names a device");
    let pairs = std::env::var("STREAMLOG_PAIRS").ok().and_then(|n| n.parse().ok()).expect("STREAMLOG_PAIRS");
    let started = std::time::Instant::now();
    let found = check_large_plan(&name, pairs);
    eprintln!("`{name}`, {pairs} pairs: {found:?}, {:.1} s", started.elapsed().as_secs_f64());
    found.unwrap();
}

/// `p(X, Y) :- u(X), u(Y)` and `p(X, Y) :- p(Y, X)` over as many numbers as `STREAMLOG_SIDE`
/// says, on the device that `STREAMLOG_DEVICE` names: the square of so many rows, in their order,
/// and a second round that sorts them all again and finds nothing new. 32,768 make 2³⁰ rows,
/// three quarters of what a table can hold.
#[test]
#[ignore = "takes about 100 GB of memory for 2³⁰ rows"]
fn a_relation_as_large_as_asked_for_is_what_is_known() {
    let name = std::env::var("STREAMLOG_DEVICE").expect("STREAMLOG_DEVICE names a device");
    let side: usize =
        std::env::var("STREAMLOG_SIDE").ok().and_then(|n| n.parse().ok()).expect("STREAMLOG_SIDE");
    let (u, p) = (Symbol::new("u"), Symbol::new("p"));
    let atom = |q: &Symbol, args: &[usize]| Atom::new(q, args.iter().map(|x| Slot::Var(*x)).collect());
    let mut rules = Rules::default();
    rules
        .tables
        .insert(u.clone(), Table::from((0..side).map(|i| vec![constant(i)]).collect::<Vec<_>>()).into());
    rules.arity.extend([(u.clone(), 1), (p.clone(), 2)]);
    rules.rules.push(Rule { head: atom(&p, &[0, 1]), body: vec![atom(&u, &[0]), atom(&u, &[1])] });
    rules.rules.push(Rule { head: atom(&p, &[0, 1]), body: vec![atom(&p, &[1, 0])] });
    let started = std::time::Instant::now();
    let found = extensions(&name, &rules);
    let seconds = started.elapsed().as_secs_f64();
    match found {
        Err(why) => panic!("`{name}`: {why}, {seconds:.1} s"),
        Ok(found) => {
            let rows = &found.ext[&p];
            eprintln!("`{name}`: {} rows, {seconds:.1} s", rows.len());
            assert_eq!(rows.len(), side * side);
            for i in (0..rows.len()).step_by(1009).chain([rows.len() - 1]) {
                let row = [0, 1].map(|w| rows.constant(i, w).into_owned());
                assert_eq!(row, [constant(i / side), constant(i % side)], "row {i}");
            }
        }
    }
}
