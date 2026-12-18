//! The devices that this machine has, against the reference device. A device that cannot
//! be opened is reported and skipped: whether a machine has a GPU is not a property of
//! the code. A device that opens must pass.

use streamlog_delta::conformance::{self, Rng};
use streamlog_delta::datalog;
use streamlog_delta::{Cores, Cpu};
use streamlog_devices::{
    NAMES, check, cuda_devices, cuda_ordinal, extensions, known, probe, xpu_dense, xpu_members,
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
/// members (the GPUs of this machine included) is the result of `cpu` on generated rules,
/// rounds and inferences included.
#[test]
fn xpu_conforms_and_spreads_ext_over_its_members() {
    let members = xpu_members();
    assert_eq!(members[0], "cores");
    eprintln!("`xpu`: members {members:?}");
    let dense = xpu_dense();
    eprintln!("`xpu`: dense rounds on the first of {dense:?}");
    assert_eq!(dense.last(), Some(&"cores"));
    let checked = members.len() + usize::from(dense.contains(&"ane"));
    match check("xpu", 2026, 50, 1000) {
        Ok(n) => assert_eq!(n, 50 * checked),
        Err(difference) => panic!("`xpu` does not conform: {difference}"),
    }
    for seed in 0..300 {
        let rules = conformance::rules(&mut Rng::new(seed));
        let alone = datalog::evaluate(&Cpu, &rules).unwrap_or_else(|why| panic!("seed {seed}: {why}"));
        assert_eq!(extensions("xpu", &rules), Ok(alone), "seed {seed}: `xpu` differs from `cpu`\n{rules:?}");
    }
}

#[test]
fn xpu_puts_the_products_of_the_dense_plan_on_the_first_device_of_its_order() {
    // A closure over 300 constants, dense enough that `Dense::Auto` takes the plan.
    let rng = &mut Rng::new(300);
    let (edge, path) = (streamlog_core::Symbol::new("edge"), streamlog_core::Symbol::new("path"));
    let mut rules = datalog::Rules::default();
    let rows = (0..300 * 40)
        .map(|_| vec![conformance::constant(rng.below(300)), conformance::constant(rng.below(300))]);
    rules.tables.insert(edge.clone(), rows.collect());
    rules.arity.insert(edge.clone(), 2);
    rules.arity.insert(path.clone(), 2);
    let atom = |p: &streamlog_core::Symbol, a: usize, b: usize| {
        datalog::Atom::new(p, vec![datalog::Slot::Var(a), datalog::Slot::Var(b)])
    };
    rules.rules.push(datalog::Rule { head: atom(&path, 0, 1), body: vec![atom(&edge, 0, 1)] });
    rules
        .rules
        .push(datalog::Rule { head: atom(&path, 0, 2), body: vec![atom(&path, 0, 1), atom(&edge, 1, 2)] });
    let expected =
        datalog::evaluate(&Cpu, &datalog::Rules { dense: datalog::Dense::Never, ..rules.clone() }).unwrap();
    let found = extensions("xpu", &rules).unwrap();
    assert_eq!(found, expected);
    let dense = found.components.iter().find_map(|c| c.dense.clone()).expect("the dense plan is taken");
    let first = xpu_dense()[0];
    eprintln!("`xpu`: the products at n = {} on {}", dense.n, dense.products);
    if first != "ane" {
        assert_eq!(dense.products, first);
    }
}
