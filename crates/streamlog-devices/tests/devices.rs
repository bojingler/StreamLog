//! The devices that this machine has, against the reference device. A device that cannot
//! be opened is reported and skipped: whether a machine has a GPU is not a property of
//! the code. A device that opens must pass.

use streamlog_devices::{NAMES, check, probe};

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
    assert!(check("rows", 0, 1, 1).is_err());
    assert!(check("abacus", 0, 1, 1).is_err());
    assert!(probe("abacus").is_err());
    assert_eq!(NAMES[0], "cpu");
}

#[test]
fn metal_conforms_where_there_is_a_metal_device() {
    let ran = conforms("metal", 150, 1000);
    // On the machine this is developed on, the device must be there.
    if cfg!(all(target_os = "macos", target_arch = "aarch64")) {
        assert!(ran, "an Apple silicon Mac has a Metal device");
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
