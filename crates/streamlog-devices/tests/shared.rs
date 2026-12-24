//! GPUs that share the memory of the machine say how much of it they may still take. In a process
//! of its own, whose memory limit no other test sees and whose devices no other test uses.
#![cfg(any(unix, windows))]

use streamlog_delta::parallel::Launcher;

/// The memory limit bounds the room, a buffer takes its size from it while it lives, and without a
/// limit the room is that of the device. `false` for a device with memory of its own.
fn shares<L: Launcher>(device: &L) -> bool {
    const MIB: usize = 1 << 20;
    streamlog_memory::set_limit(None);
    let Some(most) = device.room() else { return false };
    assert!((1024 * MIB..1 << 44).contains(&most), "{}: {} MiB", device.name(), most / MIB);

    // Nothing is counted in this process: seven eighths of the limit are left.
    streamlog_memory::set_limit(Some(1024 * MIB));
    let left = |expected: usize| {
        let room = device.room().expect("it shares the memory still");
        // The device may hold a little for itself.
        assert!((expected - 32 * MIB..=expected).contains(&room), "{}: {} MiB", device.name(), room / MIB);
    };
    left(896 * MIB);
    let first = device.alloc(64 * MIB).expect("256 MiB");
    left(640 * MIB);
    let second = device.upload(&vec![7; 16 * MIB]).expect("64 MiB");
    left(576 * MIB);
    drop(first);
    left(832 * MIB);
    drop(second);
    left(896 * MIB);

    // More is held than the limit leaves.
    let large = device.alloc(64 * MIB).expect("256 MiB");
    streamlog_memory::set_limit(Some(128 * MIB));
    assert_eq!(device.room(), Some(0), "{}", device.name());
    drop(large);
    streamlog_memory::set_limit(None);
    let again = device.room().expect("it shares the memory still");
    assert!(again.abs_diff(most) < 32 * MIB, "{}: {again} of {most} bytes", device.name());
    true
}

#[test]
fn a_gpu_that_shares_the_memory_of_the_machine_says_what_is_left() {
    // On the machines this is developed on, both are there; a Mac of GitHub's runners is a virtual
    // machine and may have no GPU.
    let there = cfg!(all(target_os = "macos", target_arch = "aarch64"))
        && std::env::var_os("GITHUB_ACTIONS").is_none();
    #[cfg(target_os = "macos")]
    match streamlog_devices::metal::Metal::open() {
        Ok(metal) => assert!(shares(&metal) || !there, "Apple silicon shares its memory"),
        Err(why) => assert!(!there, "{why}"),
    }
    match streamlog_devices::opencl::OpenCl::open() {
        Ok(opencl) => assert!(shares(&opencl) || !there, "Apple silicon shares its memory"),
        Err(why) => assert!(!there, "{why}"),
    }
}
