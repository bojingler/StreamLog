//! How many threads of the machine a process may use at once.

use std::sync::OnceLock;

/// The number of threads that this process can run at the same time, at least one; asked of the system
/// once. It is what the standard library says, but for Windows: there the library counts one processor
/// group, 64 threads at most, although since Windows 11 a process runs on all groups by default, and it
/// overlooks that a process may be bound to a part of its group.
pub fn processors() -> usize {
    static FOUND: OnceLock<usize> = OnceLock::new();
    *FOUND.get_or_init(|| {
        let library = std::thread::available_parallelism().map_or(1, |n| n.get());
        #[cfg(windows)]
        let library = windows::processors().unwrap_or(library);
        library
    })
}

/// What a process may use on Windows, from what the system says: the threads of its group that it is
/// bound to, all threads of its group, the threads of all groups, and the build of the system.
/// A process that is bound to a part of its group has only that part; one that is not has every group
/// since build 20348 (Windows Server 2022, and Windows 11 after it), and before that its own.
#[cfg_attr(not(windows), allow(dead_code))]
fn of_windows(bound: usize, group: usize, all: u32, build: u32) -> Option<usize> {
    let (mine, whole) = (bound.count_ones() as usize, group.count_ones() as usize);
    let free = bound == group;
    // No mask: the process has bound threads of its own to several groups, so it uses them all.
    let several = whole == 0 || (free && build >= 20348);
    let found = if several { (all as usize).max(whole) } else { mine };
    (found > 0).then_some(found)
}

#[cfg(windows)]
mod windows {
    use std::ffi::c_void;

    const ALL_PROCESSOR_GROUPS: u16 = 0xFFFF;

    #[link(name = "kernel32")]
    unsafe extern "system" {
        fn GetCurrentProcess() -> *mut c_void;
        fn GetProcessAffinityMask(process: *mut c_void, mine: *mut usize, system: *mut usize) -> i32;
        fn GetActiveProcessorCount(group: u16) -> u32;
    }

    /// `OSVERSIONINFOW`.
    #[repr(C)]
    struct Version {
        size: u32,
        major: u32,
        minor: u32,
        build: u32,
        platform: u32,
        service_pack: [u16; 128],
    }

    #[link(name = "ntdll")]
    unsafe extern "system" {
        fn RtlGetVersion(version: *mut Version) -> i32;
    }

    pub fn processors() -> Option<usize> {
        let (mut bound, mut group) = (0, 0);
        // SAFETY: the handle is the one that always means the process itself, and both pointers are to
        // integers of the size of a pointer that live until the call returns.
        let known = unsafe { GetProcessAffinityMask(GetCurrentProcess(), &mut bound, &mut group) } != 0;
        // SAFETY: the function takes a number and returns one.
        let all = unsafe { GetActiveProcessorCount(ALL_PROCESSOR_GROUPS) };
        let size = size_of::<Version>() as u32;
        let mut version = Version { size, major: 0, minor: 0, build: 0, platform: 0, service_pack: [0; 128] };
        // SAFETY: the pointer is to a structure of the layout that the function writes, with its size in it.
        let read = unsafe { RtlGetVersion(&mut version) } == 0;
        if !known {
            return None;
        }
        super::of_windows(bound, group, all, if read { version.build } else { 0 })
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn a_process_has_at_least_one_thread_and_the_answer_stays() {
        assert!(processors() >= 1);
        assert_eq!(processors(), processors());
    }

    #[test]
    fn a_process_under_windows_has_all_groups_its_group_or_what_it_is_bound_to() {
        let whole = usize::MAX;
        let bits = usize::BITS as usize;
        // Two groups: all threads since the build that lets a process run on every group.
        assert_eq!(of_windows(whole, whole, 128, 22631), Some(128));
        assert_eq!(of_windows(whole, whole, 128, 20348), Some(128));
        assert_eq!(of_windows(whole, whole, 128, 19045), Some(bits));
        // Bound to eight threads of its group, on any build.
        assert_eq!(of_windows(0xFF, whole, 128, 22631), Some(8));
        assert_eq!(of_windows(0xFF, whole, 128, 19045), Some(8));
        // One group of twelve threads.
        assert_eq!(of_windows(0xFFF, 0xFFF, 12, 22631), Some(12));
        // Threads bound to several groups by the program itself: no mask is told.
        assert_eq!(of_windows(0, 0, 128, 19045), Some(128));
        // Nothing is known.
        assert_eq!(of_windows(0, 0, 0, 0), None);
        assert_eq!(of_windows(whole, whole, 0, 22631), Some(bits));
    }
}
