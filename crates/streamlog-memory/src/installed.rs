//! How much memory a process may use of its machine.

/// The bytes of memory that the machine has, or that the process was given of them if that is less: on Linux the limits
/// of its control group and of those above, which is how a container is bounded. `None` where the system says nothing.
///
/// It is not what is free now: that changes from moment to moment, and a program is to meet the same limit on every
/// run.
pub fn installed() -> Option<usize> {
    let bytes = system::installed().filter(|bytes| *bytes > 0)?;
    Some(usize::try_from(bytes).unwrap_or(usize::MAX))
}

/// What Linux says, by the texts of its files: the memory of the machine (`/proc/meminfo`), and the limits of the
/// control groups of the process (`/proc/self/cgroup`) in the hierarchy of version 2 or of version 1. A process in a
/// container may see the names that its groups have outside, and only its own group's files; so the root of the
/// hierarchy is looked at in any case.
#[cfg_attr(not(target_os = "linux"), allow(dead_code))]
fn of_linux(read: impl Fn(&str) -> Option<String>) -> Option<u64> {
    let meminfo = read("/proc/meminfo")?;
    let total = meminfo.lines().find_map(|line| {
        let kib = line.strip_prefix("MemTotal:")?.trim().strip_suffix("kB")?;
        kib.trim().parse::<u64>().ok()?.checked_mul(1024)
    })?;
    let mut least = total;
    for group in read("/proc/self/cgroup").unwrap_or_default().lines() {
        // `0::/path` in version 2, `5:memory:/path` in version 1.
        let mut parts = group.splitn(3, ':');
        let (Some(_), Some(controllers), Some(mut path)) = (parts.next(), parts.next(), parts.next()) else {
            continue;
        };
        let (root, file) = if controllers.is_empty() {
            ("/sys/fs/cgroup", "memory.max")
        } else if controllers.split(',').any(|c| c == "memory") {
            ("/sys/fs/cgroup/memory", "memory.limit_in_bytes")
        } else {
            continue;
        };
        // A group has at most what those above it have.
        loop {
            path = path.trim_end_matches('/');
            // `max`, or a number beyond any machine: no limit.
            let limit = read(&format!("{root}{path}/{file}")).and_then(|text| text.trim().parse().ok());
            least = limit.map_or(least, |limit: u64| limit.min(least));
            let Some(above) = path.rfind('/') else { break };
            path = &path[..above];
        }
    }
    Some(least)
}

#[cfg(target_os = "linux")]
mod system {
    pub fn installed() -> Option<u64> {
        super::of_linux(|path| std::fs::read_to_string(path).ok())
    }
}

#[cfg(target_os = "macos")]
mod system {
    use std::ffi::{c_char, c_int, c_void};

    unsafe extern "C" {
        fn sysctlbyname(
            name: *const c_char,
            old: *mut c_void,
            old_length: *mut usize,
            new: *const c_void,
            new_length: usize,
        ) -> c_int;
    }

    pub fn installed() -> Option<u64> {
        let (mut bytes, mut length) = (0u64, size_of::<u64>());
        // SAFETY: the name is NUL-terminated; `hw.memsize` is an integer of 64 bits, `length` says that there is room
        // for one, and both live until the call returns. Nothing is set.
        let status = unsafe {
            sysctlbyname(
                c"hw.memsize".as_ptr(),
                (&raw mut bytes).cast(),
                &raw mut length,
                std::ptr::null(),
                0,
            )
        };
        (status == 0 && length == size_of::<u64>()).then_some(bytes)
    }
}

#[cfg(windows)]
mod system {
    /// `MEMORYSTATUSEX`.
    #[repr(C)]
    struct Status {
        length: u32,
        load: u32,
        /// The physical memory of the machine, then what is free of it, the same of the page file and
        /// of the addresses of the process, and a field that is always zero.
        total: u64,
        others: [u64; 6],
    }

    #[link(name = "kernel32")]
    unsafe extern "system" {
        fn GlobalMemoryStatusEx(status: *mut Status) -> i32;
    }

    pub fn installed() -> Option<u64> {
        let mut status = Status { length: size_of::<Status>() as u32, load: 0, total: 0, others: [0; 6] };
        // SAFETY: the pointer is to a structure of the layout that the function writes, with its size in it.
        let known = unsafe { GlobalMemoryStatusEx(&mut status) } != 0;
        known.then_some(status.total)
    }
}

#[cfg(not(any(target_os = "linux", target_os = "macos", windows)))]
mod system {
    pub fn installed() -> Option<u64> {
        None
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn a_machine_has_memory() {
        if cfg!(any(target_os = "linux", target_os = "macos", windows)) {
            let bytes = installed().expect("the system says it");
            assert!(bytes > 64 << 20, "{bytes}");
        }
        assert_eq!(installed(), installed());
    }

    /// The machine has 16 GiB; what the files of the control groups say besides.
    fn with(groups: &str, files: &[(&str, &str)]) -> Option<u64> {
        of_linux(|path| match path {
            "/proc/meminfo" => Some("MemTotal:       16777216 kB\nMemFree:         1000000 kB\n".into()),
            "/proc/self/cgroup" => Some(groups.into()),
            _ => files.iter().find(|(p, _)| *p == path).map(|(_, text)| format!("{text}\n")),
        })
    }

    #[test]
    fn a_process_in_a_container_has_what_the_container_has() {
        const GIB: u64 = 1 << 30;
        assert_eq!(with("", &[]), Some(16 * GIB));
        assert_eq!(of_linux(|_| None), None);
        let user = "0::/user.slice/user-1000.slice/session-1.scope\n";
        assert_eq!(with(user, &[]), Some(16 * GIB));
        let own = "/sys/fs/cgroup/user.slice/user-1000.slice/session-1.scope/memory.max";
        assert_eq!(with(user, &[(own, "max")]), Some(16 * GIB));
        assert_eq!(with(user, &[(own, "4294967296")]), Some(4 * GIB));
        // A group above has less.
        let above = "/sys/fs/cgroup/user.slice/memory.max";
        assert_eq!(with(user, &[(own, "4294967296"), (above, "2147483648")]), Some(2 * GIB));
        // More than there is.
        assert_eq!(with(user, &[(own, "68719476736")]), Some(16 * GIB));
        // In a container with a view of its own.
        assert_eq!(with("0::/\n", &[("/sys/fs/cgroup/memory.max", "1073741824")]), Some(GIB));
        // Version 1: under its name outside, which the container does not have, and then at the root.
        let groups = "7:cpu,cpuacct:/docker/ab\n5:memory:/docker/ab\n0::/system.slice/containerd.service\n";
        let root = "/sys/fs/cgroup/memory/memory.limit_in_bytes";
        assert_eq!(with(groups, &[(root, "536870912")]), Some(GIB / 2));
        assert_eq!(with(groups, &[(root, "9223372036854771712")]), Some(16 * GIB));
        let own = "/sys/fs/cgroup/memory/docker/ab/memory.limit_in_bytes";
        assert_eq!(with(groups, &[(root, "9223372036854771712"), (own, "1073741824")]), Some(GIB));
    }
}
