/// Asks Linux to back the memory by large pages (2 MiB on x86-64 and on most ARM systems), as far as
/// whole ones lie in it; other systems are asked nothing. A system set to `madvise`, as Ubuntu and
/// Debian are, gives them only when asked. Without them the first writes to a relation of twenty
/// million rows are five million page faults, for which all threads need the same lock.
///
/// [`Counting`](crate::Counting) asks for what it allocates; who allocates in another way asks here.
pub fn large_pages(start: *const u8, bytes: usize) {
    #[cfg(target_os = "linux")]
    {
        use std::ffi::{c_int, c_void};
        unsafe extern "C" {
            fn madvise(addr: *mut c_void, length: usize, advice: c_int) -> c_int;
        }
        const MADV_HUGEPAGE: c_int = 14;
        let skipped = start.addr().next_multiple_of(PAGE) - start.addr();
        let length = bytes.saturating_sub(skipped) / PAGE * PAGE;
        // A single page is no gain over the faults of its smaller ones.
        if length > PAGE {
            // SAFETY: this advice changes how the system backs memory, never what is in it, and an
            // address that is not mapped is an error that it returns. The advice may be refused, too:
            // then the pages stay small.
            unsafe { madvise(start.wrapping_add(skipped).cast_mut().cast(), length, MADV_HUGEPAGE) };
        }
    }
    #[cfg(not(target_os = "linux"))]
    let _ = (start, bytes);
}

/// The bytes of a large page.
#[cfg(target_os = "linux")]
const PAGE: usize = 2 << 20;

/// From so many bytes on the allocator asks for them.
pub(crate) const LARGE: usize = 8 << 20;
