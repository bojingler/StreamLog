//! Loading a shared library at run time, for the GPU APIs that a machine may or may not
//! have. A library is never unloaded, so a function found in it stays valid for the life
//! of the process.

use std::ffi::{CStr, CString, c_char, c_int, c_void};

unsafe extern "C" {
    unsafe fn dlopen(filename: *const c_char, flag: c_int) -> *mut c_void;
    unsafe fn dlsym(handle: *mut c_void, symbol: *const c_char) -> *mut c_void;
}

/// Resolve every symbol when the library is loaded.
const RTLD_NOW: c_int = 2;

/// A loaded library.
#[derive(Clone, Copy)]
pub struct Library(*mut c_void);

// SAFETY: the handle of a loaded library is a token for `dlsym`, which may be called from
// any thread; the library is never unloaded.
unsafe impl Send for Library {}
// SAFETY: as above.
unsafe impl Sync for Library {}

impl Library {
    /// Loads the first of the named libraries that the system has.
    pub fn open(names: &[&str]) -> Result<Library, String> {
        for name in names {
            let Ok(c) = CString::new(*name) else { continue };
            // SAFETY: `dlopen` takes a NUL-terminated path and a mode; it returns a handle
            // or null. Loading a system library runs its initializers, which is what
            // linking against it would do too.
            let handle = unsafe { dlopen(c.as_ptr(), RTLD_NOW) };
            if !handle.is_null() {
                return Ok(Library(handle));
            }
        }
        Err(format!("none of the libraries {} can be loaded", names.join(", ")))
    }

    /// The function with this name.
    ///
    /// # Safety
    /// `F` is the type of a pointer to a C function, and it is the type that the library
    /// declares for this symbol.
    pub unsafe fn function<F: Copy>(&self, name: &CStr) -> Result<F, String> {
        assert_eq!(size_of::<F>(), size_of::<*mut c_void>(), "a function pointer");
        // SAFETY: the handle is a loaded library and the name is NUL-terminated.
        let address = unsafe { dlsym(self.0, name.as_ptr()) };
        if address.is_null() {
            return Err(format!("the library has no function `{}`", name.to_string_lossy()));
        }
        // SAFETY: `F` has the size of a pointer (checked above) and, by the contract of
        // this function, is the function pointer type of the symbol at this address.
        Ok(unsafe { std::mem::transmute_copy::<*mut c_void, F>(&address) })
    }
}
