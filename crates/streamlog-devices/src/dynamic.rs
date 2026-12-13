//! Loading a shared library at run time, for the GPU APIs that a machine may or may not
//! have: with `dlopen` on Unix, with `LoadLibraryExW` on Windows. A library is never
//! unloaded, so a function found in it stays valid for the life of the process.

use std::ffi::{CStr, c_void};

#[cfg(unix)]
mod system {
    use std::ffi::{CStr, CString, c_char, c_int, c_void};

    unsafe extern "C" {
        unsafe fn dlopen(filename: *const c_char, flag: c_int) -> *mut c_void;
        unsafe fn dlsym(handle: *mut c_void, symbol: *const c_char) -> *mut c_void;
    }

    /// Resolve every symbol when the library is loaded.
    const RTLD_NOW: c_int = 2;

    /// The library of that name or path, or null.
    pub fn open(name: &str) -> *mut c_void {
        let Ok(c) = CString::new(name) else { return std::ptr::null_mut() };
        // SAFETY: `dlopen` takes a NUL-terminated path and a mode; it returns a handle or
        // null. Loading a system library runs its initializers, which is what linking
        // against it would do too.
        unsafe { dlopen(c.as_ptr(), RTLD_NOW) }
    }

    /// The address of the symbol in a loaded library, or null.
    pub fn symbol(handle: *mut c_void, name: &CStr) -> *mut c_void {
        // SAFETY: the handle is a loaded library and the name is NUL-terminated.
        unsafe { dlsym(handle, name.as_ptr()) }
    }
}

#[cfg(windows)]
mod system {
    use std::ffi::{CStr, c_char, c_void};
    use std::path::Path;

    #[link(name = "kernel32")]
    unsafe extern "system" {
        unsafe fn LoadLibraryExW(name: *const u16, file: *mut c_void, flags: u32) -> *mut c_void;
        unsafe fn GetProcAddress(module: *mut c_void, name: *const c_char) -> *mut c_void;
    }

    /// For a library given by its full path: look for the libraries it needs in its own
    /// directory too, and then where the system looks by default.
    const SEARCH_DLL_LOAD_DIR: u32 = 0x0000_0100;
    const SEARCH_DEFAULT_DIRS: u32 = 0x0000_1000;

    /// The library of that name or path, or null. A bare name is looked for in the
    /// standard order of Windows (the directory of the program, the system directories,
    /// the `PATH`).
    pub fn open(name: &str) -> *mut c_void {
        if name.contains('\0') {
            return std::ptr::null_mut();
        }
        let wide: Vec<u16> = name.encode_utf16().chain(Some(0)).collect();
        let flags = if Path::new(name).is_absolute() { SEARCH_DLL_LOAD_DIR | SEARCH_DEFAULT_DIRS } else { 0 };
        // SAFETY: the name is a NUL-terminated UTF-16 string, the reserved argument is
        // null, and the flags are search flags of `LoadLibraryExW`. Loading a library
        // runs its initializers, which is what linking against it would do too.
        unsafe { LoadLibraryExW(wide.as_ptr(), std::ptr::null_mut(), flags) }
    }

    /// The address of the symbol in a loaded library, or null.
    pub fn symbol(handle: *mut c_void, name: &CStr) -> *mut c_void {
        // SAFETY: the handle is a loaded module and the name is NUL-terminated.
        unsafe { GetProcAddress(handle, name.as_ptr()) }
    }
}

/// A loaded library.
#[derive(Clone, Copy)]
pub struct Library(*mut c_void);

// SAFETY: the handle of a loaded library is a token for looking up symbols, which may be
// done from any thread; the library is never unloaded.
unsafe impl Send for Library {}
// SAFETY: as above.
unsafe impl Sync for Library {}

impl Library {
    /// Loads the first of the named libraries that the system has. A name may be a path.
    pub fn open<S: AsRef<str>>(names: &[S]) -> Result<Library, String> {
        for name in names {
            let handle = system::open(name.as_ref());
            if !handle.is_null() {
                return Ok(Library(handle));
            }
        }
        let names: Vec<&str> = names.iter().map(AsRef::as_ref).collect();
        Err(format!("none of the libraries {} can be loaded", names.join(", ")))
    }

    /// The function with this name.
    ///
    /// # Safety
    /// `F` is the type of a pointer to a C function, and it is the type that the library
    /// declares for this symbol.
    pub unsafe fn function<F: Copy>(&self, name: &CStr) -> Result<F, String> {
        assert_eq!(size_of::<F>(), size_of::<*mut c_void>(), "a function pointer");
        let address = system::symbol(self.0, name);
        if address.is_null() {
            return Err(format!("the library has no function `{}`", name.to_string_lossy()));
        }
        // SAFETY: `F` has the size of a pointer (checked above) and, by the contract of
        // this function, is the function pointer type of the symbol at this address.
        Ok(unsafe { std::mem::transmute_copy::<*mut c_void, F>(&address) })
    }
}

/// The places where a Windows installation of the CUDA toolkit keeps a library: the
/// directories under `CUDA_PATH` first (`bin\x64` since CUDA 13, `bin` before), then the
/// bare name, which Windows looks for along the `PATH`.
#[cfg(windows)]
pub fn cuda_toolkit(dlls: &[&str]) -> Vec<String> {
    let mut names = Vec::new();
    if let Some(root) = std::env::var_os("CUDA_PATH") {
        for dir in ["bin\\x64", "bin"] {
            for dll in dlls {
                names.push(std::path::Path::new(&root).join(dir).join(dll).to_string_lossy().into_owned());
            }
        }
    }
    names.extend(dlls.iter().map(|dll| dll.to_string()));
    names
}
