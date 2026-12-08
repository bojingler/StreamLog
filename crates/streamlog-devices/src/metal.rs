//! The Metal device: the kernels of `streamlog-delta` on an Apple GPU.
//!
//! Metal is an Objective-C API. This module talks to it through the Objective-C runtime
//! directly: a message is sent by calling `objc_msgSend` through a function pointer of
//! the exact C type of the method, which is how compiled Objective-C does it. The module
//! needs about twenty methods, and it has no dependency.
//!
//! **Ownership.** Objects returned by `MTLCreateSystemDefaultDevice`, by a method whose
//! name begins with `new`, or by `alloc`/`init` are owned by the caller; [`Object`]
//! releases them when it is dropped. Everything else (command buffers, encoders, errors
//! and their strings) is autoreleased and lives until the autorelease pool that
//! surrounds its use is popped.
//!
//! **Threads.** Devices, command queues, libraries and pipeline states may be used from
//! any thread. The memory of a buffer is shared with the GPU, so one lock per device
//! serializes every launch, upload and download: nothing reads a buffer while a kernel
//! may write it.

use std::ffi::{CStr, CString, c_char, c_void};
use std::sync::{Arc, Mutex, MutexGuard, PoisonError};
use streamlog_delta::kernels::{self, Kernel};
use streamlog_delta::parallel::Launcher;

type Id = *mut c_void;
type Sel = *const c_void;

#[link(name = "objc")]
unsafe extern "C" {
    /// Never called at this type: every call goes through a pointer of the method's type.
    unsafe fn objc_msgSend();
    unsafe fn sel_registerName(name: *const c_char) -> Sel;
    unsafe fn objc_getClass(name: *const c_char) -> Id;
    unsafe fn objc_autoreleasePoolPush() -> *mut c_void;
    unsafe fn objc_autoreleasePoolPop(pool: *mut c_void);
}

#[link(name = "Metal", kind = "framework")]
unsafe extern "C" {
    unsafe fn MTLCreateSystemDefaultDevice() -> Id;
}

// `MTLCreateSystemDefaultDevice` finds no device in a command-line program on some
// machines unless CoreGraphics is loaded; Foundation has NSString and NSError.
#[link(name = "CoreGraphics", kind = "framework")]
unsafe extern "C" {}

#[link(name = "Foundation", kind = "framework")]
unsafe extern "C" {}

/// `MTLSize`.
#[repr(C)]
#[derive(Clone, Copy)]
struct Size {
    width: usize,
    height: usize,
    depth: usize,
}

/// Sends a message: `send!(obj, c"selector:with:", arg: Type, …) -> Ret`.
///
/// The caller guarantees that `obj` is a live object (or null: a message to nil returns
/// zero) that responds to the selector with exactly this C signature.
macro_rules! send {
    ($obj:expr, $sel:expr $(, $arg:expr => $ty:ty)* ; $ret:ty) => {{
        let f: unsafe extern "C" fn(Id, Sel $(, $ty)*) -> $ret =
            std::mem::transmute(objc_msgSend as unsafe extern "C" fn());
        f($obj, sel_registerName($sel.as_ptr()) $(, $arg)*)
    }};
}

/// An Objective-C object that this program owns one reference to.
struct Object(Id);

impl Drop for Object {
    fn drop(&mut self) {
        // SAFETY: the object is live, because this value owns a reference to it, and
        // every object responds to `release`, which takes no argument and returns nothing.
        unsafe { send!(self.0, c"release"; ()) }
    }
}

// SAFETY: the objects kept in an `Object` are devices, command queues, libraries, pipeline
// states and buffers. Metal documents the first four as usable from any thread; the
// memory of a buffer is only touched under the lock of its device (see the module text).
unsafe impl Send for Object {}
// SAFETY: as above.
unsafe impl Sync for Object {}

/// An autorelease pool for the current scope.
struct Pool(*mut c_void);

impl Pool {
    fn new() -> Pool {
        // SAFETY: pushing a pool has no precondition.
        Pool(unsafe { objc_autoreleasePoolPush() })
    }
}

impl Drop for Pool {
    fn drop(&mut self) {
        // SAFETY: the token came from the matching push on this thread, and pools are
        // dropped in the reverse order of their creation because they are scoped values.
        unsafe { objc_autoreleasePoolPop(self.0) }
    }
}

/// An `NSString` with the given text.
fn ns_string(text: &str) -> Result<Object, String> {
    let text = CString::new(text).map_err(|_| "the text contains a NUL byte".to_string())?;
    // SAFETY: `NSString` is a class of Foundation, which is linked. `alloc` returns an
    // owned, uninitialized instance; `initWithUTF8String:` takes a NUL-terminated string,
    // copies it and returns the owned object (or nil).
    let string = unsafe {
        let class = objc_getClass(c"NSString".as_ptr());
        let raw = send!(class, c"alloc"; Id);
        send!(raw, c"initWithUTF8String:", text.as_ptr() => *const c_char; Id)
    };
    if string.is_null() { Err("NSString could not be created".into()) } else { Ok(Object(string)) }
}

/// The text of an `NSString`; empty for nil.
///
/// # Safety
/// `string` is nil or a live `NSString`.
unsafe fn text_of(string: Id) -> String {
    if string.is_null() {
        return String::new();
    }
    // SAFETY: `UTF8String` returns a NUL-terminated string that lives as long as the
    // receiver, which the caller keeps alive across this call; it is copied at once.
    unsafe {
        let utf8 = send!(string, c"UTF8String"; *const c_char);
        if utf8.is_null() { String::new() } else { CStr::from_ptr(utf8).to_string_lossy().into_owned() }
    }
}

/// What an `NSError` says; a default for nil.
///
/// # Safety
/// `error` is nil or a live `NSError`.
unsafe fn describe(error: Id) -> String {
    if error.is_null() {
        return "Metal gave no reason".into();
    }
    // SAFETY: `localizedDescription` takes no argument and returns an autoreleased
    // `NSString`; the caller holds an autorelease pool.
    unsafe { text_of(send!(error, c"localizedDescription"; Id)) }
}

struct Inner {
    device: Object,
    queue: Object,
    /// The pipeline state of every kernel, in the order of `Kernel::ALL`, with the width
    /// of its thread groups.
    pipelines: Vec<(Object, usize)>,
    /// The name of the GPU, for diagnostics.
    gpu: String,
    /// Held by every operation that reads or writes the memory of a buffer.
    gate: Mutex<()>,
}

/// The Metal launcher. Clones share one device.
#[derive(Clone)]
pub struct Metal(Arc<Inner>);

/// A buffer of 32-bit elements in memory that the CPU and the GPU share.
pub struct MetalBuffer {
    raw: Object,
    len: usize,
}

impl Metal {
    /// Opens the default GPU and builds the kernels. `Err` says why there is no device.
    pub fn open() -> Result<Metal, String> {
        let _pool = Pool::new();
        // SAFETY: the function has no precondition; it returns an owned device or nil.
        let device = unsafe { MTLCreateSystemDefaultDevice() };
        if device.is_null() {
            return Err("this machine has no Metal device".into());
        }
        let device = Object(device);
        // SAFETY: `name` takes no argument and returns an autoreleased NSString.
        let gpu = unsafe { text_of(send!(device.0, c"name"; Id)) };

        let source = ns_string(&format!("{}{}", kernels::METAL, kernels::SOURCE))?;
        let mut error: Id = std::ptr::null_mut();
        // SAFETY: `newLibraryWithSource:options:error:` takes an NSString, compile options
        // or nil, and a pointer to where it may store an autoreleased NSError; it returns
        // an owned library or nil.
        let library = unsafe {
            send!(device.0, c"newLibraryWithSource:options:error:",
                source.0 => Id, std::ptr::null_mut() => Id, &mut error => *mut Id; Id)
        };
        if library.is_null() {
            // SAFETY: on failure `error` is nil or a live NSError, and a pool is held.
            return Err(format!("the kernels do not compile for Metal: {}", unsafe { describe(error) }));
        }
        let library = Object(library);

        let mut pipelines = Vec::with_capacity(Kernel::ALL.len());
        for kernel in Kernel::ALL {
            let name = ns_string(kernel.name())?;
            // SAFETY: `newFunctionWithName:` takes an NSString and returns an owned
            // function or nil.
            let function = unsafe { send!(library.0, c"newFunctionWithName:", name.0 => Id; Id) };
            if function.is_null() {
                return Err(format!("the Metal library has no kernel `{}`", kernel.name()));
            }
            let function = Object(function);
            let mut error: Id = std::ptr::null_mut();
            // SAFETY: `newComputePipelineStateWithFunction:error:` takes the function and
            // a pointer for an autoreleased NSError; it returns an owned state or nil.
            let state = unsafe {
                send!(device.0, c"newComputePipelineStateWithFunction:error:",
                    function.0 => Id, &mut error => *mut Id; Id)
            };
            if state.is_null() {
                // SAFETY: as above.
                let why = unsafe { describe(error) };
                return Err(format!("no pipeline for the kernel `{}`: {why}", kernel.name()));
            }
            let state = Object(state);
            // SAFETY: `maxTotalThreadsPerThreadgroup` takes no argument and returns an
            // NSUInteger.
            let width = unsafe { send!(state.0, c"maxTotalThreadsPerThreadgroup"; usize) };
            pipelines.push((state, width.max(1)));
        }

        // SAFETY: `newCommandQueue` takes no argument and returns an owned queue or nil.
        let queue = unsafe { send!(device.0, c"newCommandQueue"; Id) };
        if queue.is_null() {
            return Err("Metal gave no command queue".into());
        }
        Ok(Metal(Arc::new(Inner { device, queue: Object(queue), pipelines, gpu, gate: Mutex::new(()) })))
    }

    /// The name of the GPU.
    pub fn gpu(&self) -> &str {
        &self.0.gpu
    }

    fn gate(&self) -> MutexGuard<'_, ()> {
        self.0.gate.lock().unwrap_or_else(PoisonError::into_inner)
    }

    /// The memory of a buffer.
    ///
    /// # Safety
    /// The caller holds the gate of the device, and uses the pointer for at most
    /// `buffer.len` elements while it holds it.
    unsafe fn contents(&self, buffer: &MetalBuffer) -> Result<*mut u32, String> {
        // SAFETY: `contents` takes no argument and returns the address of the storage of
        // a buffer with shared storage, valid as long as the buffer lives.
        let p = unsafe { send!(buffer.raw.0, c"contents"; *mut c_void) };
        if p.is_null() { Err("a Metal buffer has no contents".into()) } else { Ok(p.cast()) }
    }
}

impl Launcher for Metal {
    type Buffer = MetalBuffer;

    fn name(&self) -> &str {
        "metal"
    }

    fn alloc(&self, len: usize) -> Result<MetalBuffer, String> {
        // Metal has no buffer of length zero: an empty buffer gets one element.
        let bytes = len.max(1).checked_mul(4).ok_or("a buffer that large has no size")?;
        // SAFETY: `newBufferWithLength:options:` takes a byte count and resource options
        // (zero: shared storage, the default) and returns an owned buffer or nil.
        let raw = unsafe {
            send!(self.0.device.0, c"newBufferWithLength:options:", bytes => usize, 0usize => usize; Id)
        };
        if raw.is_null() {
            return Err(format!("Metal could not allocate a buffer of {len} elements"));
        }
        Ok(MetalBuffer { raw: Object(raw), len })
    }

    fn upload(&self, data: &[u32]) -> Result<MetalBuffer, String> {
        let buffer = self.alloc(data.len())?;
        let _gate = self.gate();
        // SAFETY: the gate is held; the buffer was just allocated with room for
        // `data.len()` elements, and the two regions cannot overlap.
        unsafe { std::ptr::copy_nonoverlapping(data.as_ptr(), self.contents(&buffer)?, data.len()) };
        Ok(buffer)
    }

    fn download(&self, buffer: &MetalBuffer, len: usize) -> Result<Vec<u32>, String> {
        if len > buffer.len {
            return Err(format!("download: {len} of {} elements", buffer.len));
        }
        let _gate = self.gate();
        let mut out = vec![0u32; len];
        // SAFETY: the gate is held, so no kernel writes the buffer; it holds at least
        // `len` elements, and `out` is a separate allocation of that length.
        unsafe { std::ptr::copy_nonoverlapping(self.contents(buffer)?.cast_const(), out.as_mut_ptr(), len) };
        Ok(out)
    }

    fn peek(&self, buffer: &MetalBuffer, index: usize) -> Result<u32, String> {
        if index >= buffer.len {
            return Err(format!("peek: element {index} of {}", buffer.len));
        }
        let _gate = self.gate();
        // SAFETY: the gate is held and the index is within the buffer.
        Ok(unsafe { self.contents(buffer)?.add(index).read() })
    }

    fn launch(
        &self,
        kernel: Kernel,
        n: usize,
        parameters: &[u32],
        inputs: &[&MetalBuffer],
        outputs: &[&MetalBuffer],
    ) -> Result<(), String> {
        let position = Kernel::ALL.iter().position(|k| *k == kernel).ok_or("an unknown kernel")?;
        let (state, width) = &self.0.pipelines[position];
        if n == 0 || parameters.is_empty() {
            return Ok(());
        }
        let _gate = self.gate();
        let _pool = Pool::new();
        // SAFETY: every receiver below is live: the queue and the state are owned by
        // `self`, the buffers by the caller, and the command buffer and the encoder are
        // autoreleased objects kept alive by the pool of this scope. Each selector is
        // sent with the C signature of its method:
        //   commandBuffer, computeCommandEncoder               -> id
        //   setComputePipelineState:(id)
        //   setBytes:(const void*) length:(NSUInteger) atIndex:(NSUInteger)
        //   setBuffer:(id) offset:(NSUInteger) atIndex:(NSUInteger)
        //   dispatchThreadgroups:(MTLSize) threadsPerThreadgroup:(MTLSize)
        //   endEncoding, commit, waitUntilCompleted
        //   error                                              -> id
        // `setBytes` copies the parameters before it returns. The gate is held until the
        // kernel has finished, so nothing else reads or writes the buffers meanwhile.
        unsafe {
            let commands = send!(self.0.queue.0, c"commandBuffer"; Id);
            let encoder = send!(commands, c"computeCommandEncoder"; Id);
            if commands.is_null() || encoder.is_null() {
                return Err("Metal gave no command buffer".into());
            }
            send!(encoder, c"setComputePipelineState:", state.0 => Id; ());
            send!(encoder, c"setBytes:length:atIndex:",
                parameters.as_ptr().cast::<c_void>() => *const c_void, 4 * parameters.len() => usize, 0usize => usize; ());
            for (i, buffer) in inputs.iter().chain(outputs).enumerate() {
                send!(encoder, c"setBuffer:offset:atIndex:", buffer.raw.0 => Id, 0usize => usize, 1 + i => usize; ());
            }
            // Whole groups: the indices at and above `n` do nothing, by the first line of
            // every kernel.
            let groups = Size { width: n.div_ceil(*width), height: 1, depth: 1 };
            let threads = Size { width: *width, height: 1, depth: 1 };
            send!(encoder, c"dispatchThreadgroups:threadsPerThreadgroup:", groups => Size, threads => Size; ());
            send!(encoder, c"endEncoding"; ());
            send!(commands, c"commit"; ());
            send!(commands, c"waitUntilCompleted"; ());
            let error = send!(commands, c"error"; Id);
            if !error.is_null() {
                return Err(format!("the kernel `{}` failed on Metal: {}", kernel.name(), describe(error)));
            }
        }
        Ok(())
    }
}
