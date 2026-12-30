//! The OpenCL device: the kernels of `streamlog-delta` through the OpenCL C API.
//!
//! The library is loaded at run time, so a build needs no OpenCL headers or libraries and
//! a machine without OpenCL reports that the device cannot be opened. The module uses the
//! functions of OpenCL 1.2, which every later version still has.
//!
//! **Threads.** One lock per device serializes every call that touches a kernel or the
//! memory of a buffer: setting the arguments of a kernel object is not thread-safe in
//! OpenCL, and nothing may read a buffer while a kernel writes it.

use crate::dynamic::Library;
use std::ffi::{CString, c_char, c_void};
use std::sync::atomic::{AtomicUsize, Ordering};
use std::sync::{Arc, Mutex, MutexGuard, PoisonError};
use streamlog_delta::TOO_LARGE;
use streamlog_delta::kernels::{self, Kernel};
use streamlog_delta::parallel::{Launch, Launcher};
use streamlog_memory::Beside;

/// A platform, device, context, queue, program, kernel, buffer or event.
type Handle = *mut c_void;

const SUCCESS: i32 = 0;
/// `CL_MEM_OBJECT_ALLOCATION_FAILURE`, `CL_OUT_OF_RESOURCES`, `CL_OUT_OF_HOST_MEMORY` and `CL_INVALID_BUFFER_SIZE`: no memory for a buffer.
const NO_MEMORY: [i32; 4] = [-4, -5, -6, -61];
const DEVICE_TYPE_GPU: u64 = 1 << 2;
const DEVICE_TYPE_ALL: u64 = 0xFFFF_FFFF;
const DEVICE_NAME: u32 = 0x102B;
const DEVICE_GLOBAL_MEM_SIZE: u32 = 0x101F;
const DEVICE_HOST_UNIFIED_MEMORY: u32 = 0x1035;
const MEM_READ_WRITE: u64 = 1 << 0;
const MEM_COPY_HOST_PTR: u64 = 1 << 5;
const PROGRAM_BUILD_LOG: u32 = 0x1183;
const BLOCKING: u32 = 1;

/// The functions of the OpenCL API that the device uses, with their C types. They are
/// `CL_API_CALL` functions, which use the calling convention of the system (`__stdcall` on
/// 32-bit Windows, C everywhere else).
struct Api {
    get_platform_ids: unsafe extern "system" fn(u32, *mut Handle, *mut u32) -> i32,
    get_device_ids: unsafe extern "system" fn(Handle, u64, u32, *mut Handle, *mut u32) -> i32,
    get_device_info: unsafe extern "system" fn(Handle, u32, usize, *mut c_void, *mut usize) -> i32,
    create_context: unsafe extern "system" fn(
        *const isize,
        u32,
        *const Handle,
        *const c_void,
        *mut c_void,
        *mut i32,
    ) -> Handle,
    create_command_queue: unsafe extern "system" fn(Handle, Handle, u64, *mut i32) -> Handle,
    create_program_with_source:
        unsafe extern "system" fn(Handle, u32, *const *const c_char, *const usize, *mut i32) -> Handle,
    build_program: unsafe extern "system" fn(
        Handle,
        u32,
        *const Handle,
        *const c_char,
        *const c_void,
        *mut c_void,
    ) -> i32,
    get_program_build_info:
        unsafe extern "system" fn(Handle, Handle, u32, usize, *mut c_void, *mut usize) -> i32,
    create_kernel: unsafe extern "system" fn(Handle, *const c_char, *mut i32) -> Handle,
    create_buffer: unsafe extern "system" fn(Handle, u64, usize, *mut c_void, *mut i32) -> Handle,
    enqueue_read_buffer: unsafe extern "system" fn(
        Handle,
        Handle,
        u32,
        usize,
        usize,
        *mut c_void,
        u32,
        *const Handle,
        *mut Handle,
    ) -> i32,
    set_kernel_arg: unsafe extern "system" fn(Handle, u32, usize, *const c_void) -> i32,
    enqueue_nd_range_kernel: unsafe extern "system" fn(
        Handle,
        Handle,
        u32,
        *const usize,
        *const usize,
        *const usize,
        u32,
        *const Handle,
        *mut Handle,
    ) -> i32,
    flush: unsafe extern "system" fn(Handle) -> i32,
    finish: unsafe extern "system" fn(Handle) -> i32,
    release_mem_object: unsafe extern "system" fn(Handle) -> i32,
}

impl Api {
    fn load() -> Result<Api, String> {
        let library = Library::open(&[
            "/System/Library/Frameworks/OpenCL.framework/OpenCL",
            "libOpenCL.so.1",
            "libOpenCL.so",
            "OpenCL.dll",
        ])?;
        // SAFETY: each field has the type that the OpenCL 1.2 headers declare for the
        // function of that name (`cl_int` is `i32`, `cl_uint` and `cl_bool` are `u32`,
        // `cl_bitfield` is `u64`, `size_t` is `usize`, `intptr_t` is `isize`, and every
        // object is a pointer). The two callback parameters are only ever passed null.
        unsafe {
            Ok(Api {
                get_platform_ids: library.function(c"clGetPlatformIDs")?,
                get_device_ids: library.function(c"clGetDeviceIDs")?,
                get_device_info: library.function(c"clGetDeviceInfo")?,
                create_context: library.function(c"clCreateContext")?,
                create_command_queue: library.function(c"clCreateCommandQueue")?,
                create_program_with_source: library.function(c"clCreateProgramWithSource")?,
                build_program: library.function(c"clBuildProgram")?,
                get_program_build_info: library.function(c"clGetProgramBuildInfo")?,
                create_kernel: library.function(c"clCreateKernel")?,
                create_buffer: library.function(c"clCreateBuffer")?,
                enqueue_read_buffer: library.function(c"clEnqueueReadBuffer")?,
                set_kernel_arg: library.function(c"clSetKernelArg")?,
                enqueue_nd_range_kernel: library.function(c"clEnqueueNDRangeKernel")?,
                flush: library.function(c"clFlush")?,
                finish: library.function(c"clFinish")?,
                release_mem_object: library.function(c"clReleaseMemObject")?,
            })
        }
    }
}

fn ok(what: &str, status: i32) -> Result<(), String> {
    if status == SUCCESS { Ok(()) } else { Err(format!("OpenCL: {what} failed with status {status}")) }
}

struct Inner {
    api: Api,
    context: Handle,
    queue: Handle,
    /// The kernel objects, in the order of `Kernel::ALL`.
    kernels: Vec<Handle>,
    /// The name of the OpenCL device.
    name: String,
    /// The bytes of its memory, if that is the memory of the machine.
    shared: Option<usize>,
    /// The bytes of the buffers that are alive.
    held: AtomicUsize,
    gate: Mutex<()>,
}

// SAFETY: OpenCL contexts, queues and memory objects may be used from any thread. Kernel
// objects may not have their arguments set concurrently, and the memory of a buffer must
// not be read while a kernel writes it: every such use holds `gate`. The context, the
// queue and the kernels live as long as the process; they are not released.
unsafe impl Send for Inner {}
// SAFETY: as above.
unsafe impl Sync for Inner {}

/// The OpenCL launcher. Clones share one device.
#[derive(Clone)]
pub struct OpenCl(Arc<Inner>);

pub struct ClBuffer {
    raw: Handle,
    len: usize,
    owner: Arc<Inner>,
    /// It counts against the memory limit of the process if it is in the memory of the machine.
    _held: Option<Beside>,
}

// SAFETY: a memory object may be used from any thread; its contents are only read or
// written under the gate of its device.
unsafe impl Send for ClBuffer {}
// SAFETY: as above.
unsafe impl Sync for ClBuffer {}

/// The bytes of a buffer of so many elements. OpenCL has no buffer of size zero: an empty one gets
/// one element.
fn bytes_of(len: usize) -> usize {
    4 * len.max(1)
}

impl Drop for ClBuffer {
    fn drop(&mut self) {
        // SAFETY: `raw` is a memory object that this value owns one reference to.
        unsafe { (self.owner.api.release_mem_object)(self.raw) };
        self.owner.held.fetch_sub(bytes_of(self.len), Ordering::Relaxed);
    }
}

impl OpenCl {
    /// Opens the first GPU of the first platform, or its first device of any kind, and
    /// builds the kernels. `Err` says why there is no device.
    pub fn open() -> Result<OpenCl, String> {
        let api = Api::load()?;
        let (mut platform, mut count): (Handle, u32) = (std::ptr::null_mut(), 0);
        // SAFETY: room for one platform is passed, and the number found is written to
        // `count`.
        ok("clGetPlatformIDs", unsafe { (api.get_platform_ids)(1, &mut platform, &mut count) })?;
        if count == 0 || platform.is_null() {
            return Err("OpenCL has no platform on this machine".into());
        }
        let mut device: Handle = std::ptr::null_mut();
        let mut found = 0;
        for kind in [DEVICE_TYPE_GPU, DEVICE_TYPE_ALL] {
            // SAFETY: room for one device is passed. A platform without a device of the
            // kind returns an error status, which only means that the next kind is tried.
            let status = unsafe { (api.get_device_ids)(platform, kind, 1, &mut device, &mut found) };
            if status == SUCCESS && found > 0 && !device.is_null() {
                break;
            }
            device = std::ptr::null_mut();
        }
        if device.is_null() {
            return Err("OpenCL has no device on this machine".into());
        }

        let mut text = [0u8; 256];
        let mut written = 0usize;
        // SAFETY: the buffer and its size are passed together; the name is written as a
        // NUL-terminated string of at most that size.
        let status = unsafe {
            (api.get_device_info)(device, DEVICE_NAME, text.len(), text.as_mut_ptr().cast(), &mut written)
        };
        let name = if status == SUCCESS {
            String::from_utf8_lossy(&text[..written.min(text.len())]).trim_end_matches('\0').to_string()
        } else {
            "an OpenCL device".to_string()
        };

        let (mut unified, mut most) = (0u32, 0u64);
        // SAFETY: `CL_DEVICE_HOST_UNIFIED_MEMORY` is a `cl_bool` and `CL_DEVICE_GLOBAL_MEM_SIZE` a
        // `cl_ulong`; each is written to a variable of its type, whose size is passed.
        let known = unsafe {
            let info = api.get_device_info;
            let bool = (&raw mut unified).cast();
            let ulong = (&raw mut most).cast();
            info(device, DEVICE_HOST_UNIFIED_MEMORY, size_of::<u32>(), bool, std::ptr::null_mut()) == SUCCESS
                && info(device, DEVICE_GLOBAL_MEM_SIZE, size_of::<u64>(), ulong, std::ptr::null_mut())
                    == SUCCESS
        };
        let shared = (known && unified != 0).then(|| usize::try_from(most).unwrap_or(usize::MAX));

        let mut status = SUCCESS;
        // SAFETY: no properties, one device, no callback; the status is written to
        // `status`.
        let context = unsafe {
            (api.create_context)(
                std::ptr::null(),
                1,
                &device,
                std::ptr::null(),
                std::ptr::null_mut(),
                &mut status,
            )
        };
        ok("clCreateContext", status)?;
        // SAFETY: the context and the device are live; no queue properties.
        let queue = unsafe { (api.create_command_queue)(context, device, 0, &mut status) };
        ok("clCreateCommandQueue", status)?;

        let source = CString::new(format!("{}{}", kernels::OPENCL, kernels::SOURCE))
            .map_err(|_| "the kernel source contains a NUL byte".to_string())?;
        let lines = [source.as_ptr()];
        // SAFETY: one NUL-terminated string is passed; a null length array says so.
        let program = unsafe {
            (api.create_program_with_source)(context, 1, lines.as_ptr(), std::ptr::null(), &mut status)
        };
        ok("clCreateProgramWithSource", status)?;
        // SAFETY: the program is built for the one device, without options or callback.
        let built = unsafe {
            (api.build_program)(program, 1, &device, std::ptr::null(), std::ptr::null(), std::ptr::null_mut())
        };
        if built != SUCCESS {
            let mut log = vec![0u8; 16384];
            let mut written = 0usize;
            // SAFETY: the buffer and its size are passed together.
            unsafe {
                (api.get_program_build_info)(
                    program,
                    device,
                    PROGRAM_BUILD_LOG,
                    log.len(),
                    log.as_mut_ptr().cast(),
                    &mut written,
                )
            };
            let log =
                String::from_utf8_lossy(&log[..written.min(log.len())]).trim_end_matches('\0').to_string();
            return Err(format!("the kernels do not compile for OpenCL (status {built}): {log}"));
        }

        let mut kernel_objects = Vec::with_capacity(Kernel::ALL.len());
        for kernel in Kernel::ALL {
            let name =
                CString::new(kernel.name()).map_err(|_| "a kernel name with a NUL byte".to_string())?;
            // SAFETY: the program is built and the name is NUL-terminated.
            let object = unsafe { (api.create_kernel)(program, name.as_ptr(), &mut status) };
            ok(&format!("clCreateKernel for `{}`", kernel.name()), status)?;
            kernel_objects.push(object);
        }
        Ok(OpenCl(Arc::new(Inner {
            api,
            context,
            queue,
            kernels: kernel_objects,
            name,
            shared,
            held: AtomicUsize::new(0),
            gate: Mutex::new(()),
        })))
    }

    /// The name of the OpenCL device.
    pub fn device_name(&self) -> &str {
        &self.0.name
    }

    fn gate(&self) -> MutexGuard<'_, ()> {
        self.0.gate.lock().unwrap_or_else(PoisonError::into_inner)
    }

    /// A buffer of `len` elements; with `data`, a copy of it.
    fn buffer(&self, len: usize, data: Option<&[u32]>) -> Result<ClBuffer, String> {
        if len > usize::MAX / 4 {
            return Err("a buffer that large has no size".into());
        }
        let bytes = bytes_of(len);
        let mut status = SUCCESS;
        let raw = match data.filter(|d| !d.is_empty()) {
            // SAFETY: the host pointer is valid for `bytes` bytes (the slice has `len`
            // elements and is not empty), and OpenCL copies from it before it returns.
            Some(d) => unsafe {
                (self.0.api.create_buffer)(
                    self.0.context,
                    MEM_READ_WRITE | MEM_COPY_HOST_PTR,
                    bytes,
                    d.as_ptr().cast_mut().cast(),
                    &mut status,
                )
            },
            // SAFETY: no host pointer is used without the copy flag.
            None => unsafe {
                (self.0.api.create_buffer)(
                    self.0.context,
                    MEM_READ_WRITE,
                    bytes,
                    std::ptr::null_mut(),
                    &mut status,
                )
            },
        };
        if NO_MEMORY.contains(&status) {
            return Err(format!("OpenCL: a buffer of {} MiB is {TOO_LARGE} (status {status})", bytes >> 20));
        }
        ok("clCreateBuffer", status)?;
        self.0.held.fetch_add(bytes, Ordering::Relaxed);
        let held = self.0.shared.map(|_| Beside::new(bytes));
        Ok(ClBuffer { raw, len, owner: self.0.clone(), _held: held })
    }

    fn read(&self, buffer: &ClBuffer, first: usize, out: &mut [u32]) -> Result<(), String> {
        if out.is_empty() {
            return Ok(());
        }
        let _gate = self.gate();
        // SAFETY: the read is blocking, so `out` is filled before the call returns; the
        // callers have checked that the range lies within the buffer.
        ok("clEnqueueReadBuffer", unsafe {
            (self.0.api.enqueue_read_buffer)(
                self.0.queue,
                buffer.raw,
                BLOCKING,
                4 * first,
                4 * out.len(),
                out.as_mut_ptr().cast(),
                0,
                std::ptr::null(),
                std::ptr::null_mut(),
            )
        })
    }
}

impl Launcher for OpenCl {
    type Buffer = ClBuffer;

    fn name(&self) -> &str {
        "opencl"
    }

    /// A GPU that shares the machine's memory may hand out more than there is.
    fn room(&self) -> Option<usize> {
        self.0.shared.map(|most| crate::shared_room(most, self.0.held.load(Ordering::Relaxed)))
    }

    fn alloc(&self, len: usize) -> Result<ClBuffer, String> {
        self.buffer(len, None)
    }

    fn upload(&self, data: &[u32]) -> Result<ClBuffer, String> {
        self.buffer(data.len(), Some(data))
    }

    fn download(&self, buffer: &ClBuffer, len: usize) -> Result<Vec<u32>, String> {
        if len > buffer.len {
            return Err(format!("download: {len} of {} elements", buffer.len));
        }
        let mut out = vec![0u32; len];
        self.read(buffer, 0, &mut out)?;
        Ok(out)
    }

    fn peek(&self, buffer: &ClBuffer, index: usize) -> Result<u32, String> {
        if index >= buffer.len {
            return Err(format!("peek: element {index} of {}", buffer.len));
        }
        let mut out = [0u32];
        self.read(buffer, index, &mut out)?;
        Ok(out[0])
    }

    /// The queue runs its commands in order, each after the one before it has finished; nobody waits for
    /// them here. OpenCL deletes a memory object that was released only when the commands that use it are done.
    fn run(&self, launches: &[Launch<'_, ClBuffer>]) -> Result<(), String> {
        let _gate = self.gate();
        for Launch { kernel, n, parameters, inputs, outputs } in launches {
            self.queued(*kernel, *n, parameters, inputs.iter().chain(outputs))?;
        }
        // SAFETY: the queue is live. What is in it is given to the device now.
        ok("clFlush", unsafe { (self.0.api.flush)(self.0.queue) })
    }

    fn finish(&self) -> Result<(), String> {
        let _gate = self.gate();
        // SAFETY: the queue is live.
        ok("clFinish", unsafe { (self.0.api.finish)(self.0.queue) })
    }
}

impl OpenCl {
    /// Puts a kernel into the queue; the gate is held.
    fn queued<'b>(
        &self,
        kernel: Kernel,
        n: usize,
        parameters: &[u32],
        buffers: impl Iterator<Item = &'b &'b ClBuffer>,
    ) -> Result<(), String> {
        let position = Kernel::ALL.iter().position(|k| *k == kernel).ok_or("an unknown kernel")?;
        let object = self.0.kernels[position];
        let values = kernels::by_value(parameters)?;
        // SAFETY: the first argument is a structure of as many 32-bit integers as `values` has, which
        // OpenCL copies. The gate is held.
        ok("clSetKernelArg", unsafe {
            (self.0.api.set_kernel_arg)(object, 0, size_of_val(&values), values.as_ptr().cast())
        })?;
        for (i, buffer) in buffers.enumerate() {
            // SAFETY: the argument is a memory object, passed as a pointer to the handle
            // with the size of a handle, as `clSetKernelArg` requires for buffers. The
            // gate is held, so no other thread sets arguments of this kernel object, and
            // the arguments are read when the kernel is put into the queue.
            ok("clSetKernelArg", unsafe {
                (self.0.api.set_kernel_arg)(
                    object,
                    1 + i as u32,
                    size_of::<Handle>(),
                    (&raw const buffer.raw).cast(),
                )
            })?;
        }
        // SAFETY: a grid of one dimension and `n` indices; the local size is left to
        // OpenCL. The buffers live until the command is done, whoever releases them.
        ok(&format!("the kernel `{}`", kernel.name()), unsafe {
            (self.0.api.enqueue_nd_range_kernel)(
                self.0.queue,
                object,
                1,
                std::ptr::null(),
                &n,
                std::ptr::null(),
                0,
                std::ptr::null(),
                std::ptr::null_mut(),
            )
        })
    }
}
