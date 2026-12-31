//! The CUDA device: the kernels of `streamlog-delta` through the CUDA driver API, compiled
//! at run time by NVRTC.
//!
//! It was written on a machine without an NVIDIA GPU and first ran on 2026-12-09, on an
//! NVIDIA GeForce RTX 4090 under Linux, where it passed every conformance test of
//! `docs/implementation/device-contract.md` unchanged. On a machine without the driver it reports that the
//! driver cannot be loaded; that path is tested too.
//!
//! Both libraries are loaded at run time, so a build needs no CUDA toolkit: on Linux
//! `libcuda` and `libnvrtc`, on Windows `nvcuda.dll` and the `nvrtc64_*.dll` of the
//! toolkit. A machine with several GPUs has one device per GPU: `cuda` is the first,
//! `cuda:1`, `cuda:2`, … the others ([`Cuda::open_device`]).
//!
//! **Threads.** A CUDA context is current on one thread at a time. One lock per device
//! serializes every operation, and each makes the context current for its duration.

use crate::CUDA_DEVICES as LABELS;
use crate::dynamic::Library;
use std::ffi::{CString, c_char, c_int, c_uint, c_void};
use std::sync::{Arc, Mutex, MutexGuard, PoisonError};
use streamlog_delta::TOO_LARGE;
use streamlog_delta::kernels::{self, Kernel};
use streamlog_delta::parallel::{Launch, Launcher};

/// A context, module, function, stream or NVRTC program.
type Handle = *mut c_void;
/// `CUdeviceptr`.
type DevicePtr = u64;

const SUCCESS: c_int = 0;
/// `CUDA_ERROR_OUT_OF_MEMORY`.
const OUT_OF_MEMORY: c_int = 2;
/// The threads of one block.
const BLOCK: usize = 256;

/// The functions of the driver API and of NVRTC that the device uses, with their C types.
/// They are `CUDAAPI` and `NVRTC` functions, which use the calling convention of the
/// system (`__stdcall` on 32-bit Windows, C everywhere else).
struct Api {
    init: unsafe extern "system" fn(c_uint) -> c_int,
    device_get_count: unsafe extern "system" fn(*mut c_int) -> c_int,
    device_get: unsafe extern "system" fn(*mut c_int, c_int) -> c_int,
    device_get_name: unsafe extern "system" fn(*mut c_char, c_int, c_int) -> c_int,
    ctx_create: unsafe extern "system" fn(*mut Handle, c_uint, c_int) -> c_int,
    ctx_push: unsafe extern "system" fn(Handle) -> c_int,
    ctx_pop: unsafe extern "system" fn(*mut Handle) -> c_int,
    ctx_synchronize: unsafe extern "system" fn() -> c_int,
    module_load_data: unsafe extern "system" fn(*mut Handle, *const c_void) -> c_int,
    module_get_function: unsafe extern "system" fn(*mut Handle, Handle, *const c_char) -> c_int,
    mem_alloc: unsafe extern "system" fn(*mut DevicePtr, usize) -> c_int,
    mem_free: unsafe extern "system" fn(DevicePtr) -> c_int,
    memcpy_h_to_d: unsafe extern "system" fn(DevicePtr, *const c_void, usize) -> c_int,
    memcpy_d_to_h: unsafe extern "system" fn(*mut c_void, DevicePtr, usize) -> c_int,
    launch_kernel: unsafe extern "system" fn(
        Handle,
        c_uint,
        c_uint,
        c_uint,
        c_uint,
        c_uint,
        c_uint,
        c_uint,
        Handle,
        *mut *mut c_void,
        *mut *mut c_void,
    ) -> c_int,
    rtc_create_program: unsafe extern "system" fn(
        *mut Handle,
        *const c_char,
        *const c_char,
        c_int,
        *const *const c_char,
        *const *const c_char,
    ) -> c_int,
    rtc_compile_program: unsafe extern "system" fn(Handle, c_int, *const *const c_char) -> c_int,
    rtc_get_ptx_size: unsafe extern "system" fn(Handle, *mut usize) -> c_int,
    rtc_get_ptx: unsafe extern "system" fn(Handle, *mut c_char) -> c_int,
    rtc_get_log_size: unsafe extern "system" fn(Handle, *mut usize) -> c_int,
    rtc_get_log: unsafe extern "system" fn(Handle, *mut c_char) -> c_int,
}

impl Api {
    fn load() -> Result<Api, String> {
        #[cfg(unix)]
        let (drivers, compilers): (Vec<String>, Vec<String>) = (
            vec!["libcuda.so.1".into(), "libcuda.so".into()],
            ["libnvrtc.so", "libnvrtc.so.13", "libnvrtc.so.12", "libnvrtc.so.11.2", "libnvrtc.so.11"]
                .map(String::from)
                .to_vec(),
        );
        #[cfg(windows)]
        let (drivers, compilers): (Vec<String>, Vec<String>) = (
            vec!["nvcuda.dll".into()],
            crate::dynamic::cuda_toolkit(&["nvrtc64_130_0.dll", "nvrtc64_120_0.dll", "nvrtc64_112_0.dll"]),
        );
        let driver =
            Library::open(&drivers).map_err(|why| format!("the CUDA driver is not installed ({why})"))?;
        let rtc = Library::open(&compilers)
            .map_err(|why| format!("the CUDA run-time compiler is not installed ({why})"))?;
        // SAFETY: each field has the type that `cuda.h` and `nvrtc.h` declare for the
        // function of that name: `CUresult` and `nvrtcResult` are C enumerations, a
        // `CUdevice` is an `int`, a `CUdeviceptr` is a 64-bit integer, and contexts,
        // modules, functions, streams and programs are pointers.
        unsafe {
            Ok(Api {
                init: driver.function(c"cuInit")?,
                device_get_count: driver.function(c"cuDeviceGetCount")?,
                device_get: driver.function(c"cuDeviceGet")?,
                device_get_name: driver.function(c"cuDeviceGetName")?,
                ctx_create: driver.function(c"cuCtxCreate_v2")?,
                ctx_push: driver.function(c"cuCtxPushCurrent_v2")?,
                ctx_pop: driver.function(c"cuCtxPopCurrent_v2")?,
                ctx_synchronize: driver.function(c"cuCtxSynchronize")?,
                module_load_data: driver.function(c"cuModuleLoadData")?,
                module_get_function: driver.function(c"cuModuleGetFunction")?,
                mem_alloc: driver.function(c"cuMemAlloc_v2")?,
                mem_free: driver.function(c"cuMemFree_v2")?,
                memcpy_h_to_d: driver.function(c"cuMemcpyHtoD_v2")?,
                memcpy_d_to_h: driver.function(c"cuMemcpyDtoH_v2")?,
                launch_kernel: driver.function(c"cuLaunchKernel")?,
                rtc_create_program: rtc.function(c"nvrtcCreateProgram")?,
                rtc_compile_program: rtc.function(c"nvrtcCompileProgram")?,
                rtc_get_ptx_size: rtc.function(c"nvrtcGetPTXSize")?,
                rtc_get_ptx: rtc.function(c"nvrtcGetPTX")?,
                rtc_get_log_size: rtc.function(c"nvrtcGetProgramLogSize")?,
                rtc_get_log: rtc.function(c"nvrtcGetProgramLog")?,
            })
        }
    }
}

fn ok(what: &str, status: c_int) -> Result<(), String> {
    if status == SUCCESS { Ok(()) } else { Err(format!("CUDA: {what} failed with status {status}")) }
}

struct Inner {
    api: Api,
    /// The name of the device: `cuda` for the first GPU, `cuda:n` for the others.
    label: &'static str,
    context: Handle,
    /// The functions of the module, in the order of `Kernel::ALL`.
    functions: Vec<Handle>,
    /// The name of the GPU.
    name: String,
    gate: Mutex<Launched>,
}

/// What is known of the kernels that were launched.
#[derive(Default)]
struct Launched {
    /// Whether there are some that nobody has waited for.
    under_way: bool,
    /// The error of waiting for others, if nobody was told.
    failed: Option<String>,
}

// SAFETY: a CUDA context and the functions of its modules may be used from any thread on
// which the context is current. Every use holds `gate` and makes the context current for
// its duration. The context lives as long as the process.
unsafe impl Send for Inner {}
// SAFETY: as above.
unsafe impl Sync for Inner {}

/// The context of a device, current on this thread while the value lives, under the gate.
struct Current<'a> {
    inner: &'a Inner,
    launched: MutexGuard<'a, Launched>,
}

impl<'a> Current<'a> {
    fn enter(inner: &'a Inner) -> Result<Current<'a>, String> {
        let gate = inner.gate.lock().unwrap_or_else(PoisonError::into_inner);
        // SAFETY: the context is live, and it is current on no thread, because every
        // holder of the gate pops it before it releases the gate.
        ok("cuCtxPushCurrent", unsafe { (inner.api.ctx_push)(inner.context) })?;
        Ok(Current { inner, launched: gate })
    }

    /// Waits for the kernels that were launched. An error is kept until [`Current::finish`] tells it.
    fn wait(&mut self) {
        if std::mem::take(&mut self.launched.under_way) {
            // SAFETY: the context is current.
            let waited = ok("cuCtxSynchronize", unsafe { (self.inner.api.ctx_synchronize)() });
            if let Err(why) = waited {
                self.launched.failed.get_or_insert(why);
            }
        }
    }

    /// Waits for the kernels that were launched. `Err` if any failed since the last time.
    fn finish(&mut self) -> Result<(), String> {
        self.wait();
        self.launched.failed.take().map_or(Ok(()), Err)
    }
}

impl Drop for Current<'_> {
    fn drop(&mut self) {
        let mut popped: Handle = std::ptr::null_mut();
        // SAFETY: this thread pushed the context in `enter` and has not popped it.
        unsafe { (self.inner.api.ctx_pop)(&mut popped) };
    }
}

/// The CUDA launcher. Clones share one device.
#[derive(Clone)]
pub struct Cuda(Arc<Inner>);

pub struct CudaBuffer {
    raw: DevicePtr,
    len: usize,
    owner: Arc<Inner>,
}

impl Drop for CudaBuffer {
    fn drop(&mut self) {
        if let Ok(mut current) = Current::enter(&self.owner) {
            // Whether `cuMemFree` waits for the kernels that use the memory is not promised.
            current.wait();
            // SAFETY: `raw` was returned by `cuMemAlloc` in this context and is freed once; no kernel uses it.
            unsafe { (self.owner.api.mem_free)(self.raw) };
        }
    }
}

impl Cuda {
    /// Opens the first GPU, compiles the kernels and loads them. `Err` says why there is
    /// no device.
    pub fn open() -> Result<Cuda, String> {
        Cuda::open_device(0)
    }

    /// The number of GPUs that the driver reports, at most [`LABELS`]`.len()`; `Err` says
    /// why there is none.
    pub fn count() -> Result<usize, String> {
        let api = Api::load()?;
        // SAFETY: `cuInit` takes flags, which must be zero.
        ok("cuInit", unsafe { (api.init)(0) })?;
        let mut count: c_int = 0;
        // SAFETY: the number of devices is written to `count`.
        ok("cuDeviceGetCount", unsafe { (api.device_get_count)(&mut count) })?;
        Ok((count.max(0) as usize).min(LABELS.len()))
    }

    /// Opens the GPU of that ordinal, compiles the kernels and loads them. `Err` says why
    /// there is no such device.
    pub fn open_device(ordinal: usize) -> Result<Cuda, String> {
        let label = *LABELS.get(ordinal).ok_or_else(|| format!("there is no CUDA device {ordinal}"))?;
        let api = Api::load()?;
        // SAFETY: `cuInit` takes flags, which must be zero.
        ok("cuInit", unsafe { (api.init)(0) })?;
        let mut device: c_int = 0;
        // SAFETY: the handle of the device of that ordinal is written to `device`.
        ok("cuDeviceGet", unsafe { (api.device_get)(&mut device, ordinal as c_int) }).map_err(|why| {
            if ordinal == 0 {
                format!("this machine has no CUDA device ({why})")
            } else {
                format!("this machine has no CUDA device {ordinal} ({why})")
            }
        })?;
        let mut text = [0 as c_char; 256];
        // SAFETY: the buffer and its length are passed together; the name is written as a
        // NUL-terminated string.
        let named = unsafe { (api.device_get_name)(text.as_mut_ptr(), text.len() as c_int, device) };
        let name = if named == SUCCESS {
            let bytes: Vec<u8> = text.iter().take_while(|c| **c != 0).map(|c| *c as u8).collect();
            String::from_utf8_lossy(&bytes).into_owned()
        } else {
            "a CUDA device".to_string()
        };

        // The kernels: CUDA C++ to PTX.
        let source = CString::new(format!("{}{}", kernels::CUDA, kernels::SOURCE))
            .map_err(|_| "the kernel source contains a NUL byte".to_string())?;
        let mut program: Handle = std::ptr::null_mut();
        // SAFETY: the source and the name are NUL-terminated; there are no headers.
        ok("nvrtcCreateProgram", unsafe {
            (api.rtc_create_program)(
                &mut program,
                source.as_ptr(),
                c"streamlog_kernels.cu".as_ptr(),
                0,
                std::ptr::null(),
                std::ptr::null(),
            )
        })?;
        // SAFETY: the program is live; no options.
        let compiled = unsafe { (api.rtc_compile_program)(program, 0, std::ptr::null()) };
        if compiled != SUCCESS {
            let mut size = 0usize;
            // SAFETY: the size of the log, with its NUL, is written to `size`.
            unsafe { (api.rtc_get_log_size)(program, &mut size) };
            let mut log = vec![0u8; size.max(1)];
            // SAFETY: the buffer has the size that NVRTC reported for the log.
            unsafe { (api.rtc_get_log)(program, log.as_mut_ptr().cast()) };
            let log = String::from_utf8_lossy(&log).trim_end_matches('\0').to_string();
            return Err(format!("the kernels do not compile for CUDA (status {compiled}): {log}"));
        }
        let mut size = 0usize;
        // SAFETY: the size of the PTX text, with its NUL, is written to `size`.
        ok("nvrtcGetPTXSize", unsafe { (api.rtc_get_ptx_size)(program, &mut size) })?;
        let mut ptx = vec![0u8; size.max(1)];
        // SAFETY: the buffer has the size that NVRTC reported for the PTX text.
        ok("nvrtcGetPTX", unsafe { (api.rtc_get_ptx)(program, ptx.as_mut_ptr().cast()) })?;

        let mut context: Handle = std::ptr::null_mut();
        // SAFETY: a new context for the device with default flags; it becomes current on
        // this thread.
        ok("cuCtxCreate", unsafe { (api.ctx_create)(&mut context, 0, device) })?;
        let mut module: Handle = std::ptr::null_mut();
        // SAFETY: the context is current; the image is NUL-terminated PTX text.
        let loaded =
            ok("cuModuleLoadData", unsafe { (api.module_load_data)(&mut module, ptx.as_ptr().cast()) });
        let mut functions = Vec::with_capacity(Kernel::ALL.len());
        let mut failure = loaded.err();
        if failure.is_none() {
            for kernel in Kernel::ALL {
                let name =
                    CString::new(kernel.name()).map_err(|_| "a kernel name with a NUL byte".to_string())?;
                let mut function: Handle = std::ptr::null_mut();
                // SAFETY: the module is loaded and the name is NUL-terminated.
                let found = unsafe { (api.module_get_function)(&mut function, module, name.as_ptr()) };
                if let Err(why) = ok(&format!("cuModuleGetFunction for `{}`", kernel.name()), found) {
                    failure = Some(why);
                    break;
                }
                functions.push(function);
            }
        }
        // The context is left current on no thread: every operation pushes it.
        let mut popped: Handle = std::ptr::null_mut();
        // SAFETY: `cuCtxCreate` made the context current on this thread.
        unsafe { (api.ctx_pop)(&mut popped) };
        match failure {
            Some(why) => Err(why),
            None => {
                Ok(Cuda(Arc::new(Inner { api, label, context, functions, name, gate: Mutex::default() })))
            }
        }
    }

    /// The name of the GPU.
    pub fn device_name(&self) -> &str {
        &self.0.name
    }

    fn read(&self, buffer: &CudaBuffer, first: usize, out: &mut [u32]) -> Result<(), String> {
        if out.is_empty() {
            return Ok(());
        }
        let mut current = Current::enter(&self.0)?;
        current.finish()?;
        // SAFETY: the callers have checked that the range lies within the buffer; the
        // copy is synchronous and fills `out`.
        ok("cuMemcpyDtoH", unsafe {
            (self.0.api.memcpy_d_to_h)(out.as_mut_ptr().cast(), buffer.raw + 4 * first as u64, 4 * out.len())
        })
    }
}

impl Launcher for Cuda {
    type Buffer = CudaBuffer;

    fn name(&self) -> &str {
        self.0.label
    }

    fn alloc(&self, len: usize) -> Result<CudaBuffer, String> {
        // An allocation of zero bytes is an error in CUDA: an empty buffer gets one element.
        let bytes = len.max(1).checked_mul(4).ok_or("a buffer that large has no size")?;
        let _current = Current::enter(&self.0)?;
        let mut raw: DevicePtr = 0;
        // SAFETY: the context is current; the address is written to `raw`.
        match unsafe { (self.0.api.mem_alloc)(&mut raw, bytes) } {
            OUT_OF_MEMORY => return Err(format!("CUDA: a buffer of {} MiB is {TOO_LARGE}", bytes >> 20)),
            status => ok("cuMemAlloc", status)?,
        }
        Ok(CudaBuffer { raw, len, owner: self.0.clone() })
    }

    fn upload(&self, data: &[u32]) -> Result<CudaBuffer, String> {
        let buffer = self.alloc(data.len())?;
        if !data.is_empty() {
            let _current = Current::enter(&self.0)?;
            // SAFETY: the buffer has room for `data.len()` elements; the copy is
            // synchronous.
            ok("cuMemcpyHtoD", unsafe {
                (self.0.api.memcpy_h_to_d)(buffer.raw, data.as_ptr().cast(), 4 * data.len())
            })?;
        }
        Ok(buffer)
    }

    fn download(&self, buffer: &CudaBuffer, len: usize) -> Result<Vec<u32>, String> {
        if len > buffer.len {
            return Err(format!("download: {len} of {} elements", buffer.len));
        }
        let mut out = vec![0u32; len];
        self.read(buffer, 0, &mut out)?;
        Ok(out)
    }

    fn peek(&self, buffer: &CudaBuffer, index: usize) -> Result<u32, String> {
        if index >= buffer.len {
            return Err(format!("peek: element {index} of {}", buffer.len));
        }
        let mut out = [0u32];
        self.read(buffer, index, &mut out)?;
        Ok(out[0])
    }

    /// The kernels of one stream, the default one, run in the order of their launches, and nobody waits
    /// for them here.
    fn run(&self, launches: &[Launch<'_, CudaBuffer>]) -> Result<(), String> {
        let mut current = Current::enter(&self.0)?;
        for Launch { kernel, n, parameters, inputs, outputs } in launches {
            current.launched.under_way = true;
            let addresses = inputs.iter().chain(outputs).map(|b| b.raw).collect();
            self.launched(*kernel, *n, parameters, addresses)?;
        }
        Ok(())
    }

    fn finish(&self) -> Result<(), String> {
        Current::enter(&self.0)?.finish()
    }
}

impl Cuda {
    /// Launches a kernel; the context is current.
    fn launched(
        &self,
        kernel: Kernel,
        n: usize,
        parameters: &[u32],
        mut addresses: Vec<DevicePtr>,
    ) -> Result<(), String> {
        let position = Kernel::ALL.iter().position(|k| *k == kernel).ok_or("an unknown kernel")?;
        let blocks =
            c_uint::try_from(n.div_ceil(BLOCK)).map_err(|_| "a grid that large has no size".to_string())?;
        let mut values = kernels::by_value(parameters)?;
        // CUDA takes an array of pointers to the argument values, and copies the values
        // before it returns.
        let mut arguments: Vec<*mut c_void> = std::iter::once(values.as_mut_ptr().cast())
            .chain(addresses.iter_mut().map(|a| (a as *mut DevicePtr).cast()))
            .collect();
        // SAFETY: the context is current. The function takes the parameters by value, a
        // structure of as many 32-bit integers as `values` has, and as many pointers as there are
        // addresses (the inputs, the outputs, in the order of the kernel): `arguments` points to them, and
        // they are live. The grid has
        // whole blocks; the indices at and above `n` do nothing, by the first line of
        // every kernel. No buffer is freed before the kernels that use it are done (`CudaBuffer::drop`).
        ok(&format!("the kernel `{}`", kernel.name()), unsafe {
            (self.0.api.launch_kernel)(
                self.0.functions[position],
                blocks,
                1,
                1,
                BLOCK as c_uint,
                1,
                1,
                0,
                std::ptr::null_mut(),
                arguments.as_mut_ptr(),
                std::ptr::null_mut(),
            )
        })
    }
}
