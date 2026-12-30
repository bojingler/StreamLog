//! The Metal device: the kernels of `streamlog-delta` on an Apple GPU.
//!
//! Metal is an Objective-C API. This module talks to it through the Objective-C runtime
//! directly ([`crate::objc`]). It needs about twenty methods, and it has no dependency.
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

use crate::objc::{Id, Object, Pool, describe, ns_string, send, text_of};
use std::collections::VecDeque;
use std::ffi::c_void;
use std::sync::{Arc, Mutex, MutexGuard, PoisonError};
use streamlog_delta::TOO_LARGE;
use streamlog_delta::kernels::{self, Kernel};
use streamlog_delta::parallel::{Launch, Launcher};
use streamlog_memory::Beside;

/// The threads of a group at most. Metal allows 1,024, but an index of many kernels works on a
/// whole block of elements, so a grid is short, and groups that large leave cores without work
/// (M4 Max: 64 took 10 % less time than 1,024 on a closure of 20.4 million rows).
const GROUP: usize = 64;

#[link(name = "Metal", kind = "framework")]
unsafe extern "C" {
    unsafe fn MTLCreateSystemDefaultDevice() -> Id;
}

// `MTLCreateSystemDefaultDevice` finds no device in a command-line program on some
// machines unless CoreGraphics is loaded.
#[link(name = "CoreGraphics", kind = "framework")]
unsafe extern "C" {}

/// `MTLSize`.
#[repr(C)]
#[derive(Clone, Copy)]
struct Size {
    width: usize,
    height: usize,
    depth: usize,
}

struct Inner {
    device: Object,
    queue: Object,
    /// The pipeline state of every kernel, in the order of `Kernel::ALL`, with the width
    /// of its thread groups.
    pipelines: Vec<(Object, usize)>,
    /// The name of the GPU, for diagnostics.
    gpu: String,
    /// The bytes that the GPU can use well, if it shares the memory of the machine.
    shared: Option<usize>,
    /// Held by every operation that reads or writes the memory of a buffer; the kernels that
    /// were started and may not be done.
    gate: Mutex<VecDeque<Started>>,
}

/// A command buffer that was committed, and the names of its kernels.
struct Started {
    commands: Object,
    kernels: Vec<&'static str>,
}

impl Started {
    /// Its error, if it is done and failed.
    fn error(&self) -> Result<(), String> {
        let _pool = Pool::new();
        // SAFETY: `error` takes no argument and returns nil or an autoreleased NSError, which
        // the pool of this scope keeps.
        unsafe {
            let error = send!(self.commands.0, c"error"; Id);
            if error.is_null() {
                return Ok(());
            }
            Err(format!("`{}` failed on Metal: {}", self.kernels.join("`, `"), describe(error)))
        }
    }

    /// Whether it is done and did not fail.
    fn completed(&self) -> bool {
        const COMPLETED: usize = 4; // MTLCommandBufferStatusCompleted
        // SAFETY: `status` takes no argument and returns an NSUInteger.
        unsafe { send!(self.commands.0, c"status"; usize) == COMPLETED }
    }
}

/// Waits for everything that was started, and returns the first error.
fn finish(started: &mut VecDeque<Started>) -> Result<(), String> {
    // Those that use no buffer in common may end in any order.
    for one in started.iter().rev() {
        // SAFETY: `waitUntilCompleted` takes no argument; the buffer was committed.
        unsafe { send!(one.commands.0, c"waitUntilCompleted"; ()) };
    }
    started.drain(..).map(|s| s.error()).fold(Ok(()), Result::and)
}

/// The Metal launcher. Clones share one device.
#[derive(Clone)]
pub struct Metal(Arc<Inner>);

/// A buffer of 32-bit elements in memory that the CPU and the GPU share.
pub struct MetalBuffer {
    raw: Object,
    len: usize,
    /// It counts against the memory limit of the process if the GPU shares the memory of the machine.
    _held: Option<Beside>,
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

        // SAFETY: `hasUnifiedMemory` takes no argument and returns a BOOL, and
        // `recommendedMaxWorkingSetSize` takes none and returns a uint64_t.
        let (unified, most) = unsafe {
            (
                send!(device.0, c"hasUnifiedMemory"; i8) != 0,
                send!(device.0, c"recommendedMaxWorkingSetSize"; u64),
            )
        };
        // A GPU of an Intel Mac may have memory of its own.
        let shared = unified.then(|| usize::try_from(most).unwrap_or(usize::MAX));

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
            pipelines.push((state, width.clamp(1, GROUP)));
        }

        // SAFETY: `newCommandQueue` takes no argument and returns an owned queue or nil.
        let queue = unsafe { send!(device.0, c"newCommandQueue"; Id) };
        if queue.is_null() {
            return Err("Metal gave no command queue".into());
        }
        Ok(Metal(Arc::new(Inner {
            device,
            queue: Object(queue),
            pipelines,
            gpu,
            shared,
            gate: Mutex::default(),
        })))
    }

    /// The name of the GPU.
    pub fn gpu(&self) -> &str {
        &self.0.gpu
    }

    fn gate(&self) -> MutexGuard<'_, VecDeque<Started>> {
        self.0.gate.lock().unwrap_or_else(PoisonError::into_inner)
    }

    /// The memory of a buffer.
    ///
    /// # Safety
    /// The caller holds the gate of the device, no kernel that uses the buffer is under way, and the
    /// pointer is used for at most `buffer.len` elements while the gate is held.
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

    /// Metal hands out more memory than the machine has.
    fn room(&self) -> Option<usize> {
        // SAFETY: `currentAllocatedSize` takes no argument and returns an NSUInteger.
        let held = || unsafe { send!(self.0.device.0, c"currentAllocatedSize"; usize) };
        self.0.shared.map(|most| crate::shared_room(most, held()))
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
            return Err(format!("Metal: a buffer of {} MiB is {TOO_LARGE}", bytes >> 20));
        }
        Ok(MetalBuffer { raw: Object(raw), len, _held: self.0.shared.map(|_| Beside::new(bytes)) })
    }

    fn upload(&self, data: &[u32]) -> Result<MetalBuffer, String> {
        let buffer = self.alloc(data.len())?;
        let _gate = self.gate();
        // SAFETY: the gate is held; the buffer was just allocated, so no kernel uses it, with room for
        // `data.len()` elements, and the two regions cannot overlap.
        unsafe { std::ptr::copy_nonoverlapping(data.as_ptr(), self.contents(&buffer)?, data.len()) };
        Ok(buffer)
    }

    fn download(&self, buffer: &MetalBuffer, len: usize) -> Result<Vec<u32>, String> {
        if len > buffer.len {
            return Err(format!("download: {len} of {} elements", buffer.len));
        }
        let mut gate = self.gate();
        finish(&mut gate)?;
        let mut out = vec![0u32; len];
        // SAFETY: the gate is held and nothing is under way, so no kernel writes the buffer; it holds at least
        // `len` elements, and `out` is a separate allocation of that length.
        unsafe { std::ptr::copy_nonoverlapping(self.contents(buffer)?.cast_const(), out.as_mut_ptr(), len) };
        Ok(out)
    }

    fn peek(&self, buffer: &MetalBuffer, index: usize) -> Result<u32, String> {
        if index >= buffer.len {
            return Err(format!("peek: element {index} of {}", buffer.len));
        }
        let mut gate = self.gate();
        finish(&mut gate)?;
        // SAFETY: the gate is held, nothing is under way, and the index is within the buffer.
        Ok(unsafe { self.contents(buffer)?.add(index).read() })
    }

    /// One command buffer with one encoder, whose dispatches run one after another. Apple's
    /// documentation says that Metal tracks the buffers bound to an encoder; the barrier
    /// between two dispatches makes what the first wrote visible to the second whatever it does.
    /// It is committed and not waited for. A command buffer keeps the buffers that it uses until it is
    /// done (its `retainedReferences`, which `commandBuffer` sets), so whoever holds one may drop it.
    fn run(&self, launches: &[Launch<'_, MetalBuffer>]) -> Result<(), String> {
        const BUFFERS: usize = 1; // MTLBarrierScopeBuffers
        let mut gate = self.gate();
        while gate.front().is_some_and(Started::completed) {
            gate.pop_front();
        }
        let _pool = Pool::new();
        // SAFETY: every receiver below is live: the queue and the states are owned by
        // `self`, the buffers by the caller, and the command buffer and the encoder are
        // autoreleased objects kept alive by the pool of this scope. Each selector is
        // sent with the C signature of its method:
        //   commandBuffer, computeCommandEncoder               -> id
        //   setComputePipelineState:(id)
        //   setBytes:(const void*) length:(NSUInteger) atIndex:(NSUInteger)
        //   setBuffer:(id) offset:(NSUInteger) atIndex:(NSUInteger)
        //   dispatchThreadgroups:(MTLSize) threadsPerThreadgroup:(MTLSize)
        //   memoryBarrierWithScope:(MTLBarrierScope, an NSUInteger)
        //   endEncoding, commit
        // `setBytes` copies the parameters before it returns. The command buffer goes to those that
        // are under way before the gate is given up, and the host touches no memory of a buffer before
        // it has waited for them.
        unsafe {
            let commands = send!(self.0.queue.0, c"commandBuffer"; Id);
            let encoder = send!(commands, c"computeCommandEncoder"; Id);
            if commands.is_null() || encoder.is_null() {
                return Err("Metal gave no command buffer".into());
            }
            let mut unknown = false;
            for (k, Launch { kernel, n, parameters, inputs, outputs }) in launches.iter().enumerate() {
                let Some(position) = Kernel::ALL.iter().position(|k| k == kernel) else {
                    unknown = true;
                    break;
                };
                let (state, width) = &self.0.pipelines[position];
                if k > 0 {
                    send!(encoder, c"memoryBarrierWithScope:", BUFFERS => usize; ());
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
            }
            // An encoder must be ended before it is released, whatever happened.
            send!(encoder, c"endEncoding"; ());
            if unknown {
                return Err("an unknown kernel".into());
            }
            let mut kernels: Vec<&str> = launches.iter().map(|l| l.kernel.name()).collect();
            kernels.dedup();
            let commands = Object::retained(commands, "a command buffer")?;
            send!(commands.0, c"commit"; ());
            gate.push_back(Started { commands, kernels });
        }
        Ok(())
    }

    fn finish(&self) -> Result<(), String> {
        finish(&mut self.gate())
    }
}
