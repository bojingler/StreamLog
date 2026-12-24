//! The Apple Neural Engine, through Core ML: the products of the dense plan (A8) only.
//!
//! **The program.** A Core ML program of three operations, written here as the bytes of the
//! public model format (the protobuf of `Model.proto`, `FeatureTypes.proto` and `MIL.proto`
//! of apple/coremltools, BSD-3; only the field numbers are taken from them):
//!
//! ```text
//! c = cast(greater(matmul(a, b), 0), fp16)        a, b: m × m in fp16, every entry 0 or 1
//! ```
//!
//! one per size class (`m`, the size rounded up to a multiple of 512), built at its first
//! use and kept. A matrix of `n` constants sits in the corner of the `m × m` one, the rest
//! zero, so the corner of the result is the product of the corners.
//!
//! **Exact.** Every entry of `a · b` is a sum of products of 0 and 1. A sum of terms that
//! are not negative, however it is rounded, is positive if one term is and zero if none
//! is, and fp16 holds every sum up to 16,384 terms (65,504 is its largest number). So
//! `greater(…, 0)` is the Boolean product whatever unit runs it and however it adds.
//!
//! **Control.** The models load with the compute units "CPU and Neural Engine". Before a
//! size class is used, `MLComputePlan` (macOS 14.4) is read: [`Multiplier::takes`] is true
//! only for the sizes where it plans the product on the Neural Engine. Core ML does not
//! say where a prediction ran; its plan is what there is. The private routes below Core
//! ML are not used.
//!
//! **Loading.** Core ML is loaded with `dlopen`, so that a system without it, or without
//! the functions needed, starts and simply has no device `ane`. Everything is reached
//! through the Objective-C runtime ([`crate::objc`]); loads report to completion handlers,
//! blocks written by hand. A model is compiled from a file in a directory of the process
//! under the system's temporary directory, removed as soon as the model is loaded.

use crate::dynamic::Library;
use crate::objc::{
    Block, Handler, Id, Object, Pool, class, describe, elements, integers, is_a, ns_array, ns_integer,
    ns_string, send, text_of,
};
use std::collections::BTreeMap;
use std::ffi::c_void;
use std::sync::{Arc, Mutex, OnceLock, PoisonError};
use std::time::Duration;
use streamlog_delta::datalog::DENSE_MAX;
use streamlog_delta::device::Res;
use streamlog_delta::{Multiplier, Workers};

/// The sizes of the matrices are rounded up to a multiple of this.
pub const CLASS: usize = 512;

/// `MLComputeUnitsCPUAndNeuralEngine`.
const CPU_AND_NEURAL_ENGINE: isize = 3;
/// `MLMultiArrayDataTypeFloat16` and `…Float32`.
const FLOAT16: isize = 0x10000 | 16;
const FLOAT32: isize = 0x10000 | 32;
/// 1.0 in fp16.
const ONE: u16 = 0x3C00;

/// How long a load of a model or a plan may take. The first load of a large model for the
/// Neural Engine compiles it for the engine, which took half a second at 4096.
const LOAD: Duration = Duration::from_secs(600);

/// Core ML, loaded once, and the reason if it cannot be.
fn core_ml() -> Result<Library, String> {
    static LOADED: OnceLock<Result<Library, String>> = OnceLock::new();
    LOADED.get_or_init(|| Library::open(&["/System/Library/Frameworks/CoreML.framework/CoreML"])).clone()
}

/// One size class: the model, and whether `MLComputePlan` puts the product on the Neural
/// Engine.
struct Size {
    model: Object,
    on_engine: bool,
    /// A model is used by one prediction at a time.
    gate: Mutex<()>,
}

struct Inner {
    /// The cores of the Neural Engine.
    cores: isize,
    /// The size classes built so far, by size.
    sizes: Mutex<BTreeMap<usize, Arc<Size>>>,
}

/// The Neural Engine. Clones share it.
#[derive(Clone)]
pub struct Ane(Arc<Inner>);

impl std::fmt::Debug for Ane {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(f, "Ane({} cores)", self.0.cores)
    }
}

impl Ane {
    /// Finds the Neural Engine. `Err` says why there is none.
    pub fn open() -> Result<Ane, String> {
        let library = core_ml().map_err(|why| format!("Core ML cannot be loaded: {why}"))?;
        // SAFETY: `MLAllComputeDevices` (macOS 14) takes nothing and returns an
        // autoreleased NSArray of compute devices.
        let all: unsafe extern "C" fn() -> Id = unsafe { library.function(c"MLAllComputeDevices") }
            .map_err(|_| "Core ML has no MLAllComputeDevices: the Neural Engine needs macOS 14.4 or later")?;
        class(c"MLComputePlan").map_err(|_| {
            "Core ML has no MLComputePlan: the Neural Engine needs macOS 14.4 or later".to_string()
        })?;
        let _pool = Pool::new();
        // SAFETY: as above; every element is a live object while the pool is held, and
        // `totalCoreCount` of an `MLNeuralEngineComputeDevice` returns an NSInteger.
        let cores = unsafe {
            elements(all())
                .into_iter()
                .find(|d| is_a(*d, c"MLNeuralEngineComputeDevice"))
                .map(|d| send!(d, c"totalCoreCount"; isize))
        };
        let cores = cores.ok_or("this machine has no Neural Engine")?;
        Ok(Ane(Arc::new(Inner { cores, sizes: Mutex::new(BTreeMap::new()) })))
    }

    /// The cores of the Neural Engine.
    pub fn cores(&self) -> isize {
        self.0.cores
    }

    /// The size class of `n` constants, built at its first use.
    fn size(&self, n: usize) -> Res<Arc<Size>> {
        if n > DENSE_MAX {
            return Err(format!("the Neural Engine takes products of up to {DENSE_MAX} constants, not {n}"));
        }
        let m = n.max(1).div_ceil(CLASS) * CLASS;
        let mut sizes = self.0.sizes.lock().unwrap_or_else(PoisonError::into_inner);
        if let Some(size) = sizes.get(&m) {
            return Ok(size.clone());
        }
        let size = Arc::new(build(m).map_err(|why| format!("the Core ML program of size {m}: {why}"))?);
        sizes.insert(m, size.clone());
        Ok(size)
    }

    /// The sizes built so far, each with whether `MLComputePlan` puts it on the Neural Engine.
    pub fn planned(&self) -> Vec<(usize, bool)> {
        let sizes = self.0.sizes.lock().unwrap_or_else(PoisonError::into_inner);
        sizes.iter().map(|(m, s)| (*m, s.on_engine)).collect()
    }
}

/// A directory of this process for the files of a model, removed with everything in it
/// when this value is dropped.
struct Scratch(std::path::PathBuf);

impl Drop for Scratch {
    fn drop(&mut self) {
        let _ = std::fs::remove_dir_all(&self.0);
    }
}

/// The model of size `m` and its plan.
///
/// The program is written to a file and compiled with `compileModelAtURL:error:`, then
/// loaded from the compiled files, which are removed once the model and the plan are
/// loaded. Loading it from memory (`modelAssetWithSpecificationData:`) works too, but then
/// Core ML writes dozens of lines of its compiler's flags to standard error at every load.
fn build(m: usize) -> Res<Size> {
    let _pool = Pool::new();
    let dir = std::env::temp_dir().join(format!("streamlog-ane-{}-{m}", std::process::id()));
    let _ = std::fs::remove_dir_all(&dir);
    std::fs::create_dir(&dir).map_err(|e| format!("{}: {e}", dir.display()))?;
    let scratch = Scratch(dir);
    let source = scratch.0.join("product.mlmodel");
    std::fs::write(&source, specification(m)).map_err(|e| format!("{}: {e}", source.display()))?;
    let path = ns_string(&source.to_string_lossy())?;
    // SAFETY: each message below is sent to a live object or class with its C signature:
    //   +[NSURL fileURLWithPath:(id)]                                       -> id (autoreleased)
    //   +[MLModel compileModelAtURL:(id) error:(id*)]                       -> id (autoreleased)
    //   +[MLModelAsset modelAssetWithURL:(id) error:(id*)]                  -> id (autoreleased)
    //   +[MLModelConfiguration new]                                         -> id (owned)
    //   -[MLModelConfiguration setComputeUnits:(NSInteger)]
    // The compiled model is written next to its source, inside the scratch directory.
    let (asset, configuration) = unsafe {
        let url = send!(class(c"NSURL")?, c"fileURLWithPath:", path.0 => Id; Id);
        let mut error: Id = std::ptr::null_mut();
        let compiled =
            send!(class(c"MLModel")?, c"compileModelAtURL:error:", url => Id, &mut error => *mut Id; Id);
        if compiled.is_null() {
            return Err(format!("Core ML does not compile it: {}", describe(error)));
        }
        let mut error: Id = std::ptr::null_mut();
        let asset = send!(class(c"MLModelAsset")?, c"modelAssetWithURL:error:",
            compiled => Id, &mut error => *mut Id; Id);
        if asset.is_null() {
            return Err(format!("Core ML does not load it: {}", describe(error)));
        }
        let configuration =
            Object::owned(send!(class(c"MLModelConfiguration")?, c"new"; Id), "a configuration")?;
        send!(configuration.0, c"setComputeUnits:", CPU_AND_NEURAL_ENGINE => isize; ());
        (asset, configuration)
    };

    // `+loadModelAsset:configuration:completionHandler:` of MLModel (macOS 13) and of
    // MLComputePlan (macOS 14.4): an asset, a configuration and a block of type
    // `void (^)(id, NSError *)`, which they copy.
    let load = |class_name: &std::ffi::CStr, what: &str| -> Res<Object> {
        let handler = Handler::new();
        // SAFETY: the class responds to the selector with this signature (above); the asset
        // and the configuration are live; the block is a valid block of that type, copied by
        // the method before it returns.
        unsafe {
            send!(class(class_name)?, c"loadModelAsset:configuration:completionHandler:",
                asset => Id, configuration.0 => Id, (&raw const handler.block).cast::<c_void>() => *const c_void; ());
        }
        handler.wait(LOAD, what)
    };
    let model = load(c"MLModel", "loading the model")?;
    let plan = load(c"MLComputePlan", "loading its compute plan")?;
    drop(scratch);
    // SAFETY: the plan is live; `modelStructure`, `program`, `functions`, `objectForKey:`,
    // `block` and `operations` return autoreleased objects or nil (a message to nil returns
    // nil); `computeDeviceUsageForMLProgramOperation:` takes an operation of the plan's
    // program and returns a usage or nil, whose `preferredComputeDevice` is a device.
    let on_engine = unsafe {
        let structure = send!(plan.0, c"modelStructure"; Id);
        let program = send!(structure, c"program"; Id);
        let functions = send!(program, c"functions"; Id);
        let main = ns_string("main")?;
        let function = send!(functions, c"objectForKey:", main.0 => Id; Id);
        let block = send!(function, c"block"; Id);
        let operations = elements(send!(block, c"operations"; Id));
        // The name carries the opset's prefix: `ios17.matmul`.
        let matmul = operations
            .into_iter()
            .find(|o| text_of(send!(*o, c"operatorName"; Id)).rsplit('.').next() == Some("matmul"));
        matmul.is_some_and(|o| {
            let usage = send!(plan.0, c"computeDeviceUsageForMLProgramOperation:", o => Id; Id);
            let device = send!(usage, c"preferredComputeDevice"; Id);
            is_a(device, c"MLNeuralEngineComputeDevice")
        })
    };
    Ok(Size { model, on_engine, gate: Mutex::new(()) })
}

impl Multiplier for Ane {
    fn name(&self) -> &str {
        "ane"
    }

    fn takes(&self, n: usize) -> bool {
        n > 0 && self.size(n).is_ok_and(|s| s.on_engine)
    }

    /// The model of the size is written, compiled and loaded: 0.06 to 0.1 s on an M4 Max.
    fn opening(&self) -> f64 {
        0.08
    }

    fn product(&self, a: &[u32], b: &[u32], n: usize) -> Res<Vec<u32>> {
        let w = n.div_ceil(32);
        for (name, x) in [("a", a), ("b", b)] {
            if x.len() < n * w {
                return Err(format!("product: `{name}` holds {} elements, {} are needed", x.len(), n * w));
            }
        }
        if n == 0 {
            return Ok(Vec::new());
        }
        let size = self.size(n)?;
        let m = n.div_ceil(CLASS) * CLASS;
        // The inputs, declared before the pool, so that they outlive every object that
        // points to them.
        let (mut ha, mut hb) = (halves(a, n, m), halves(b, n, m));
        let _gate = size.gate.lock().unwrap_or_else(PoisonError::into_inner);
        let _pool = Pool::new();
        let (xa, xb) = (multi_array(&mut ha, m)?, multi_array(&mut hb, m)?);
        let (ka, kb, kc) = (ns_string("a")?, ns_string("b")?, ns_string("c")?);
        // SAFETY: every receiver is live (the arrays and strings are owned here, the rest
        // autoreleased under the pool), and each selector is sent with its C signature:
        //   +[MLFeatureValue featureValueWithMultiArray:(id)]                      -> id
        //   +[NSDictionary dictionaryWithObjects:(const id*) forKeys:(const id*) count:(NSUInteger)] -> id
        //   -[MLDictionaryFeatureProvider initWithDictionary:(id) error:(id*)]     -> id (owned)
        //   -[MLModel predictionFromFeatures:(id) error:(id*)]                      -> id
        //   -[id<MLFeatureProvider> featureValueForName:(id)]                       -> id
        //   -[MLFeatureValue multiArrayValue]                                       -> id
        //   -[MLMultiArray dataType]                                                -> NSInteger
        //   -[MLMultiArray strides], -[MLMultiArray shape]                          -> id
        unsafe {
            let feature = class(c"MLFeatureValue")?;
            let va = send!(feature, c"featureValueWithMultiArray:", xa.0 => Id; Id);
            let vb = send!(feature, c"featureValueWithMultiArray:", xb.0 => Id; Id);
            let (values, keys) = ([va, vb], [ka.0, kb.0]);
            let dictionary = send!(class(c"NSDictionary")?, c"dictionaryWithObjects:forKeys:count:",
                values.as_ptr() => *const Id, keys.as_ptr() => *const Id, 2usize => usize; Id);
            let mut error: Id = std::ptr::null_mut();
            let raw = send!(class(c"MLDictionaryFeatureProvider")?, c"alloc"; Id);
            let provider = Object::owned(
                send!(raw, c"initWithDictionary:error:", dictionary => Id, &mut error => *mut Id; Id),
                "the inputs",
            )?;
            let mut error: Id = std::ptr::null_mut();
            let out = send!(size.model.0, c"predictionFromFeatures:error:",
                provider.0 => Id, &mut error => *mut Id; Id);
            if out.is_null() {
                return Err(format!("the prediction failed: {}", describe(error)));
            }
            let value = send!(out, c"featureValueForName:", kc.0 => Id; Id);
            let array = send!(value, c"multiArrayValue"; Id);
            if array.is_null() {
                return Err("the prediction has no output `c`".into());
            }
            let kind = send!(array, c"dataType"; isize);
            let (shape, strides) =
                (integers(send!(array, c"shape"; Id)), integers(send!(array, c"strides"; Id)));
            let [s0, s1] = strides[..] else {
                return Err(format!("the output has {} dimensions, not 2", strides.len()));
            };
            if shape.len() != 2 || shape.iter().any(|d| *d < n as isize) || s0 < 0 || s1 < 0 {
                return Err(format!("the output has the shape {shape:?} and the strides {strides:?}"));
            }
            let element = match kind {
                FLOAT16 => 2,
                FLOAT32 => 4,
                other => return Err(format!("the output has the data type {other:#x}")),
            };
            let reading = Reading {
                n,
                w,
                s0: s0 as usize,
                s1: s1 as usize,
                element,
                bits: vec![0; n * w],
                error: None,
            };
            read(array, reading)
        }
    }
}

/// What the handler of `getBytesWithHandler:` needs and gives.
struct Reading {
    n: usize,
    w: usize,
    s0: usize,
    s1: usize,
    /// Bytes per element: 2 (fp16) or 4 (fp32).
    element: usize,
    bits: Vec<u32>,
    error: Option<String>,
}

/// The invoke function of the block of type `void (^)(const void *bytes, NSInteger size)`.
extern "C" fn reading(block: *mut Block, bytes: *const c_void, size: isize) {
    // SAFETY: the context of the block is the `Reading` of `read`, which waits for this call
    // (the handler is called before `getBytesWithHandler:` returns) and is not touched
    // meanwhile.
    let r = unsafe { &mut *((*block).context as *mut Reading) };
    let last = (r.n - 1) * (r.s0 + r.s1);
    if bytes.is_null() || size < 0 || (last + 1) * r.element > size as usize {
        r.error = Some(format!("the output holds {size} bytes, too few for {} rows", r.n));
        return;
    }
    // SAFETY: the bytes are valid for `size` bytes during the call, and every element read
    // lies below `last`, checked above.
    let data = unsafe { std::slice::from_raw_parts(bytes.cast::<u8>(), size as usize) };
    let (n, w, s0, s1, element) = (r.n, r.w, r.s0, r.s1, r.element);
    rows(&mut r.bits, w, |i, row| {
        for j in 0..n {
            let at = (i * s0 + j * s1) * element;
            // Nonzero, either sign: fp16 by its 15 low bits, fp32 by its 31.
            let set = if element == 2 {
                u16::from_ne_bytes([data[at], data[at + 1]]) & 0x7fff != 0
            } else {
                u32::from_ne_bytes([data[at], data[at + 1], data[at + 2], data[at + 3]]) & 0x7fff_ffff != 0
            };
            if set {
                row[j / 32] |= 1 << (j % 32);
            }
        }
    });
}

/// The bits of an output array.
///
/// # Safety
/// `array` is a live `MLMultiArray` with the strides and the element size of `r`.
unsafe fn read(array: Id, mut r: Reading) -> Res<Vec<u32>> {
    let invoke = reading as extern "C" fn(*mut Block, *const c_void, isize);
    let block = Block::new(invoke as *const c_void, (&raw mut r).cast::<c_void>());
    // SAFETY: `getBytesWithHandler:` (macOS 12.3) takes a block of the type of `reading` and
    // calls it once before it returns; the block and `r` live until then.
    unsafe {
        send!(array, c"getBytesWithHandler:", (&raw const block).cast::<c_void>() => *const c_void; ())
    };
    match r.error {
        Some(why) => Err(why),
        None => Ok(r.bits),
    }
}

/// A bit matrix of `n` columns as an `m × m` matrix of 0 and 1 in fp16, row-major, zero
/// outside the first `n` rows and columns: bits at `n` or beyond are ignored.
fn halves(bits: &[u32], n: usize, m: usize) -> Vec<u16> {
    let w = n.div_ceil(32);
    let mut out = vec![0u16; m * m];
    rows(&mut out[..n * m], m, |i, row| {
        for (k, word) in bits[i * w..(i + 1) * w].iter().enumerate() {
            let mut x = *word;
            while x != 0 {
                let j = k * 32 + x.trailing_zeros() as usize;
                if j < n {
                    row[j] = ONE;
                }
                x &= x - 1;
            }
        }
    });
    out
}

/// `f(i, row)` for every row of `data`, rows of `len` elements, on the threads of `cores`: a
/// product converts three matrices, and to start threads for each took longer than to convert
/// small ones.
fn rows<T: Send>(data: &mut [T], len: usize, f: impl Fn(usize, &mut [T]) + Sync) {
    if len == 0 || data.is_empty() {
        return;
    }
    let count = data.len() / len;
    let pool = crate::pool::pool();
    let per = count.div_ceil((pool.threads() + 1).min(count.div_ceil(64)));
    // Every part takes the next chunk, whichever it is: a chunk knows its rows.
    let chunks = Mutex::new(data.chunks_mut(per * len).enumerate());
    pool.run(count.div_ceil(per), &|_| {
        let next = chunks.lock().unwrap_or_else(PoisonError::into_inner).next();
        if let Some((part, chunk)) = next {
            for (r, row) in chunk.chunks_mut(len).enumerate() {
                f(part * per + r, row);
            }
        }
    });
}

/// An `MLMultiArray` of `m × m` fp16 over the memory of `data`, which it does not own.
fn multi_array(data: &mut [u16], m: usize) -> Res<Object> {
    let shape = [ns_integer(m as isize)?, ns_integer(m as isize)?];
    let strides = [ns_integer(m as isize)?, ns_integer(1)?];
    let (shape, strides) = (ns_array(&shape)?, ns_array(&strides)?);
    let mut error: Id = std::ptr::null_mut();
    // SAFETY: `initWithDataPointer:shape:dataType:strides:deallocator:error:` takes the
    // memory, two arrays of numbers, a data type, a block or nil (nil: the memory is not
    // freed by the array) and a pointer for an error; it returns the owned array or nil.
    // The memory holds `m · m` elements and outlives the array (the caller's order).
    let array = unsafe {
        let raw = send!(class(c"MLMultiArray")?, c"alloc"; Id);
        send!(raw, c"initWithDataPointer:shape:dataType:strides:deallocator:error:",
            data.as_mut_ptr().cast::<c_void>() => *mut c_void, shape => Id, FLOAT16 => isize, strides => Id,
            std::ptr::null::<c_void>() => *const c_void, &mut error => *mut Id; Id)
    };
    if array.is_null() {
        // SAFETY: on failure the error is nil or a live NSError; a pool is held by the caller.
        return Err(format!("an input array could not be made: {}", unsafe { describe(error) }));
    }
    Ok(Object(array))
}

/// The model of size `m` in the format of Core ML (specification version 8, the ML program
/// of opset CoreML7): two inputs `a`, `b` and the output `c`, each `m × m` fp16.
pub fn specification(m: usize) -> Vec<u8> {
    let ops = [
        op(
            "matmul",
            &[
                ("x", by_name("a")),
                ("y", by_name("b")),
                ("transpose_x", by_value(boolean(false))),
                ("transpose_y", by_value(boolean(false))),
            ],
            named("p", FP16, &[m, m]),
        ),
        op("greater", &[("x", by_name("p")), ("y", by_value(zero_fp16()))], named("g", BOOL, &[m, m])),
        op("cast", &[("x", by_name("g")), ("dtype", by_value(text("fp16")))], named("c", FP16, &[m, m])),
    ];
    let block = pb(|b| {
        b.string(2, "c");
        for o in ops {
            b.msg(3, o);
        }
    });
    let function = pb(|f| {
        f.msg(1, named("a", FP16, &[m, m]));
        f.msg(1, named("b", FP16, &[m, m]));
        f.string(2, "CoreML7");
        f.entry(3, "CoreML7", block);
    });
    let program = pb(|p| {
        p.int(1, 1);
        p.entry(2, "main", function);
    });
    pb(|model| {
        model.int(1, 8);
        model.msg(
            2,
            pb(|d| {
                d.msg(1, feature("a", m));
                d.msg(1, feature("b", m));
                d.msg(10, feature("c", m));
            }),
        );
        model.msg(502, program);
    })
    .0
}

/// A protobuf message being written.
#[derive(Default)]
struct Pb(Vec<u8>);

fn pb(build: impl FnOnce(&mut Pb)) -> Pb {
    let mut p = Pb::default();
    build(&mut p);
    p
}

impl Pb {
    fn varint(&mut self, mut v: u64) {
        while v >= 0x80 {
            self.0.push((v & 0x7f) as u8 | 0x80);
            v >>= 7;
        }
        self.0.push(v as u8);
    }

    fn key(&mut self, field: u64, wire: u64) {
        self.varint(field << 3 | wire);
    }

    fn int(&mut self, field: u64, v: i64) {
        self.key(field, 0);
        self.varint(v as u64);
    }

    fn bytes(&mut self, field: u64, b: &[u8]) {
        self.key(field, 2);
        self.varint(b.len() as u64);
        self.0.extend_from_slice(b);
    }

    fn string(&mut self, field: u64, s: &str) {
        self.bytes(field, s.as_bytes());
    }

    fn msg(&mut self, field: u64, m: Pb) {
        self.bytes(field, &m.0);
    }

    /// An entry of a map from strings to messages.
    fn entry(&mut self, field: u64, key: &str, value: Pb) {
        self.msg(
            field,
            pb(|e| {
                e.string(1, key);
                e.msg(2, value);
            }),
        );
    }
}

// The data types of MIL (`MILSpec.DataType`).
const BOOL: i64 = 1;
const STRING: i64 = 2;
const FP16: i64 = 10;
/// `ArrayFeatureType.ArrayDataType.FLOAT16`.
const ARRAY_FLOAT16: i64 = 65552;

fn tensor_type(data: i64, dims: &[usize]) -> Pb {
    pb(|t| {
        t.int(1, data);
        t.int(2, dims.len() as i64);
        for n in dims {
            t.msg(3, pb(|d| d.msg(1, pb(|c| c.int(1, *n as i64)))));
        }
    })
}

fn value_type(data: i64, dims: &[usize]) -> Pb {
    pb(|v| v.msg(1, tensor_type(data, dims)))
}

fn named(name: &str, data: i64, dims: &[usize]) -> Pb {
    pb(|v| {
        v.string(1, name);
        v.msg(2, value_type(data, dims));
    })
}

/// A value given in the program: its type (a scalar) and a tensor value.
fn immediate(data: i64, tensor: Pb) -> Pb {
    pb(|v| {
        v.msg(2, value_type(data, &[]));
        v.msg(3, pb(|i| i.msg(1, tensor)));
    })
}

fn boolean(b: bool) -> Pb {
    immediate(BOOL, pb(|t| t.msg(3, pb(|v| v.bytes(1, &[u8::from(b)])))))
}

fn zero_fp16() -> Pb {
    immediate(FP16, pb(|t| t.msg(7, pb(|v| v.bytes(1, &[0, 0])))))
}

fn text(s: &str) -> Pb {
    immediate(STRING, pb(|t| t.msg(4, pb(|v| v.string(1, s)))))
}

fn by_name(name: &str) -> Pb {
    pb(|a| a.msg(1, pb(|b| b.string(1, name))))
}

fn by_value(value: Pb) -> Pb {
    pb(|a| a.msg(1, pb(|b| b.msg(2, value))))
}

fn op(kind: &str, inputs: &[(&str, Pb)], out: Pb) -> Pb {
    pb(|o| {
        o.string(1, kind);
        for (k, a) in inputs {
            o.entry(2, k, Pb(a.0.clone()));
        }
        o.msg(3, out);
    })
}

/// A feature of the model's description: an `m × m` array of fp16.
fn feature(name: &str, m: usize) -> Pb {
    pb(|f| {
        f.string(1, name);
        f.msg(
            3,
            pb(|t| {
                t.msg(
                    5,
                    pb(|a| {
                        a.int(1, m as i64);
                        a.int(1, m as i64);
                        a.int(2, ARRAY_FLOAT16);
                    }),
                )
            }),
        );
    })
}

#[cfg(test)]
mod tests {
    use super::*;

    /// The bytes of the program of the probe of 2026-12-17 (`plans/ane/probe.swift`, which
    /// Core ML compiled and ran at every size), at the start: the specification version and
    /// the first input of the description.
    #[test]
    fn the_specification_begins_as_the_probes_did() {
        let spec = specification(512);
        // field 1 (varint) = 8; field 2 (bytes) = the description, whose field 1 is input `a`
        assert_eq!(&spec[..3], &[0x08, 0x08, 0x12]);
        assert!(spec.windows(7).any(|w| w == b"CoreML7"));
        assert!(spec.windows(6).any(|w| w == b"matmul"));
    }

    #[test]
    fn every_row_is_converted_once_with_its_number() {
        // Counts around the bounds between parts, and rows of one element and of several.
        for (count, len) in [(0, 3), (1, 3), (63, 1), (64, 2), (65, 2), (129, 3), (1000, 1), (4097, 2)] {
            let mut data = vec![7usize; count * len];
            rows(&mut data, len, |i, row| {
                assert_eq!(row.len(), len);
                row.iter_mut().for_each(|x| *x = *x * 10_000 + i);
            });
            let right = (0..count * len).map(|at| 70_000 + at / len);
            assert!(data.into_iter().eq(right), "{count} rows of {len}");
        }
        rows(&mut [0u8; 0], 0, |_, _| panic!("there is no row"));
    }

    #[test]
    fn halves_ignore_the_padding_bits() {
        // n = 3: bits 0..2 count, bit 5 is padding
        let h = halves(&[0b10_0101, 0b010, 0], 3, 4);
        assert_eq!(h[..4], [ONE, 0, ONE, 0]);
        assert_eq!(h[4..8], [0, ONE, 0, 0]);
        assert!(h[8..].iter().all(|x| *x == 0));
    }
}
