//! The devices of StreamLog by name: where the batches of `@gpu all` are evaluated.
//!
//! | Name | What it is |
//! | --- | --- |
//! | `cpu` | The reference device of `streamlog-delta`: the default, and the oracle |
//! | `rows` | No device: the definition of an answer over rows of terms |
//! | `host` | The GPU kernels, run in Rust on the calling thread |
//! | `metal` | The GPU kernels on an Apple GPU |
//! | `opencl` | The GPU kernels through OpenCL, if the system has it |
//! | `cuda` | The GPU kernels through CUDA. **Unverified**: written without the hardware, never run |
//!
//! A device that the machine does not have fails to open with a reason. That is not an
//! error of a program: a run falls back to `cpu`, and a result never depends on the
//! device (`docs/device-abi.md`).

#[cfg(unix)]
pub mod cuda;
#[cfg(unix)]
pub mod dynamic;
#[cfg(target_os = "macos")]
pub mod metal;
#[cfg(unix)]
pub mod opencl;

use std::collections::BTreeMap;
use std::sync::{Arc, OnceLock};
use streamlog_core::Symbol;
use streamlog_delta::conformance;
use streamlog_delta::datalog::{self, Evaluation, Rules};
use streamlog_delta::engine::Rows;
use streamlog_delta::{ColumnEngine, Cpu, Engine, Host, Parallel, RowEngine};

/// The names of the devices, in the order in which they are listed.
pub const NAMES: [&str; 6] = ["cpu", "rows", "host", "metal", "opencl", "cuda"];

/// A GPU is opened once in a process, when it is first asked for: opening compiles the
/// kernels. Clones of a launcher share the device.
macro_rules! opened_once {
    ($name:ident, $cfg:meta, $launcher:ty, $open:expr, $absent:literal) => {
        #[cfg($cfg)]
        fn $name() -> Result<Parallel<$launcher>, String> {
            static OPENED: OnceLock<Result<$launcher, String>> = OnceLock::new();
            OPENED.get_or_init(|| $open).clone().map(Parallel)
        }

        #[cfg(not($cfg))]
        fn $name() -> Result<Parallel<Host>, String> {
            Err($absent.into())
        }
    };
}

opened_once!(metal, target_os = "macos", metal::Metal, metal::Metal::open(), "Metal exists on macOS only");
opened_once!(
    opencl,
    unix,
    opencl::OpenCl,
    opencl::OpenCl::open(),
    "the OpenCL device is not built for this system"
);
opened_once!(cuda, unix, cuda::Cuda, cuda::Cuda::open(), "the CUDA device is not built for this system");

/// The engine that evaluates the batches of a program on the named device. `ext` is
/// `ext(p)` for every GPU-eligible predicate of the program.
pub fn engine(name: &str, ext: &BTreeMap<Symbol, Rows>) -> Result<Arc<dyn Engine>, String> {
    Ok(match name {
        "cpu" => Arc::new(ColumnEngine::new(Cpu, ext)?),
        "rows" => Arc::new(RowEngine::new(ext.clone())),
        "host" => Arc::new(ColumnEngine::new(Parallel(Host), ext)?),
        "metal" => Arc::new(ColumnEngine::new(metal()?, ext)?),
        "opencl" => Arc::new(ColumnEngine::new(opencl()?, ext)?),
        "cuda" => Arc::new(ColumnEngine::new(cuda()?, ext)?),
        other => return Err(format!("there is no device `{other}`; the devices are {}", NAMES.join(", "))),
    })
}

/// `ext(p)` of the derived predicates of the rules, computed on the named device; on
/// `rows`, by the definition.
pub fn extensions(name: &str, rules: &Rules) -> Result<Evaluation, String> {
    match name {
        "cpu" => datalog::evaluate(&Cpu, rules),
        "rows" => datalog::naive(rules).map(|ext| Evaluation { ext, rounds: 0, inferences: 0 }),
        "host" => datalog::evaluate(&Parallel(Host), rules),
        "metal" => datalog::evaluate(&metal()?, rules),
        "opencl" => datalog::evaluate(&opencl()?, rules),
        "cuda" => datalog::evaluate(&cuda()?, rules),
        other => Err(format!("there is no device `{other}`")),
    }
}

/// What a launcher says about its hardware.
trait Described {
    fn described(&self) -> String;
}

impl Described for Host {
    fn described(&self) -> String {
        String::new()
    }
}

#[cfg(target_os = "macos")]
impl Described for metal::Metal {
    fn described(&self) -> String {
        self.gpu().to_string()
    }
}

#[cfg(unix)]
impl Described for opencl::OpenCl {
    fn described(&self) -> String {
        self.device_name().to_string()
    }
}

#[cfg(unix)]
impl Described for cuda::Cuda {
    fn described(&self) -> String {
        self.device_name().to_string()
    }
}

fn describe(launcher: &impl Described) -> String {
    launcher.described()
}

/// Whether the device can be opened on this machine: a description of it, or the reason
/// why not.
pub fn probe(name: &str) -> Result<String, String> {
    match name {
        "cpu" => Ok("the reference device".into()),
        "rows" => Ok("the definition, over rows of terms".into()),
        "host" => Ok("the GPU kernels in Rust, on the calling thread".into()),
        "metal" => metal().map(|d| describe(&d.0)),
        "opencl" => opencl().map(|d| describe(&d.0)),
        "cuda" => cuda().map(|d| describe(&d.0)),
        other => Err(format!("there is no device `{other}`")),
    }
}

/// The conformance tests of `streamlog-delta` on the named device: every primitive
/// against `cpu` on generated inputs, and batches against the definition. Returns the
/// number of rounds, or the first difference.
pub fn check(name: &str, seed: u64, rounds: usize, most: usize) -> Result<usize, String> {
    match name {
        "cpu" => conformance::check(&Cpu, seed, rounds, most),
        "host" => conformance::check(&Parallel(Host), seed, rounds, most),
        "metal" => conformance::check(&metal()?, seed, rounds, most),
        "opencl" => conformance::check(&opencl()?, seed, rounds, most),
        "cuda" => conformance::check(&cuda()?, seed, rounds, most),
        "rows" => Err("`rows` is the definition itself and has no primitives to test".into()),
        other => Err(format!("there is no device `{other}`")),
    }
}
