//! The devices of StreamLog by name: where the batches of `@gpu all` are evaluated.
//!
//! | Name | What it is |
//! | --- | --- |
//! | `cpu` | The reference device of `streamlog-delta`: the default, and the oracle |
//! | `rows` | No device: the definition of an answer over rows of terms |
//! | `host` | The GPU kernels, run in Rust on the calling thread |
//! | `cores` | The primitives of `cpu` on every core of the machine |
//! | `metal` | The GPU kernels on an Apple GPU |
//! | `opencl` | The GPU kernels through OpenCL, if the system has it |
//! | `cuda` | The GPU kernels through CUDA. **Unverified**: written without the hardware, never run |
//! | `xpu` | Every conforming device of the machine at once: each batch, whole, on one of them ([`xpu`]) |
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
pub mod xpu;

use std::collections::BTreeMap;
use std::sync::{Arc, OnceLock};
use streamlog_core::Symbol;
use streamlog_delta::conformance;
use streamlog_delta::datalog::{self, Evaluation, Rules};
use streamlog_delta::engine::Rows;
use streamlog_delta::{ColumnEngine, Cores, Cpu, Engine, Host, Parallel, RowEngine};

/// The names of the devices, in the order in which they are listed.
pub const NAMES: [&str; 8] = ["cpu", "rows", "host", "cores", "metal", "opencl", "cuda", "xpu"];

/// The members of `xpu` on this machine, in the order of preference: `cores`, then each GPU
/// that opens here. `cuda` is left out while it is unverified: every member of `xpu` must
/// be a conforming device, so that no answer depends on the route.
pub fn xpu_members() -> Vec<&'static str> {
    let mut members = vec!["cores"];
    members.extend(["metal", "opencl"].into_iter().filter(|name| probe(name).is_ok()));
    members
}

/// `xpu` with the given route over its members on this machine.
pub fn xpu_engine(ext: &BTreeMap<Symbol, Rows>, route: xpu::Route) -> Result<xpu::Xpu, String> {
    let members = xpu_members().into_iter().map(|name| engine(name, ext)).collect::<Result<Vec<_>, _>>()?;
    xpu::Xpu::new(members, route)
}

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
        "cores" => Arc::new(ColumnEngine::new(Cores::new(), ext)?),
        "metal" => Arc::new(ColumnEngine::new(metal()?, ext)?),
        "opencl" => Arc::new(ColumnEngine::new(opencl()?, ext)?),
        "cuda" => Arc::new(ColumnEngine::new(cuda()?, ext)?),
        "xpu" => Arc::new(xpu_engine(ext, xpu::Route::Free)?),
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
        "cores" => datalog::evaluate(&Cores::new(), rules),
        "metal" => datalog::evaluate(&metal()?, rules),
        "opencl" => datalog::evaluate(&opencl()?, rules),
        "cuda" => datalog::evaluate(&cuda()?, rules),
        // The components that can run at the same time on the members in turn.
        "xpu" => {
            let (cores, metal, opencl) = (Cores::new(), metal(), opencl());
            let mut sites = vec![datalog::Site::on(&cores)];
            if let Ok(metal) = &metal {
                sites.push(datalog::Site::on(metal));
            }
            if let Ok(opencl) = &opencl {
                sites.push(datalog::Site::on(opencl));
            }
            datalog::evaluate_spread(&sites, rules)
        }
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
        "cores" => Ok(format!("the primitives of `cpu` on {} threads", Cores::new().threads())),
        "metal" => metal().map(|d| describe(&d.0)),
        "opencl" => opencl().map(|d| describe(&d.0)),
        "cuda" => cuda().map(|d| describe(&d.0)),
        "xpu" => Ok(format!("every batch, whole, on one of {}", xpu_members().join(", "))),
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
        "cores" => conformance::check(&Cores::new(), seed, rounds, most),
        "metal" => conformance::check(&metal()?, seed, rounds, most),
        "opencl" => conformance::check(&opencl()?, seed, rounds, most),
        "cuda" => conformance::check(&cuda()?, seed, rounds, most),
        "rows" => Err("`rows` is the definition itself and has no primitives to test".into()),
        // The primitives of `xpu` are those of its members.
        "xpu" => xpu_members().into_iter().try_fold(0, |done, member| {
            check(member, seed, rounds, most)
                .map(|r| done + r)
                .map_err(|why| format!("member `{member}`: {why}"))
        }),
        other => Err(format!("there is no device `{other}`")),
    }
}
