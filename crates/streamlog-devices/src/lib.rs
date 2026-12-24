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
//! | `cuda` | The GPU kernels through CUDA on the first NVIDIA GPU, if the system has the driver; `cuda:1`, `cuda:2`, … on the others |
//! | `ane` | The products of the dense plan on the Apple Neural Engine through Core ML ([`ane`]), every other primitive on `cores` |
//! | `xpu` | Every conforming device of the machine at once: each batch, whole, on one of them ([`xpu`]); the products of the dense plan on the first GPU, else the Neural Engine, else `cores` |
//!
//! A device that the machine does not have fails to open with a reason. That is not an
//! error of a program: a run falls back to `cpu`, and a result never depends on the
//! device (`docs/device-abi.md`).

#[cfg(target_os = "macos")]
pub mod ane;
#[cfg(any(unix, windows))]
pub mod cuda;
#[cfg(any(unix, windows))]
pub mod dynamic;
#[cfg(target_os = "macos")]
pub mod metal;
#[cfg(target_os = "macos")]
mod objc;
#[cfg(any(unix, windows))]
pub mod opencl;
pub mod pool;
pub mod xpu;

use std::collections::BTreeMap;
use std::sync::{Arc, OnceLock};
use std::time::Instant;
use streamlog_core::Symbol;
use streamlog_delta::conformance::{self, Rng, constant};
use streamlog_delta::datalog::{self, Atom, Evaluation, Rule, Rules, Slot};
use streamlog_delta::engine::Rows;
use streamlog_delta::{
    ColumnEngine, Cores, Cpu, Engine, Host, Instances, Multiplier, Parallel, Products, RowEngine, WithProduct,
};

/// The names of the devices, in the order in which they are listed.
pub const NAMES: [&str; 9] = ["cpu", "rows", "host", "cores", "metal", "opencl", "cuda", "ane", "xpu"];

/// The names of the CUDA devices, by the ordinal of their GPU: `cuda` is the first GPU,
/// and a machine with several has `cuda:1`, `cuda:2`, … as well.
pub const CUDA_DEVICES: [&str; 16] = [
    "cuda", "cuda:1", "cuda:2", "cuda:3", "cuda:4", "cuda:5", "cuda:6", "cuda:7", "cuda:8", "cuda:9",
    "cuda:10", "cuda:11", "cuda:12", "cuda:13", "cuda:14", "cuda:15",
];

/// The ordinal of the GPU of a CUDA device's name.
pub fn cuda_ordinal(name: &str) -> Option<usize> {
    CUDA_DEVICES.iter().position(|n| *n == name)
}

/// Whether `name` names a device: one of [`NAMES`], or a CUDA device of a further GPU.
pub fn known(name: &str) -> bool {
    NAMES.contains(&name) || cuda_ordinal(name).is_some()
}

/// The CUDA devices of this machine, one per GPU that the driver reports, counted once per
/// process; none without the driver.
pub fn cuda_devices() -> Vec<&'static str> {
    #[cfg(any(unix, windows))]
    {
        static COUNT: OnceLock<usize> = OnceLock::new();
        let count = *COUNT.get_or_init(|| cuda::Cuda::count().unwrap_or(0));
        CUDA_DEVICES[..count].to_vec()
    }
    #[cfg(not(any(unix, windows)))]
    {
        Vec::new()
    }
}

/// The devices compiled into this build, in the order of [`NAMES`]: `metal` on macOS,
/// `opencl` and `cuda` on Unix and Windows, the others everywhere. A device built in may
/// still be missing on the machine (see [`probe`]).
// The arms are `cfg!` values, which differ by platform; on some systems all of them are
// false, and the lint would ask for a `matches!` that is wrong everywhere else.
#[allow(clippy::match_like_matches_macro)]
pub fn built_in() -> Vec<&'static str> {
    NAMES
        .into_iter()
        .filter(|name| match *name {
            "metal" | "ane" => cfg!(target_os = "macos"),
            "opencl" | "cuda" => cfg!(any(unix, windows)),
            _ => true,
        })
        .collect()
}

/// The members of `xpu` on this machine, in the order of preference: `cores`, then each GPU
/// device that opens here, every CUDA GPU among them. Every member must be a conforming
/// device, so that no answer depends on the route.
pub fn xpu_members() -> Vec<&'static str> {
    let mut members = vec!["cores"];
    members.extend(["metal", "opencl"].into_iter().filter(|name| probe(name).is_ok()));
    members.extend(cuda_devices().into_iter().filter(|name| probe(name).is_ok()));
    members
}

/// The members of `xpu` with their speeds relative to `cores`, measured once per process
/// (see [`xpu_calibration`]).
pub fn xpu_speeds() -> &'static [(&'static str, f64)] {
    &xpu_calibration().0
}

/// The speeds of the members of `xpu` relative to `cores`, and the seconds it took to
/// measure them, once per process: the time `ext(path)` of a small fixed random graph takes
/// on `cores` (the better of two runs), divided by the time it takes on the member (one
/// run). An estimate: it measures the evaluation of `ext(p)` on a small relation, and
/// batches are a different kind of work. A member on which the measurement fails gets the
/// smallest speed, so that it is given work only when no other member could finish it
/// sooner.
pub fn xpu_calibration() -> &'static (Vec<(&'static str, f64)>, f64) {
    static SPEEDS: OnceLock<(Vec<(&'static str, f64)>, f64)> = OnceLock::new();
    SPEEDS.get_or_init(|| {
        let started = Instant::now();
        let rules = calibration();
        let time = |name: &str, runs: usize| -> Option<f64> {
            let mut best = f64::INFINITY;
            for _ in 0..runs {
                let started = Instant::now();
                extensions(name, &rules).ok()?;
                best = best.min(started.elapsed().as_secs_f64());
            }
            Some(best.max(1e-6))
        };
        let members = xpu_members();
        let times: Vec<Option<f64>> =
            members.iter().enumerate().map(|(i, m)| time(m, if i == 0 { 2 } else { 1 })).collect();
        let base = times[0].unwrap_or(1.0);
        let speeds = members
            .into_iter()
            .zip(times)
            .map(|(m, t)| (m, t.map_or(f64::MIN_POSITIVE, |t| base / t)))
            .collect();
        (speeds, started.elapsed().as_secs_f64())
    })
}

/// The work that [`xpu_calibration`] times: the transitive closure of a random graph of 100
/// nodes and 250 edges.
fn calibration() -> Rules {
    let rng = &mut Rng::new(0xca1b);
    let (edge, path) = (Symbol::new("edge"), Symbol::new("path"));
    let mut rules = Rules::default();
    rules.tables.insert(
        edge.clone(),
        (0..250).map(|_| vec![constant(rng.below(100)), constant(rng.below(100))]).collect(),
    );
    rules.arity.insert(edge.clone(), 2);
    rules.arity.insert(path.clone(), 2);
    let atom = |pred: &Symbol, a: usize, b: usize| Atom {
        pred: pred.clone(),
        args: vec![Slot::Var(a), Slot::Var(b)],
        negated: false,
        aggregate: None,
    };
    rules.rules.push(Rule { head: atom(&path, 0, 1), body: vec![atom(&edge, 0, 1)] });
    rules.rules.push(Rule { head: atom(&path, 0, 2), body: vec![atom(&edge, 0, 1), atom(&path, 1, 2)] });
    rules
}

/// Where `xpu` computes the products of the dense plan (A8), in this order, each taking a
/// product only if [`Multiplier::takes`] its size: the GPU members of `xpu`, then `ane`,
/// then `cores`, which takes every size. A fixed order: placement by measured cost
/// comes with the optimizations of the beta period.
pub fn xpu_dense() -> Vec<&'static str> {
    let mut order: Vec<&'static str> = xpu_members().into_iter().filter(|m| *m != "cores").collect();
    if probe("ane").is_ok() {
        order.push("ane");
    }
    order.push("cores");
    order
}

/// `xpu` with the given route over its members on this machine, with their speeds.
pub fn xpu_engine(
    ext: &BTreeMap<Symbol, Rows>,
    instances: Option<Arc<dyn Instances>>,
    route: xpu::Route,
) -> Result<xpu::Xpu, String> {
    let members = xpu_speeds()
        .iter()
        .map(|(name, speed)| engine(name, ext, instances.clone()).map(|e| (e, *speed)))
        .collect::<Result<Vec<_>, _>>()?;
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
    any(unix, windows),
    opencl::OpenCl,
    opencl::OpenCl::open(),
    "the OpenCL device is not built for this system"
);

/// The Neural Engine, found once in a process.
#[cfg(target_os = "macos")]
fn neural_engine() -> Result<ane::Ane, String> {
    static OPENED: OnceLock<Result<ane::Ane, String>> = OnceLock::new();
    OPENED.get_or_init(ane::Ane::open).clone()
}

/// The device `ane`: the primitives of `cores`, the products on the Neural Engine.
#[cfg(target_os = "macos")]
fn ane() -> Result<WithProduct<Cores, ane::Ane>, String> {
    Ok(WithProduct { device: cores(), products: neural_engine()? })
}

#[cfg(not(target_os = "macos"))]
fn ane() -> Result<WithProduct<Cores, Absent>, String> {
    Err("the Neural Engine is reached through Core ML, on macOS only".into())
}

/// The multiplier of a system without the Neural Engine: never made.
#[cfg(not(target_os = "macos"))]
#[derive(Clone)]
pub struct Absent;

#[cfg(not(target_os = "macos"))]
impl Multiplier for Absent {
    fn name(&self) -> &str {
        "ane"
    }

    fn product(&self, _a: &[u32], _b: &[u32], _n: usize) -> Result<Vec<u32>, String> {
        Err("there is no Neural Engine".into())
    }
}

/// The CUDA device on the GPU of that ordinal, opened once in a process like the others.
#[cfg(any(unix, windows))]
fn cuda_at(ordinal: usize) -> Result<Parallel<cuda::Cuda>, String> {
    static OPENED: [OnceLock<Result<cuda::Cuda, String>>; CUDA_DEVICES.len()] =
        [const { OnceLock::new() }; CUDA_DEVICES.len()];
    let slot = OPENED.get(ordinal).ok_or_else(|| format!("there is no CUDA device {ordinal}"))?;
    slot.get_or_init(|| cuda::Cuda::open_device(ordinal)).clone().map(Parallel)
}

#[cfg(not(any(unix, windows)))]
fn cuda_at(_ordinal: usize) -> Result<Parallel<Host>, String> {
    Err("the CUDA device is not built for this system".into())
}

/// The device `cores`: the primitives of `cpu` on every core of the machine, the parts of
/// each step run by the threads of the process's [`pool`](pool::pool), which are started
/// once.
pub fn cores() -> Cores {
    let threads = std::thread::available_parallelism().map_or(1, |n| n.get());
    Cores::with_workers(threads, Cores::GRAIN, pool::pool())
}

/// The engine that evaluates the batches of a program on the named device. `ext` is
/// `ext(p)` for every GPU-eligible predicate of the program that has one at load;
/// `instances` gives the relation instances that requests name (specification v0.12,
/// §3.6), if the program has any. The engine computes an instance on its device from the
/// rules `instances` gives for it, and takes the rows of one it gives no rules for, which
/// are computed on the CPU (`rows` takes them all).
pub fn engine(
    name: &str,
    ext: &BTreeMap<Symbol, Rows>,
    instances: Option<Arc<dyn Instances>>,
) -> Result<Arc<dyn Engine>, String> {
    let i = instances.clone();
    if let Some(ordinal) = cuda_ordinal(name) {
        return Ok(Arc::new(
            ColumnEngine::new(cuda_at(ordinal)?, ext)?.with_instances(i).computing_instances(),
        ));
    }
    Ok(match name {
        "cpu" => Arc::new(ColumnEngine::new(Cpu, ext)?.with_instances(i).computing_instances()),
        "rows" => Arc::new(RowEngine::new(ext.clone()).with_instances(i)),
        "host" => Arc::new(ColumnEngine::new(Parallel(Host), ext)?.with_instances(i).computing_instances()),
        "cores" => Arc::new(ColumnEngine::new(cores(), ext)?.with_instances(i).computing_instances()),
        "metal" => Arc::new(ColumnEngine::new(metal()?, ext)?.with_instances(i).computing_instances()),
        "opencl" => Arc::new(ColumnEngine::new(opencl()?, ext)?.with_instances(i).computing_instances()),
        "ane" => Arc::new(ColumnEngine::new(ane()?, ext)?.with_instances(i).computing_instances()),
        "xpu" => Arc::new(xpu_engine(ext, instances, xpu::Route::Finish)?),
        other => return Err(format!("there is no device `{other}`; the devices are {}", NAMES.join(", "))),
    })
}

/// `ext(p)` of the derived predicates of the rules, computed on the named device; on
/// `rows`, by the definition.
pub fn extensions(name: &str, rules: &Rules) -> Result<Evaluation, String> {
    if let Some(ordinal) = cuda_ordinal(name) {
        return datalog::evaluate(&cuda_at(ordinal)?, rules);
    }
    match name {
        "cpu" => datalog::evaluate(&Cpu, rules),
        "rows" => datalog::naive(rules).map(|ext| Evaluation { ext, ..Evaluation::default() }),
        "host" => datalog::evaluate(&Parallel(Host), rules),
        "cores" => datalog::evaluate(&cores(), rules),
        "metal" => datalog::evaluate(&metal()?, rules),
        "opencl" => datalog::evaluate(&opencl()?, rules),
        "ane" => datalog::evaluate(&ane()?, rules),
        // The components that can run at the same time, each on the member where it would
        // be finished first; the products of the dense plan by the order of `xpu_dense`.
        "xpu" => {
            let speed = |name: &str| xpu_speeds().iter().find(|(m, _)| *m == name).map_or(1.0, |(_, s)| *s);
            let (cores, metal, opencl) = (cores(), metal(), opencl());
            let cudas: Vec<_> = xpu_members()
                .into_iter()
                .filter_map(|name| Some((name, cuda_at(cuda_ordinal(name)?).ok()?)))
                .collect();
            let mut sites = vec![datalog::Site::on(&cores).speed(speed("cores"))];
            if let Ok(metal) = &metal {
                sites.push(datalog::Site::on(metal).speed(speed("metal")));
            }
            if let Ok(opencl) = &opencl {
                sites.push(datalog::Site::on(opencl).speed(speed("opencl")));
            }
            for (name, cuda) in &cudas {
                sites.push(datalog::Site::on(cuda).speed(speed(name)));
            }
            let neural = ane().ok();
            fn boxed<'a, M: Multiplier + 'a>(m: M) -> Box<dyn Multiplier + 'a> {
                Box::new(m)
            }
            let mut dense: Vec<Box<dyn Multiplier + '_>> = Vec::new();
            for name in xpu_dense() {
                match name {
                    "metal" => dense.extend(metal.as_ref().ok().map(|d| boxed(Products(d)))),
                    "opencl" => dense.extend(opencl.as_ref().ok().map(|d| boxed(Products(d)))),
                    "ane" => dense.extend(neural.as_ref().map(|d| boxed(d.products.clone()))),
                    "cores" => dense.push(boxed(Products(&cores))),
                    cuda => dense
                        .extend(cudas.iter().filter(|(n, _)| *n == cuda).map(|(_, d)| boxed(Products(d)))),
                }
            }
            let dense: Vec<&dyn Multiplier> = dense.iter().map(|m| m.as_ref()).collect();
            datalog::evaluate_placed(&sites, &dense, rules, datalog::MAX_ROWS)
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

#[cfg(any(unix, windows))]
impl Described for opencl::OpenCl {
    fn described(&self) -> String {
        self.device_name().to_string()
    }
}

#[cfg(any(unix, windows))]
impl Described for cuda::Cuda {
    fn described(&self) -> String {
        self.device_name().to_string()
    }
}

fn describe(launcher: &impl Described) -> String {
    launcher.described()
}

#[cfg(target_os = "macos")]
fn neural(engine: &ane::Ane) -> String {
    format!(
        "the Neural Engine ({} cores) through Core ML: the products of the dense plan there, the rest on `cores`",
        engine.cores()
    )
}

#[cfg(not(target_os = "macos"))]
fn neural(_engine: &Absent) -> String {
    String::new()
}

/// Whether the device can be opened on this machine: a description of it, or the reason
/// why not.
pub fn probe(name: &str) -> Result<String, String> {
    if let Some(ordinal) = cuda_ordinal(name) {
        return cuda_at(ordinal).map(|d| describe(&d.0));
    }
    match name {
        "cpu" => Ok("the reference device".into()),
        "rows" => Ok("the definition, over rows of terms".into()),
        "host" => Ok("the GPU kernels in Rust, on the calling thread".into()),
        "cores" => Ok(format!("the primitives of `cpu` on {} threads", cores().threads())),
        "metal" => metal().map(|d| describe(&d.0)),
        "opencl" => opencl().map(|d| describe(&d.0)),
        "ane" => ane().map(|d| neural(&d.products)),
        "xpu" => Ok(format!(
            "every batch, whole, on one of {}; the products of the dense plan on the first of {} that takes them",
            xpu_members().join(", "),
            xpu_dense().join(", ")
        )),
        other => Err(format!("there is no device `{other}`")),
    }
}

/// The conformance tests of `streamlog-delta` on the named device: every primitive
/// against `cpu` on generated inputs, and batches against the definition. Returns the
/// number of rounds, or the first difference.
pub fn check(name: &str, seed: u64, rounds: usize, most: usize) -> Result<usize, String> {
    if let Some(ordinal) = cuda_ordinal(name) {
        return conformance::check(&cuda_at(ordinal)?, seed, rounds, most);
    }
    match name {
        "cpu" => conformance::check(&Cpu, seed, rounds, most),
        "host" => conformance::check(&Parallel(Host), seed, rounds, most),
        "cores" => conformance::check(&cores(), seed, rounds, most),
        "metal" => conformance::check(&metal()?, seed, rounds, most),
        "opencl" => conformance::check(&opencl()?, seed, rounds, most),
        "ane" => conformance::check(&ane()?, seed, rounds, most),
        "rows" => Err("`rows` is the definition itself and has no primitives to test".into()),
        // The primitives of `xpu` are those of its members, and its products those of the
        // devices of `xpu_dense`.
        "xpu" => xpu_members().into_iter().chain(xpu_dense().into_iter().filter(|d| *d == "ane")).try_fold(
            0,
            |done, member| {
                check(member, seed, rounds, most)
                    .map(|r| done + r)
                    .map_err(|why| format!("member `{member}`: {why}"))
            },
        ),
        other => Err(format!("there is no device `{other}`")),
    }
}

/// The sizes of the products the Neural Engine has been given so far in this process (each
/// rounded up to its size class), and for each whether Core ML's plan put it on the Neural
/// Engine; empty where there is none.
pub fn ane_plan() -> Vec<(usize, bool)> {
    #[cfg(target_os = "macos")]
    {
        neural_engine().map(|e| e.planned()).unwrap_or_default()
    }
    #[cfg(not(target_os = "macos"))]
    {
        Vec::new()
    }
}

/// The case at the limit of the dense plan (`conformance::check_dense_max`) on the named
/// device; on `xpu`, on every device of [`xpu_dense`].
pub fn check_dense_max(name: &str, seed: u64) -> Result<(), String> {
    if let Some(ordinal) = cuda_ordinal(name) {
        return conformance::check_dense_max(&cuda_at(ordinal)?, seed);
    }
    match name {
        "cpu" => conformance::check_dense_max(&Cpu, seed),
        "host" => conformance::check_dense_max(&Parallel(Host), seed),
        "cores" => conformance::check_dense_max(&cores(), seed),
        "metal" => conformance::check_dense_max(&metal()?, seed),
        "opencl" => conformance::check_dense_max(&opencl()?, seed),
        "ane" => conformance::check_dense_max(&ane()?, seed),
        "rows" => Err("`rows` is the definition itself and has no products".into()),
        "xpu" => xpu_dense().into_iter().try_for_each(|member| {
            check_dense_max(member, seed).map_err(|why| format!("member `{member}`: {why}"))
        }),
        other => Err(format!("there is no device `{other}`")),
    }
}
