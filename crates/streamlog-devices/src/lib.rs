//! The devices of StreamLog by name: where the batches of `@gpu all` are evaluated.
//!
//! | Name | What it is |
//! | --- | --- |
//! | `cpu` | The reference device of `streamlog-delta`, and the oracle |
//! | `rows` | No device: the definition of an answer over rows of terms |
//! | `host` | The GPU kernels, run in Rust on the calling thread |
//! | `cores` | The primitives of `cpu` on every core of the machine: the default |
//! | `metal` | The GPU kernels on an Apple GPU |
//! | `opencl` | The GPU kernels through OpenCL, if the system has it |
//! | `cuda` | The GPU kernels through CUDA on the first NVIDIA GPU, if the system has the driver; `cuda:1`, `cuda:2`, … on the others |
//! | `ane` | The products of the dense plan on the Apple Neural Engine through Core ML ([`ane`]), every other primitive on `cores` |
//! | `xpu` | Every conforming device of the machine at once: each batch, whole, on one of them ([`xpu`]); the products of the dense plan on the first GPU, else the Neural Engine, else `cores` |
//!
//! A device that the machine does not have fails to open with a reason. That is not an
//! error of a program: a run falls back to `cpu`, and a result never depends on the
//! device (`docs/implementation/device-contract.md`).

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

use std::sync::{Arc, OnceLock};
use std::time::Instant;
use streamlog_core::Symbol;
use streamlog_delta::Extensions;
use streamlog_delta::conformance::{self, constant};
use streamlog_delta::datalog::{self, Atom, ComponentReport, Evaluation, Rule, Rules, Slot};
use streamlog_delta::{
    Arg, ColumnEngine, Cores, Cpu, Device, Engine, Host, Instances, Launcher, Multiplier, Pace, Parallel,
    Products, Queued, Request, RowEngine, Together, Trials, WithProduct, Work,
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
/// device that opens here, every CUDA GPU among them, and OpenCL's GPU if it is none of
/// those: two members on one GPU would only wait for each other. Every member must be a
/// conforming device, so that no answer depends on the route. To know them opens them; what
/// runs on `xpu` asks for them once it has enough work ([`xpu_engine`], [`extensions`]).
pub fn xpu_members() -> Vec<&'static str> {
    static MEMBERS: OnceLock<Vec<&'static str>> = OnceLock::new();
    let find = || {
        let gpus = ["metal"].into_iter().chain(cuda_devices());
        let gpus: Vec<_> = gpus.filter_map(|name| Some((name, probe(name).ok()?))).collect();
        let other = probe("opencl").ok().filter(|gpu| gpus.iter().all(|(_, g)| g != gpu));
        let names = gpus.iter().map(|(name, _)| *name).chain(other.map(|_| "opencl"));
        ["cores"].into_iter().chain(names).collect()
    };
    MEMBERS.get_or_init(find).clone()
}

/// A member of `xpu` that was measured: the seconds at each number of rows, and the pace made of
/// them, which the work of the process corrects from then on.
pub struct Measured {
    pub name: &'static str,
    pub points: Vec<(usize, f64)>,
    pub pace: Arc<Pace>,
}

/// What one kind of work takes on the members of `xpu`, measured once per process.
pub struct Fit {
    /// The members that could be measured, `cores` first.
    pub members: Vec<Measured>,
    /// How long it took to measure them, once their devices were open.
    pub seconds: f64,
}

impl Fit {
    /// Measures every member with `points`, which gives the seconds at some numbers of rows and
    /// the seconds per row that is only looked at. A member that fails is left out: it gets no
    /// work.
    fn of(points: impl Fn(&'static str) -> Result<(Vec<(usize, f64)>, f64), String>) -> Fit {
        let names = xpu_members();
        let started = Instant::now();
        let measured = |name| {
            let ((points, look), carry) = (points(name).ok()?, carrying(name).ok()?);
            let pace = Pace::measured(&points).looking(look).carrying(carry).learning();
            Some(Measured { name, points, pace: Arc::new(pace) })
        };
        let members = names.into_iter().filter_map(measured).collect();
        Fit { members, seconds: started.elapsed().as_secs_f64() }
    }
}

/// How often each size is measured. The least time counts, so one that the machine disturbed
/// does not.
const RUNS: usize = 2;

/// The least seconds of [`RUNS`] runs, by the seconds that `run` returns.
fn least(mut run: impl FnMut() -> Result<f64, String>) -> Result<f64, String> {
    (0..RUNS).try_fold(f64::INFINITY, |least, _| Ok(least.min(run()?)))
}

/// The seconds an element takes to a member's device or from it.
fn carrying(name: &str) -> Result<f64, String> {
    fn on<D: Device>(device: &D) -> Result<f64, String> {
        let data = vec![1u32; 1 << 20];
        let both = least(|| {
            let started = Instant::now();
            let there = device.upload(&data)?;
            device.download(&there, data.len())?;
            Ok(started.elapsed().as_secs_f64())
        })?;
        Ok(both / (2 * data.len()) as f64)
    }
    match (name, cuda_ordinal(name)) {
        (_, Some(ordinal)) => on(&cuda_at(ordinal)?),
        ("metal", _) => on(&metal()?),
        ("opencl", _) => on(&opencl()?),
        _ => on(&cores()),
    }
}

/// What a round of `ext(p)` takes on the members of `xpu`, by the rows its rules derive.
pub fn xpu_rounds() -> &'static Fit {
    static FIT: OnceLock<Fit> = OnceLock::new();
    FIT.get_or_init(|| {
        let sizes = [(16, 32), (128, 128), (512, 512)].map(|(k, m)| (3 * k * m, layers(k, m)));
        Fit::of(|name| {
            let seconds = |rules: &Rules| {
                let found = extensions(name, rules)?;
                let round = found.components.first().and_then(|c| c.rounds.get(2));
                round.map(|r| r.time.as_secs_f64()).ok_or("the closure has no third round".to_string())
            };
            let points = sizes.iter().map(|(rows, rules)| Ok((*rows, least(|| seconds(rules))?)));
            Ok((points.collect::<Result<_, String>>()?, 0.0))
        })
    })
}

/// A closure whose third round is like the large ones of real closures, from few rows: `m`
/// nodes after one node, `k` before it, and `k` more, each before three of those. The second
/// round finds `k · m` pairs; the third joins them with the edges to `3 · k · m` rows, of which
/// a third are new. Its relation is not wanted, so nothing is decoded.
fn layers(k: usize, m: usize) -> Rules {
    let (edge, path) = (Symbol::new("edge"), Symbol::new("path"));
    let (near, far, after) = (1, 1 + k, 1 + 2 * k);
    let pair = |x, y| vec![constant(x), constant(y)];
    let edges = (0..m).map(|i| pair(0, after + i)).chain((0..k).map(|i| pair(near + i, 0)));
    let edges = edges.chain((0..3 * k).map(|i| pair(far + i / 3, near + (i / 3 + i % 3) % k)));
    let atom = |pred: &Symbol, a, b| Atom::new(pred, vec![Slot::Var(a), Slot::Var(b)]);
    Rules {
        tables: [(edge.clone(), streamlog_core::Table::from(edges.collect::<Vec<_>>()).into())].into(),
        arity: [(edge.clone(), 2), (path.clone(), 2)].into(),
        rules: vec![
            Rule { head: atom(&path, 0, 1), body: vec![atom(&edge, 0, 1)] },
            Rule { head: atom(&path, 0, 2), body: vec![atom(&edge, 0, 1), atom(&path, 1, 2)] },
        ],
        dense: datalog::Dense::Never,
        wanted: Some(Default::default()),
        ..Rules::default()
    }
}

/// What a batch takes on the members of `xpu`, by the rows it finds and those it looks at: 256
/// requests that each find all the rows they look at, and 1,024 that find two among 4,096.
pub fn xpu_batches() -> &'static Fit {
    static FIT: OnceLock<Fit> = OnceLock::new();
    FIT.get_or_init(|| {
        // Two keys with `m` rows each, for every size a relation.
        let sizes = [4, 128, 2048];
        let of = |m: usize| Symbol::new(&format!("r{m}"));
        let ext: Extensions = sizes
            .iter()
            .map(|&m| {
                let mut rows: Vec<_> =
                    (0..2 * m).map(|i| vec![constant(i / m), constant(2 + i % m)]).collect();
                rows.sort_by(|a, b| streamlog_delta::tuple_cmp(a, b));
                (of(m), rows.into())
            })
            .collect();
        let found = |m| -> Vec<Request> {
            let args = |r: usize| vec![Arg::Const(constant(r % 2)), Arg::Var(1)];
            (0..256)
                .map(|r| Request { pred: of(m), args: args(r), project: vec![1], template: None })
                .collect()
        };
        let looked_at: Vec<Request> = (0..1024)
            .map(|r| Request {
                pred: of(2048),
                args: vec![Arg::Var(0), Arg::Const(constant(2 + r))],
                project: vec![0],
                template: None,
            })
            .collect();
        Fit::of(|name| {
            let engine = engine(name, &ext, None)?;
            let seconds = |batch: &[Request]| {
                least(|| {
                    let started = Instant::now();
                    engine.evaluate(batch)?;
                    Ok(started.elapsed().as_secs_f64())
                })
            };
            let points = sizes.iter().map(|&m| Ok((256 * m, seconds(&found(m))?)));
            let points = points.collect::<Result<Vec<_>, String>>()?;
            let alone = Pace::measured(&points).alone(Work::rows(2 * looked_at.len()));
            let rows = looked_at.len() * 2 * 2048;
            Ok((points, (seconds(&looked_at)? - alone).max(0.0) / rows as f64))
        })
    })
}

/// Where `xpu` computes the products of the dense plan (A8): on its members and on `ane`, if it is
/// there and [`Multiplier::takes`] the size. `cores` begins, and each product goes to the one that
/// was the fastest at about that size in this process ([`Trials`]).
pub fn xpu_dense() -> Vec<&'static str> {
    xpu_members().into_iter().chain(probe("ane").is_ok().then_some("ane")).collect()
}

/// What products of the dense plan took so far on the devices of [`xpu_dense`].
static PRODUCTS: Trials = Trials::new();

/// `xpu` with the given route over its members on this machine. Only `cores` is there from the
/// beginning; the others are opened and measured when a batch is large enough for them, and
/// each gets the extensions, as `cores` has coded them, once that pays.
pub fn xpu_engine(
    ext: &Extensions,
    instances: Option<Arc<dyn Instances>>,
    route: xpu::Route,
) -> Result<xpu::Xpu, String> {
    fn ready<D: Device>(e: ColumnEngine<D>, instances: Option<Arc<dyn Instances>>) -> Arc<ColumnEngine<D>> {
        Arc::new(e.with_instances(instances).computing_instances())
    }
    let first = ready(ColumnEngine::new(cores(), ext)?, instances.clone());
    let coded = first.clone();
    let elements: usize = ext.values().map(|t| t.len() * t.columns().unwrap_or(0)).sum();
    let members = move || {
        let fetched = xpu_batches().members.first().map_or(0.0, |m| m.pace.carries(elements));
        let member = |Measured { name, pace, .. }: &Measured| {
            if *name == "cores" {
                return xpu::Member::new(coded.clone(), pace.clone());
            }
            let (name, coded, instances) = (*name, coded.clone(), instances.clone());
            let make = move || -> Result<Arc<dyn Engine>, String> {
                let i = instances.clone();
                Ok(match (name, cuda_ordinal(name)) {
                    (_, Some(ordinal)) => ready(coded.on(cuda_at(ordinal)?)?, i),
                    ("metal", _) => ready(coded.on(metal()?)?, i),
                    ("opencl", _) => ready(coded.on(opencl()?)?, i),
                    _ => return Err(format!("`{name}` is no member")),
                })
            };
            xpu::Member::later(name, pace.clone(), fetched + pace.carries(elements), Box::new(make))
        };
        xpu_batches().members.iter().map(member).collect()
    };
    Ok(xpu::Xpu::opening(first, Box::new(members), route))
}

/// The bytes that buffers may still take on a GPU that shares the machine's memory and holds
/// `held` bytes of it: what is left of the `most` it can use well, and of the memory limit of the
/// process, which counts these buffers ([`streamlog_memory::Beside`]). Without this such a GPU hands out more than
/// the machine has.
#[cfg(any(unix, windows))]
fn shared_room(most: usize, held: usize) -> usize {
    streamlog_memory::room().unwrap_or(usize::MAX).min(most.saturating_sub(held))
}

/// A GPU is opened once in a process, when it is first asked for: opening compiles the
/// kernels. Clones of a launcher share the device.
macro_rules! opened_once {
    ($name:ident, $cfg:meta, $launcher:ty, $open:expr, $absent:literal) => {
        #[cfg($cfg)]
        fn $name() -> Result<Parallel<Queued<$launcher>>, String> {
            static OPENED: OnceLock<Result<Queued<$launcher>, String>> = OnceLock::new();
            OPENED.get_or_init(|| $open.map(Queued::new)).clone().map(Parallel)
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
fn cuda_at(ordinal: usize) -> Result<Parallel<Queued<cuda::Cuda>>, String> {
    static OPENED: [OnceLock<Result<Queued<cuda::Cuda>, String>>; CUDA_DEVICES.len()] =
        [const { OnceLock::new() }; CUDA_DEVICES.len()];
    let slot = OPENED.get(ordinal).ok_or_else(|| format!("there is no CUDA device {ordinal}"))?;
    slot.get_or_init(|| cuda::Cuda::open_device(ordinal).map(Queued::new)).clone().map(Parallel)
}

#[cfg(not(any(unix, windows)))]
fn cuda_at(_ordinal: usize) -> Result<Parallel<Host>, String> {
    Err("the CUDA device is not built for this system".into())
}

/// The device `cores`: the primitives of `cpu` on every core of the machine, the parts of
/// each step run by the threads of the process's [`pool`](pool::pool), which are started
/// once.
pub fn cores() -> Cores {
    Cores::with_workers(streamlog_memory::processors(), Cores::GRAIN, pool::pool())
}

/// The engine that evaluates the batches of a program on the named device. `ext` is
/// `ext(p)` for every GPU-eligible predicate of the program that has one at load;
/// `instances` gives the relation instances that requests name (specification v0.12,
/// §3.6), if the program has any. The engine computes an instance on its device from the
/// rules `instances` gives for it, and takes the rows of one it gives no rules for, which
/// are computed on the CPU (`rows` takes them all).
pub fn engine(
    name: &str,
    ext: &Extensions,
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
    pool::for_all_work();
    if let Some(ordinal) = cuda_ordinal(name) {
        return datalog::evaluate(&cuda_at(ordinal)?, rules);
    }
    match name {
        "cpu" => datalog::evaluate(&Cpu, rules),
        "rows" => datalog::naive(rules).map(|ext| Evaluation {
            ext: ext.into_iter().map(|(p, rows)| (p, rows.into())).collect(),
            tables: rules.tables.iter().map(|(p, rows)| (p.clone(), rows.clone().into())).collect(),
            ..Evaluation::default()
        }),
        "host" => datalog::evaluate(&Parallel(Host), rules),
        "cores" => datalog::evaluate(&cores(), rules),
        "metal" => datalog::evaluate(&metal()?, rules),
        "opencl" => datalog::evaluate(&opencl()?, rules),
        "ane" => datalog::evaluate(&ane()?, rules),
        "xpu" => match small(rules) {
            Some(found) => Ok(found),
            None => {
                let measured = xpu_rounds().members.iter().map(|m| (m.name, m.pace.clone()));
                xpu_extensions(&measured.collect::<Vec<_>>(), rules)
            }
        },
        other => Err(format!("there is no device `{other}`")),
    }
}

/// The rows of a table up to which `xpu` leaves an evaluation to `cores` without asking for its
/// other members: a round of this many rows takes `cores` less time than a GPU takes for any
/// (about 1 ms, against 2 ms on an RTX 4090 and 8 ms on an M4 Max).
const SMALL: usize = 1 << 14;

/// The evaluation on `cores`, if no table of it is larger than [`SMALL`] and no component has
/// products for a device: these have a place of their own ([`xpu_dense`]).
fn small(rules: &Rules) -> Option<Evaluation> {
    if rules.tables.values().any(|rows| rows.len() > SMALL) {
        return None;
    }
    let found = datalog::evaluate_within(&cores(), rules, SMALL).ok()?;
    let on_device = |c: &ComponentReport| c.dense.as_ref().is_some_and(|dense| !dense.products.is_empty());
    (!found.components.iter().any(on_device)).then_some(found)
}

/// `ext(p)` over the members named, each with its pace: every component begins where it would
/// be finished first, and goes on elsewhere when that pays; the products of the dense plan on the
/// devices of [`xpu_dense`].
pub fn xpu_extensions(members: &[(&str, Arc<Pace>)], rules: &Rules) -> Result<Evaluation, String> {
    let (cores, metal, opencl) = (cores(), metal(), opencl());
    let cudas: Vec<_> = xpu_members()
        .into_iter()
        .filter_map(|name| Some((name, cuda_at(cuda_ordinal(name)?).ok()?)))
        .collect();
    let mut sites = Vec::new();
    for (name, pace) in members {
        let site = match *name {
            "cores" => Some(datalog::Site::on(&cores)),
            "metal" => metal.as_ref().ok().map(datalog::Site::on),
            "opencl" => opencl.as_ref().ok().map(datalog::Site::on),
            _ => cudas.iter().find(|(n, _)| n == name).map(|(_, d)| datalog::Site::on(d)),
        };
        sites.push(site.ok_or_else(|| format!("`{name}` is no member of `xpu`"))?.pace(pace.clone()));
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
            cuda => dense.extend(cudas.iter().filter(|(n, _)| *n == cuda).map(|(_, d)| boxed(Products(d)))),
        }
    }
    // Two GPUs of one kind may share a product: one more way, tried like the others.
    if cudas.len() > 1 {
        dense.push(boxed(Together::of(cudas.iter().map(|(_, d)| d).collect())));
    }
    let dense: Vec<&dyn Multiplier> = dense.iter().map(|m| m.as_ref()).collect();
    let products = datalog::Multipliers { list: &dense, trials: Some(&PRODUCTS) };
    datalog::evaluate_placed(&sites, products, rules, datalog::MAX_ROWS)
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

impl<L: Launcher + Described> Described for Queued<L> {
    fn described(&self) -> String {
        self.launcher().described()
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

/// Whether a run may name the device: an error with the reason if this machine does not have
/// it. `xpu` always has `cores`; its other members are opened when there is work for them,
/// so that a small program does not wait for a GPU it does not need.
pub fn usable(name: &str) -> Result<(), String> {
    if name == "xpu" { Ok(()) } else { probe(name).map(drop) }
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
            "every batch, whole, on one of {}; each product of the dense plan on the fastest of {} at its size",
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

/// One plan of about so many pairs (`conformance::check_large_plan`) on the named device; on
/// `xpu`, on every member.
pub fn check_large_plan(name: &str, pairs: usize) -> Result<(), String> {
    if let Some(ordinal) = cuda_ordinal(name) {
        return conformance::check_large_plan(&cuda_at(ordinal)?, pairs);
    }
    match name {
        "cpu" => conformance::check_large_plan(&Cpu, pairs),
        "host" => conformance::check_large_plan(&Parallel(Host), pairs),
        "cores" => conformance::check_large_plan(&cores(), pairs),
        "metal" => conformance::check_large_plan(&metal()?, pairs),
        "opencl" => conformance::check_large_plan(&opencl()?, pairs),
        "ane" => conformance::check_large_plan(&ane()?, pairs),
        "rows" => Err("`rows` is the definition itself and has no plans".into()),
        "xpu" => xpu_members().into_iter().try_for_each(|member| {
            check_large_plan(member, pairs).map_err(|why| format!("member `{member}`: {why}"))
        }),
        other => Err(format!("there is no device `{other}`")),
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

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn the_third_round_of_the_measured_closure_has_as_many_rows_as_it_says() {
        for (k, m) in [(3, 1), (16, 32), (128, 128)] {
            let mut rules = layers(k, m);
            let found = datalog::evaluate(&Cpu, &rules).unwrap();
            assert!(found.ext.is_empty(), "nothing is decoded");
            let rounds: Vec<u64> = found.components[0].rounds.iter().map(|r| r.inferences).collect();
            assert_eq!(
                rounds,
                [m + 4 * k, k * m + 3 * k, 3 * k * m, 0].map(|n| n as u64),
                "k = {k}, m = {m}"
            );
            rules.wanted = None;
            let closure = &datalog::evaluate(&Cpu, &rules).unwrap().ext[&Symbol::new("path")];
            assert_eq!(closure.len(), (m + 4 * k) + (k * m + k) + k * m);
        }
    }

    #[test]
    fn only_small_evaluations_stay_on_cores_without_a_question() {
        assert!(small(&layers(16, 32)).is_some());
        assert!(small(&layers(128, 128)).is_none(), "a round of more than 2¹⁴ rows");
        assert!(small(&layers(3, SMALL)).is_none(), "a table of more than 2¹⁴ rows");
        let dense = Rules { dense: datalog::Dense::Always, ..layers(16, 32) };
        assert!(small(&dense).is_none(), "the dense plan");
    }
}
