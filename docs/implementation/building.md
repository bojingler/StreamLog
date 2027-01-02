# Building, testing and platforms

Requires Rust 1.85 or later, and nothing else to build. To run on `cuda`, a machine needs the driver and NVRTC, NVIDIA's compiler at run time, which comes with
its CUDA toolkit. A machine without a device says so.

**Platforms.** StreamLog is verified on macOS on Apple silicon (an M4 Max), on Linux on
x86-64 (Ubuntu 26.04) and on Windows 11 on x86-64: on each, the whole verification passes,
the Lean proofs included, with every GPU device the machine has: Metal and OpenCL on the
Mac, OpenCL and CUDA on Linux and on Windows (since 0.2.1; CUDA there needs the toolkit for
its run-time compiler). For Linux on arm64 there is a package, which was only run on one example. Other systems are untested.

**Continuous integration.** Every push to `next` and every pull request runs on
GitHub's runners for Linux, macOS and Windows (`.github/workflows/ci.yml`): the format
check, the lints, every test, the conformance cases on both machines and on the devices
without a GPU (`cpu`, `rows`, `host`, `cores`), and the device checks of `host` and
`cores`; on Linux also the Lean proofs, with the scan for `sorry`, runs of both machines, and all runs of small programs, against the
[checker that is proven](../../proofs/README.md#what-runs), the verdicts of the Rust type checker against the one that is proven, the loom model check
below, and the browser page built for WebAssembly and tested under Node. The runners have no GPU, so the GPU devices are verified on machines that have one.
Since `0.1.5` the five jobs are required: a push to `main` lands only when all of them have
passed on its commit. A change therefore goes to the branch `next` first, and `main` moves
to the same commit, as a fast-forward, once they are green there; since `0.1.16` that move
does not run them again, since the checks belong to the commit.

```
cargo install streamlog --version 1.0.0-beta.34   # the command line from crates.io, without a clone
cargo build --release             # target/release/streamlog
cargo test                        # everything
cargo test -p streamlog-check     # the type-checking cases N1–N70 and the fixtures
cargo test -p streamlog-psi       # examples, B, G and S cases, validator, theorems as properties
cargo test -p streamlog-pim       # the same cases on the parallel runtime; batching; generated programs against PSI
cargo test -p streamlog-delta     # the batcher, the device contract, ext(p) on a device, injected device faults
cargo test -p streamlog-devices   # the GPU devices of this machine; generated programs on each
cargo test -p streamlog           # the command line and its exit statuses; the programs of the Claude Code skills
```

The property tests generate 150 programs each by default. `STREAMLOG_PROPERTY_RUNS=2000`
sets another number; 2000 takes about two minutes. `STREAMLOG_PROPERTY_FIRST` sets the first
seed, so that parts of a long run can go at the same time. The parallel runtime schedules by
itself, so its suites repeat every case with 1 to 16 workers and with turns of varied
length; `STREAMLOG_PIM_REPEATS` sets the number of random configurations per worker count
(default 4). `STREAMLOG_DEVICE_RUNS` sets the number of generated programs per device
(default 40).

`cargo test -p streamlog-pim --test fuzz` edits the conformance programs and generated programs
over random data types, four edits per property run (600 by default): each edit must be refused
with a diagnostic or accepted, and an accepted one runs on both machines. `--test deep` builds,
sends and prints terms of a million levels, and runs programs as deep as the parsers allow.

The device tests run on every device the machine has and name the ones it has not. On
Apple silicon a missing Metal device is a failure, not a skip, except on GitHub's runners,
whose Macs are virtual machines.

**Release binaries.** `.github/workflows/release.yml` builds the `streamlog` command line
for Linux on x86-64 and on ARM, macOS on Apple silicon and Windows on x86-64, runs it on an
example, and packs it with `LICENSE`, `README.md` and `THIRD-PARTY-NOTICES.txt` and a
SHA-256 checksum, and packs the browser page with its WebAssembly module ([*In the browser*](../integrations/browser.md)). It runs when a tag `v*` is pushed, and by hand from the Actions page; the
packages are the artifacts of the run. It publishes nothing: a GitHub release, with the
packages attached, is made by whoever publishes it. The
[releases on GitHub](https://github.com/bojingler/StreamLog/releases) from `v0.2.0` on have
their five packages and checksums attached.

The wake protocol of the runtime is model-checked with [loom](https://github.com/tokio-rs/loom),
the only external crate, and one that is fetched and built only for this check:

```
RUSTFLAGS="--cfg loom" cargo test -p streamlog-pim --lib model
```

A set of more than 512 elements is kept in pieces once a program has changed it, and few tests have sets as large as that. This runs all tests with pieces of
four elements, so that nearly every set that is changed is in pieces:

```
RUSTFLAGS="--cfg small_pieces" CARGO_TARGET_DIR=target/small cargo test --workspace
```

Four crates contain `unsafe` code: `streamlog-web`, whose WebAssembly exports read and
write the buffers the page hands them (only `src/wasm.rs`, which is built for WebAssembly
alone), `streamlog-devices`, for the calls into Metal, Core ML, OpenCL
and CUDA and for the pool of threads of `cores`, which lends the data of a step to threads
that outlive it, `streamlog-memory`, whose allocator counts the bytes in use for
`--max-memory` and passes every call on to the system allocator (the allocator interface
of Rust is an unsafe trait), and which asks the system for its memory and its processors and, under Linux, for large pages and to take freed memory back, and `streamlog-signal`, which hands the system a handler that
notes SIGTERM and Ctrl-C, and on Windows ends calls that are blocked on a closed connection. Every other crate forbids it.

### Memory and thread checkers

They need a nightly Rust with the components `miri` and `rust-src`. Name your own target after `--target`, without which the sanitizers would apply to the build scripts, too.

```
RUSTFLAGS="-Zsanitizer=address" cargo +nightly test --target aarch64-apple-darwin -p streamlog-memory -p streamlog-signal -p streamlog-devices
RUSTFLAGS="-Zsanitizer=thread" cargo +nightly test -Zbuild-std --target aarch64-apple-darwin -p streamlog-pim -p streamlog-delta -p streamlog-devices
MIRIFLAGS="-Zmiri-disable-isolation" cargo +nightly miri test -p streamlog-memory --lib -- --skip a_machine_has_memory
MIRIFLAGS="-Zmiri-disable-isolation -Zmiri-ignore-leaks -Zmiri-many-seeds=0..8" cargo +nightly miri test -p streamlog-devices --lib -- pool
```

Without `-Zbuild-std` the second one takes the locks of the standard library for races. `-Zmiri-ignore-leaks` is there since the threads of the pool live as long as the process. What was found is under [memory and threads](../verification/README.md#memory-and-threads).
