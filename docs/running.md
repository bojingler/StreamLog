# Running programs

```
cargo run -p streamlog -- check conformance/examples/ex3.kl1
cargo run -p streamlog -- run conformance/examples/ex1.sl          # prints out!pair(42,done)
cargo run -p streamlog -- ref run conformance/examples/ex1.sl      # the same on the reference machine
cargo run -p streamlog -- fmt conformance/examples/ex2.sl --kl1    # the program in the other syntax
cargo run -p streamlog -- fmt conformance/notation/O4.sl --expand   # what its operators expand to
cargo run -p streamlog -- run conformance/examples/ex2.sl --device metal   # the bulk query on the GPU
cargo run -p streamlog -- conform --machine pim                    # every case of the specification, and O1–O43
cargo run -p streamlog -- test examples --no-validate              # the classics, held to their traces on both machines
cargo run -p streamlog -- test lib/tests                           # the standard library, held to its tests
cargo run -p streamlog -- ref explore conformance/examples/ex1.sl  # every interleaving: traces, deadlocks, endless runs
cargo run -p streamlog -- query examples/queens.kl1 'place(8, 8, [], Qs)' --answers 2   # the first two placements
cargo run -p streamlog -- mcp --root examples           # the workspace server, on standard input and output
```

`run` executes a program on the parallel runtime and `ref run` on the reference machine.
Both print each event on a channel of the environment, read inputs from standard input
when the program waits for one, and end with the exit status of §5: 0 completed, 1
completed with an error, 2 deadlocked, 3 deadlocked after an error, 4 stopped while waiting
for input, 5 stopped at a resource limit (live tasks for `run`, steps for `ref run`).
A deadlock is reported with every remaining task, what it waits for and who owns it:

```
streamlog: deadlock: 1 task remains, and none can move
  task 0: waitf(φ#0) at a `wait` in the initial process
    `φ#0` is unresolved; this task itself owns `φ#0!`
  cycle: task 0 → task 0
```

`conform` runs the normative cases of the specification from `conformance/` on a machine
(`--machine pim` or `--machine psi`), with this implementation's contract cases C1–C14 and
notation cases O1–O43, and prints one line per case. Its exit status is 0 if every case
passed.

`test` holds program files to the `% events:` lines written in them, on both machines and
under several schedules, and `ref explore` runs a small program under every schedule on
the reference machine and prints the traces of all its runs, for each deadlock what led to it, and a fair run that never ends if there is one (§3.7), with its states taken up
to renaming (`docs/syntax.md`, *Tests* and *Every interleaving*). `query` asks a program pure queries, from the command line or at a prompt,
and prints their answers (*Queries*). [`examples/`](../examples/README.md) holds the classic programs, each with its
trace.

## In a program in Rust

The crate `streamlog-host` runs a program inside another one: it hands over what the program sends, takes the inputs, and gives the
answers to queries. Clock, files and network are open to the program only as far as the host grants them.
[`docs/syntax.md`](syntax.md#embedding) has the overview, and [the pages of the crate](https://docs.rs/streamlog-host) every type with an
example. It is on [crates.io](https://crates.io/crates/streamlog-host):

```toml
[dependencies]
streamlog-host = "=1.0.0-beta.18"
```

The `=` keeps an update from changing the interface under a host while this is a beta. The other crates named `streamlog-…` there are the inside
of this one and of the command line, and promise nothing.

## In the browser

[`web/`](../web/) is a page that checks a program, runs it on the reference machine and
explores its interleavings with nothing installed: the front end, the checker and the
reference machine built for WebAssembly (`crates/streamlog-web`). It shows the text and the
exit status that `check`, `ref run` and `ref explore` would, reads input lines as `run`
does, and comes with a few examples. It runs in a worker, so a long run does not freeze
the page, and *Stop* ends it. The parallel runtime and the devices are not in it, since
they need threads and a GPU; a program may include the standard library but no other
file. A browser's stack is smaller than the command line's, so a program nested more
than about a thousand levels deep is refused there (status 70) and not on the command
line.

```
rustup target add wasm32-unknown-unknown
sh web/build.sh                              # web/streamlog.wasm, about 2 MB
python3 -m http.server --directory web 8000  # then open http://localhost:8000
```

The page needs a server, even a local one: a browser starts no worker from a file.
`node web/test.js` (or `jsc test.js` in `web/` on macOS) tests the module, and
`sh web/selftest.sh` tests the page in a headless Chrome. CI builds and tests it on Linux,
and the release workflow packs it. **It is online** at <https://bojingler.github.io/StreamLog/>,
so the first hour needs no installation at all: `.github/workflows/pages.yml` publishes the
web package of a release, checked against its `.sha256`, on GitHub Pages. It is the page of the
latest release.

## Devices

`run` collects the queries of `@gpu all` into batches and evaluates them on a device, and
`ext(p)` is computed when the program is loaded: both on `cores`, every core of the machine,
unless `--device` names another device. `--batch` and `--flush` set when a batch is sent.
None of the three can change what a program does.

```
cargo run -p streamlog -- devices                 # the devices, and which of them this machine has
cargo run -p streamlog -- device check metal      # every primitive, batch and ext(p) against the reference
cargo run -p streamlog -- conform --device metal  # every case of the specification, bulk queries on the device
```

A device is conforming on a machine when the last two pass there. A device that the
machine does not have ends a command with status 69 before anything runs; a device that
fails during a run is made up for on the CPU, with a diagnostic, and the result is the
same.

| Device | What it is |
| --- | --- |
| `cpu` | The reference device, sequential, and the oracle for the others |
| `cores` | The default: the same primitives on every core of the machine, with algorithms suited to a CPU |
| `metal` | The kernels on an Apple GPU |
| `opencl` | The kernels through the system's OpenCL, where there is one |
| `cuda` | The kernels on an NVIDIA GPU, through its driver and its run-time compiler (NVRTC); `cuda:1`, `cuda:2`, … on further GPUs |
| `ane` | On a Mac with Apple silicon: the products of the dense plan on the Neural Engine, through Core ML; everything else as on `cores` |
| `xpu` | Every conforming device at once: each batch, whole, on the member that would finish it first, and a large `ext(p)` on a GPU for the rounds where that pays; what work costs on each member is measured once there is enough of it for a GPU. Not the default: the best single device can still be somewhat faster |
| `host` | The GPU kernels in Rust on the calling thread: a test vehicle |
| `rows` | No device: the definition of an answer, as a reference |

The proofs need Lean 4 (the version is pinned in `proofs/lean-toolchain`):

```
cd proofs && lake build
```
