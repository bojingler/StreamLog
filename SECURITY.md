# Security policy

## Reporting a problem

Please report security problems privately, by e-mail to **incident@hyper-go.com**, and not
in a public issue, pull request or discussion.

A useful report says:

- what is affected: a command of `streamlog`, the embedding API (`streamlog_pim::Machine`),
  a device, the line protocol;
- the version (`streamlog --version`) or the commit;
- a program, an input or a sequence of calls that shows the problem, as small as you can
  make it;
- what happens, and what you expected.

You will get an answer to your report. Please give us a reasonable time to fix the problem
before you publish anything about it.

## Versions

StreamLog is in **beta**: version `1.0.0-beta.N`. The language no longer changes under a program, but a
beta is not meant for production use. Fixes go into the next version and into the main branch;
earlier versions, the alpha versions `0.x` among them, are not patched.

## What we treat as a security problem

- **A crash on any input**: a panic, an abort or a stack overflow of `streamlog` or of the
  embedding API, on a source program, an input line or a value offered through the API.
  A program that is refused, or a run that ends with one of the documented exit statuses
  (`docs/syntax.md`), is not a crash. The memory limit of the command line
  (`--max-memory`, 8 GiB by default) ends a run with status 5; without a limit
  (`--max-memory none`, or an embedding host that installs no counting allocator),
  running out of memory aborts the process, which is not a crash either.
- **An accepted program that goes wrong when it runs**: a program that `streamlog check`
  accepts and that breaks a guarantee of the specification (§4: type preservation,
  progress, single assignment of futures, a unique owner for every write capability), or
  a run whose visible events are not an execution of the program. A disagreement between
  the parallel runtime and the reference machine belongs here too.
- **Memory safety in the two crates with `unsafe` code**: `streamlog-devices` (Metal
  through the Objective-C runtime, OpenCL and CUDA through `dlopen`) and
  `streamlog-memory` (the counting allocator, which passes every call on to the system
  allocator).
- **A resource limit that does not hold**: the memory limit (`--max-memory`), the limit
  on live tasks (`--max-tasks`), the nesting limit of the parsers, the step limit of
  `ref run`.

## What a StreamLog program can do

A StreamLog program has no access to files, the network or other processes of its own. It
acts only through the environment channels (`Ext`) that its host connects: in the embedding
API, the calls the host makes; on the command line, the standard input and output, and what
the options grant to a program that includes the library module `host`:

- files inside the directories of `--allow-read` and `--allow-write`, links that lead out
  excluded; environment variables with `--allow-env`;
- since `0.4.4`, TCP at the addresses of `--allow-listen` and `--allow-connect`, and nowhere
  else. Connections are **not encrypted** and nobody is authenticated: listen on the loopback
  interface, and put a proxy with TLS in front of a server that others reach. What the other
  side sends is bounded: 64 KiB read ahead of the program and 65,536 characters in a line for
  each connection, and `--max-connections` (256) connections at a time. A connection that says
  nothing takes one of these places until the program's own time limit ends it.

Every grant is off unless the option is given.

A program can still use processor time without bound: a recursive procedure may run for
ever. Its memory is bounded by `--max-memory` (8 GiB unless you say otherwise), and its
tasks by `--max-tasks`. When you run programs you do not trust, set both to what you can
spare, and limit the time of the process yourself (for example with `timeout` or a
container).

The GPU devices load system libraries when they start: the Metal frameworks are linked
when StreamLog is built on macOS; OpenCL is loaded from its system path on macOS and by
name (`libOpenCL.so.1`) elsewhere; CUDA is loaded by name (`libcuda.so.1`, and
`libnvrtc.so` or one of its versioned names). Both are loaded on Unix only. A changed library search path (`LD_LIBRARY_PATH`) can make a device load
another library: run `streamlog` with an environment you trust. The default device,
`cpu`, loads nothing.
