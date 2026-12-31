# Security policy

This page is about problems that somebody could use against somebody else. **Everything else is best reported in public**,
as an [issue](https://github.com/bojingler/StreamLog/issues/new/choose): a crash with a program of your own, a wrong answer, a program
that is refused or accepted by mistake, a disagreement between the two machines. Others can then see it, and add to it.

## Reporting a problem in private

Report it on GitHub, with [*Report a vulnerability*](https://github.com/bojingler/StreamLog/security/advisories/new), where only
the maintainers see it, or by e-mail to **incident@hyper-go.com**. Please don't open an issue, a pull request or a
discussion about it.

A useful report says:

- what is affected: a command of `streamlog`, a host that uses `streamlog-host`, a device, the workspace server
  (`streamlog mcp`);
- the version (`streamlog --version`) or the commit;
- a program, an input or a sequence of calls that shows the problem, as small as you can
  make it;
- what happens, and what you expected.

You will get an answer to your report. Please give us a reasonable time to fix the problem
before you publish anything about it.

## What belongs here

- **Memory safety**: anything that reads or writes memory it should not. Four crates have `unsafe` code: `streamlog-devices`
  (the GPUs, and the threads of `cores`), `streamlog-memory` (the allocator that counts), `streamlog-signal` (SIGTERM and
  Ctrl-C) and `streamlog-web` (what the browser calls).
- **More than was granted**: a program that reads or writes a file, reads an environment variable or reaches an address
  that its host did not allow it, or a call to `streamlog mcp` that leaves the server's directory.
- **A limit that does not hold**: on memory (`--max-memory`), on live tasks (`--max-tasks`), on connections
  (`--max-connections`), on the nesting of programs and inputs, on the steps of `ref run`.
- **A crash that a stranger can cause**: a panic, an abort or a stack overflow through data that does not come from whoever
  runs StreamLog. Examples are what a client sends to a server written in StreamLog, an input that a host passes on, and a program
  that a service accepts from its users.

A program that is refused, or a run that ends with one of the documented exit statuses (`docs/language/syntax.md`), is not a crash. Running
out of memory where nothing limits it is not one either: with `--max-memory none`, and in a host, the process aborts.

**If you are not sure**, report it in private. We can move it into the open together.

## Versions

StreamLog is in **beta**: version `1.0.0-beta.N`. The language no longer changes under a program, but a
beta is not meant for production use. Fixes go into the next version and into the main branch;
earlier versions, the alpha versions `0.x` among them, are not patched.

## What a StreamLog program can do

**While it runs**, a StreamLog program has no access to files, the network or other processes of its own. It
acts only through the environment channels (`Ext`) that its host connects: in a host in Rust, the calls that the host
makes and the `Services` it grants; on the command line, the standard input and output, and what
the options grant to a program that includes the library module `host`:

- the files, and those inside the directories, of `--allow-read` and `--allow-write`, links that lead out
  excluded; environment variables with `--allow-env`;
- since `0.4.4`, TCP at the addresses of `--allow-listen` and `--allow-connect`, and nowhere
  else. Connections are **not encrypted** and nobody is authenticated: listen on the loopback
  interface, and put a proxy with TLS in front of a server that others reach. What the other
  side sends is bounded: 64 KiB read ahead of the program and 65,536 characters in a line for
  each connection, and `--max-connections` (256) connections at a time. A connection that says
  nothing takes one of these places until the program's own time limit ends it.

Every grant is off unless the option is given. The time, timers, random numbers and the arguments after `--` need no option on the command line;
a host in Rust grants these too, or not.

**When it is loaded**, a program names the files it is made of: its `include` lines and its tables (`from "…"`) may name any
file that whoever runs `streamlog` may read, also outside the program's directory, and a message about such a file may quote
a line of it. No option is needed for that, and `streamlog check` reads them too. So look at these lines before you load
a program of a stranger. A host in Rust takes such a program with `Program::from_text`, which reads no file, and
`streamlog mcp` refuses every file outside its directory (tables only since `1.0.0-beta.12`).

A program can still use processor time without bound: a recursive procedure may run for
ever. On the command line its memory is bounded by `--max-memory` (four fifths of the machine's or the container's memory unless you say otherwise; the buffers on a GPU with memory of its own
are not counted), and its
tasks by `--max-tasks`. When you run programs you do not trust, set both to what you can
spare, and limit the time of the process yourself (for example with `timeout` or a
container). A host in Rust limits the tasks (`Options::max_tasks`) and can stop a run at any time (`Run::stop`), but
nothing bounds the memory of a run there: give the process a limit of its own.

The default device, `cores`, loads no library. The GPU devices use those of the system when they start, which `--device`
and `streamlog devices` ask for: on macOS the frameworks of the system; elsewhere OpenCL and CUDA by name
(`libOpenCL.so.1`, `libcuda.so.1` and `libnvrtc.so` under Linux; `OpenCL.dll`, `nvcuda.dll` and `nvrtc64_*.dll` under
Windows, the last from the directory in `CUDA_PATH` first). A changed search path (`LD_LIBRARY_PATH`, `PATH`,
`CUDA_PATH`) can make a device load another library: run `streamlog` with an environment you trust.
