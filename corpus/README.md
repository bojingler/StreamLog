# The compatibility corpus

A recorded set of accepted programs, each with the traces it may show. Every later version must
accept each of them and run it only to traces that its record admits. This is the promise of
[`docs/language/syntax.md`](../docs/language/syntax.md) (*What is normative, and what is promised*), held by a test.

**State: the recording that counts.** It was made for specification v0.13.12, at which its author first
closed it, and every version from `1.0.0-beta.1` on is held to it. It is not made anew: programs may be added, and
a record changes only if it is itself wrong (*When a test fails*).

```sh
cargo test -p streamlog --test corpus                                    # hold this version to it
cargo test --release -p streamlog --test corpus -- --ignored --nocapture # add programs that are new
```

## What is in it

| Group | Programs from |
| --- | --- |
| `conformance/` | the conformance suite: all its cases that must be accepted, those of a table with each query operator |
| `examples/` | `examples/` |
| `library/` | `lib/tests/`, the tests of the standard library |
| `skills/`, `guides/`, `syntax/` | the programs in the skills, in `docs/guides/` and in `docs/syntax.md`, each with the files that its page gives |
| `edits/` | a sample of 200 accepted edits of those programs and of generated ones |

How many programs and traces each group has stands at the head of [`index.txt`](index.txt).

An **edit** is a small change that the fuzz test makes: a line left out, an integer changed, an action
repeated. Such programs are what nobody thought of writing. The recorder takes the seeds in order and keeps
an edit if it is accepted, is small, shows at least two events and is a new program (not one with other
names for its variables). At most a quarter are of one kind, at most two are of one program of the
repository, and at least 40 have more than one trace.

**No refused program is recorded.** That a program is refused is not promised: a later version may accept
it.

**Every promised name is used.** The recorder stops if a public name of a library module or a built-in is
used by no program: its meaning could change and no record would tell. The test does not ask this, since a
later version may have names that this corpus cannot know.

## A record

`conformance/S1.traces` is the record of `conformance/S1.sl`:

```text
origin: conformance/spawn/cases.txt, case S1
program: S1.sl
input: go?7
runs: every
trace: go?7 out!7 ✓
```

`origin` says where the program came from; nothing reads that place any more. `input` lines are given on
standard input. A trace is written as `streamlog run --trace` shows it, on one line; `trace: none` is a
run that shows nothing and waits. A line of any other form is an error, so nothing in a record goes unread.

| `runs:` | What it says | What a later version must do |
| --- | --- | --- |
| `every` | Every run ends, and these are all the traces | show exactly these |
| `some` | Some traces, and `because:` why not all. `trace:` is a whole one, `begins:` the start of a run that goes on | still admit each of them |
| `none` | No run shows anything (a search without end) | accept the program |

## What was decided, and why

**A record stands on its own.** The programs are copies, with the files they include and the tables they read
beside them (`examples/rdfs/` is one program with its files). A change to `examples/` or `conformance/`
does not change the corpus. **The standard library is not copied**: a program is promised to work with the
library of the version that runs it, so a changed answer of the library is what the test must find.

**Of `every`, both directions are checked.** A trace that is new is a meaning the program did not have. A trace
that is gone was promised as well: the document says that a program may show *the same* traces. The reference
machine is held to both. The parallel runtime is held to one: what it shows must be in the record. It chooses
one trace each run, and which one is not promised.

**The bounds.** The recorder explores up to 30,000 states and 200 traces. More states would move a few examples
from `some` to `every` and cost the test its time. The test allows four times as many, since how many steps a
program takes is not promised. A version that needs more fails, and somebody should look before the bound is
raised. A program that can show an event any number of times before it ends has traces without end, and is
recorded as `some`.

**The runtime is held three times**: with one worker, with four that change tasks after each step, and with
three that take turns of random length. Then the command that is promised, `streamlog run <file> --trace`, is
held to the record with its standard input, its standard output and its exit status.

**Programs that use the host** (the clock, files, the network) have no repeatable runs with a real host. They
are recorded with the host's replies given as `input` lines, or, without such lines, up to the point where they
wait for the first reply. The promised command answers such requests itself, so it is not run on them.
The lines `% host-…:` with which a program describes its host to `streamlog test` are comments here.

**The files are kept byte for byte.** `.gitattributes` turns off the conversion of line ends for this
directory. The index has a checksum of each file, so that a record that was edited, lost or added by
hand is found: without it, a trace taken out of a record of `some` would go unnoticed.

**What Beta promised is sealed.** [`beta.txt`](beta.txt) lists the files that `1.0.0-beta.1` was made with, and a
test holds every line of it. The index alone would not do: whoever changes a record can write the index anew.

## What it cannot find

- In a program of `some`, a **new** trace that both machines of a later version show: the runtime's trace is
  not in the record, and the reference machine that is asked about it is the later one. Nor does the test
  notice there that a trace which was not recorded is gone.
- In a program of `none`, anything but a refusal.
- A race that the runtime loses once in a thousand runs: each program runs three or four times. The property tests are
  for that.
- What a real host does, and what a device does: `@gpu all` runs here on `cpu`. The tests of the command
  line and the conformance suite on each device are for these.
- What is not promised: messages, layouts, speed, `explain`, `plan`, the Rust interface.

## When a test fails

Mend the version, not the record. A record may change only when it is itself wrong, that is, contradicts the
specification it was made under. Such a change is an erratum, and the changelog names the program.

Programs may be added, and none is taken away.

## Recording

The recorder is the ignored test `record_what_is_new` in `crates/streamlog/tests/corpus/`. It records the
programs that the repository has now, adds those that the corpus does not have, and writes the index. **It
replaces nothing.** If a program of the repository has changed since it was recorded, the corpus keeps the
program and the record as they are, and the recorder names it; to have the changed one too, give it a name of
its own. The sample of edits was taken once, for Beta, and is not added to.

It is deterministic: the same sources give the same bytes. It validates every state of the programs it
explores, and runs each on the parallel runtime before it writes the record. If a program cannot be recorded,
it says which, and adds nothing.
