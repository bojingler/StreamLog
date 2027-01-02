# What is normative, and what is promised

The syntax and the host interface of StreamLog were one document until `1.0.0-beta.19`, `docs/syntax.md`. Its text now stands on the pages of `docs/language/` and
`docs/reference/`, unchanged, and "this document" below means these pages together.

**What this document defines.**

- The two concrete syntaxes: the characters and tokens of a program file, the two grammars,
  the notation for operators, lists, patterns and clause sets with its translation into the
  language of the specification, and how a program is put together from several files, table
  files and modules of the library.
- The library: its public names and what each one answers.
- The host interface of `streamlog run` and `streamlog ref run`: the line protocol, JSON at
  the boundary, the services of the module `host`, the files that `--write` writes, and the
  exit statuses.

**Normative since Beta**, that is since `1.0.0-beta.1`, for which the specification was closed at
v0.13.12. It was reopened on 2027-01-01 for corrections, and v0.13.13 to v0.13.16 corrected omissions (errata E10 to E12) and decided what had been left open, without changing what this implementation accepts; it is open for corrections of this kind; what is promised below does
not depend on whether it is open or closed. Where the implementation does something else than this document says, the implementation is
wrong and is repaired. In an alpha version (`0.x`) this document described the implementation, and both
could change.

**This document and the specification.** The specification decides which programs are
well-formed and well-typed, what they mean, and which traces a run may show. It leaves to
this document how a program is written: the spelling of every form, the words that this
spelling reserves besides those of §1.1 ([*Restrictions of the concrete syntax*](../language/syntax.md#restrictions-of-the-concrete-syntax)), and the
notation (§6, item 15). Where both speak of the same thing, the specification decides. A sign
such as §1.6 refers to a section of the specification.

**What Beta promises.** Two sentences say it, for every version from `1.0.0-beta.1` on:

1. *Promised* are which programs are accepted and what they mean, the written form of values (§1.2),
   the traces, the exit status with the diagnostic that §5 requires with it, and one way of running a program
   that shows all of these: `streamlog run <file>`, with its inputs on standard input, its outputs on standard
   output, and `--trace` for the whole trace.
2. *Not promised* are the other options of the commands, the layout of what `query` prints (the values in it
   have the written form), all that `explain` and `plan` print, the protocol of the workspace
   server `streamlog mcp`, and the test equipment, that is `streamlog conform` and the harness of §5.1.

What is in neither sentence nor in the table is not promised. A format in the table is promised, and the
option that asks for it is not. `explain` and `plan` show how an answer is
computed, which §4.3 leaves free. What a program exchanges with the module `host` is promised, as the types and
answers of every module of the library are. The parts of the first sentence, and what else is promised:

| Promised | Defined in |
| --- | --- |
| both grammars | [Lexical rules](../language/syntax.md#lexical-rules-both-syntaxes), [Formal syntax](../language/syntax.md#formal-syntax), [KL1-flavoured syntax](../language/syntax.md#kl1-flavoured-syntax), [Restrictions](../language/syntax.md#restrictions-of-the-concrete-syntax), [Operators and lists](../language/syntax.md#operators-and-lists), [Patterns and clause sets](../language/syntax.md#patterns-and-clause-sets), [Included files](../language/syntax.md#included-files), [Tables read from files](files.md#tables-read-from-files) |
| what is accepted, and which traces a program may show | the specification (§1 to §3), for a program as this document reads it |
| the line protocol, JSON and TSV as written and read | [Host interface](host-protocol.md#host-interface-of-streamlog-run-and-streamlog-ref-run) and [Values](host-protocol.md#values); [JSON at the boundary](host-protocol.md#json-at-the-boundary); [Formats](files.md#formats) and [Encodings](files.md#encodings) of table files; [Sets written to files](files.md#sets-written-to-files) |
| the exit statuses, and that a deadlock and a waiting run are reported as §5 requires | [Exit statuses](cli.md#exit-statuses) |
| the command `streamlog run <file>` with `--trace` | [Host interface](host-protocol.md#host-interface-of-streamlog-run-and-streamlog-ref-run) |
| limits only ever rise (10,000 levels of nesting, for example) | [Limits](../language/syntax.md#limits) |
| the published names and answers of the library | [The standard library](standard-library.md#the-standard-library) |

**Not promised** either:

- the wording of messages and warnings;
- which of several admissible traces a run shows;
- speed, memory use, and the device that computes a query;
- the text of reports on standard error;
- the interface for hosts in Rust, the crate `streamlog-host` ([Embedding](../integrations/rust.md)), until `1.0.0`: from then on it is promised by
  semantic versioning, and everything in the other crates stays unpromised;
- the helpers of the library: a name of a module that [The standard library](standard-library.md#the-standard-library)
  does not list.

So a program that `1.0.0-beta.1` accepts is accepted by every later version and may show the
same traces. Every version is tested for it against the programs and traces in `corpus/`. There is
one exception: where the checker accepts a program that the specification refuses, the repair may
refuse it, and the CHANGELOG says so. That a program is refused is not promised: a later version may give a meaning to
a text that is no program today, in the places that §1.1 keeps free for it (*What a later
version may take*).
