# How StreamLog is checked

Three things are kept together here: a specification, proofs in Lean, and programs in Rust. **The proofs are about the language, not about the Rust code.** What
connects the code with the language is tests, and for single runs, and all runs of small programs, a checker that is proven.

```mermaid
%%{init: {"flowchart": {"wrappingWidth": 420}}}%%
flowchart TB
    spec["<b>Specification</b> v0.13.16<br/>rules, theorems, required cases"]
    lean["<b>Lean 4</b><br/>the rules as definitions,<br/>the theorems proved"]
    psi["<b>Reference machine</b> (Rust)<br/>one function for each rule"]
    pim["<b>Parallel runtime</b> (Rust)"]
    delta["<b>Bulk engine and devices</b> (Rust)"]
    spec -- "written down again by hand" --> lean
    lean -- "gaps found, corrected by the author" --> spec
    spec -- "written down again by hand" --> psi
    spec -- "required cases, run as tests" --> pim
    spec -- "required cases, run as tests" --> delta
    psi -- "every run must be one of its executions:<br/>cases and generated programs" --> pim
    psi -- "the same answers:<br/>cases and generated programs" --> delta
    check["<b>Checker</b> (Rust)"]
    others["<b>Three more checkers</b> (Python)<br/>each written from the text alone"]
    spec -- "written down again by hand" --> check
    spec -- "read again by somebody who knew nothing else" --> others
    others -- "the same verdicts:<br/>cases and generated programs" --> check
    lean -- "a proven checker names<br/>all traces of small programs" --> psi
    lean -- "and computes<br/>single runs anew" --> pim
```

| Link | What holds it | What it does not show |
| --- | --- | --- |
| Specification to Lean | The rules are definitions there, and Theorems 1 to 5 are proved about them, with no axiom of our own. [`proofs/README.md`](../../proofs/README.md) says what each result assumes and how each rule is read | That the definitions say what the text says. The model that wrote them has compared them with the text, and the regression cases of §4.5 are examples there. No person has compared them |
| Specification to the reference machine | One function for each rule. After every step the state is checked for the typing that Theorem 1 speaks of. The [cases of the specification](../../conformance/README.md) pass, small ones under every interleaving | That no rule is misread in a way that no case shows. Two further machines were written from the text alone and held against the same small programs, [one](../../experiments/outside-check/TRIAL.md) by a model of the same family and [one](../../experiments/outside-check/LUNA6.md) by a model of another: no difference spoke against ours |
| Reference machine to the parallel runtime | The same cases on 1 to 16 workers. Runs of generated programs are followed on the reference machine, each step an allowed one. The protocol by which tasks sleep and wake is model-checked with loom, on tiny programs and with at most three preemptions in most tests | Programs of a kind that the generators don't make, and schedules that didn't come up |
| Lean to single runs of both machines | The steps of a run, for the parallel runtime from its record, are computed anew by functions that are proven to take only steps of the rules: **a trace that they accept is one that the specification allows**, if the proven type checker has said yes to the program. All of 5,132 runs of such programs were accepted, 2,464 of them of the parallel runtime, also runs with bulk queries, whose answers the functions compute by themselves ([what runs](../../proofs/README.md#what-runs)) | Anything about a run that nobody checked. The programs that write and read the files are not proven |
| Lean to **all** runs of the reference machine | For a small program every order of steps is explored, and a function that is proven to accept only complete explorations names the traces: **exactly those that the specification allows**, with the inputs that it is given, and those of runs that wait for more. The explorer in Rust finds the same ones, in 6,607 different programs; 433 of them read input, and were explored a second time with inputs at any moment | Programs with too many states. Of inputs, all but those that were given |
| Lean to the Rust checker | A type checker in Lean that is proven right judges the same programs: **it finds every one of 18,648 different programs well-typed that Rust accepts** ([what runs](../../proofs/README.md#what-runs)) | A program that Rust refuses although the specification allows it: the proven checker may say no to such a one, too |
| Reference machine to the bulk engine | The same cases on every device, and generated programs whose relations must be those of the definition. Each primitive of a GPU gives bit for bit what the reference device gives | The same, and devices that we don't have |
| Specification to the checker | The cases of §2.6. And **three more checkers, each written from the specification alone** by an agent that had seen nothing of this one: they give the same verdict on almost 26,000 different generated programs ([experiment](../../experiments/lowering/RESULTS.md)) | That the four are not wrong together: all were written by models of one family, and the programs come from our generators |
| Memory and threads in the Rust code | Most crates forbid `unsafe`, so Rust itself excludes errors of memory and data races there. The others run under checkers for both ([below](#memory-and-threads)) | The code of the drivers, and what the tests do not reach |
| One version to the next | The [compatibility corpus](../../corpus/README.md): 588 programs with the traces that they may show | What none of them uses |

A test that never fails proves little. So we put mistakes into the code on purpose, such as a lost wake-up, a wrong order or a dropped row, and see whether the tests find them. The
changelog says for each version how many there were and which were not found.

The [white paper](../white-paper.md) has all this in more detail, with the errors that escaped (Section 6), and what the proofs assume (Section 4).

Where a proof or a machine disagreed with the specification, the case is in [`spec/ERRATA.md`](../../spec/ERRATA.md): twelve so far, all corrected in the text by its author.

## Memory and threads

Four crates contain `unsafe` code, which Rust does not check: the calls of the graphics cards, the allocator that counts, the handler of signals, and the page for the browser ([why](../implementation/building.md)). Since 2 January 2027 three checkers have looked at it, on an Apple M4 Max with a nightly Rust:

| Checker | What ran under it | Result |
| --- | --- | --- |
| AddressSanitizer: reads and writes outside of a block, or after its end | the tests of `streamlog-memory`, `streamlog-signal` and `streamlog-devices`, these with `metal`, `ane`, `opencl`, `cores` and `xpu` | nothing found |
| ThreadSanitizer, with the standard library built for it: data races | the 55 test programs of `streamlog-core`, `-memory`, `-delta`, `-devices` and `-pim`, with fewer generated programs than usual in most; more than 400 tests passed. Left out were tests with very deep recursion, which this checker cannot follow. Four of the programs were stopped after four minutes, before all of their tests had ended | no race found, nor in the four until then |
| Miri, which interprets each step by the rules of Rust's memory | the allocator, and the pool of threads of `cores`, this in eight orders of its threads | nothing found |

A race planted in a small program was found, although its output was right. **Not covered**: `cuda`, the code for Linux and Windows alone, and the WebAssembly exports. Of a driver the checkers see only the calls into it. How to run them is in [building](../implementation/building.md#memory-and-thread-checkers).

## Errors that code and tests share

Code, tests, proofs and most of these documents were written by one AI model. So a misunderstanding may stand on both sides of a comparison, and then everything is green. This is the weakest point of all that is
described here. Of sixteen faults that reached a release and that we looked at again, none was found by a required case, and none by a mistake planted on purpose, though to one such a mistake led because it was not noticed: wider random programs found them, a use for something
else, a comparison of a document with the program, a run under other conditions, or the attempt to prove more.

What works against it is **somebody who reads the specification without knowing the program**. On 1 January 2027 three agents in fresh sessions did that for the type checker, by rules written down before, with two more that
did *not* get the specification as a control:

| | 1,000 hidden programs | 29,028 further ones, by no rule fixed before |
| --- | ---: | ---: |
| the three, and our checker | the same verdict on all | the same verdict on all |
| the first control | 89.1 % | 80.6 % |
| the second control | 97.1 % | 90.5 % |

The controls were often wrong at the same programs, 2,379 times where chance would give 532: what a model takes for granted, another session of it takes for granted, too. With the specification there was nothing left
to share. The three also noticed what nobody had who knew the program, erratum E10. And where programs were altered so that no front end of ours would write them, it showed three rules of our concrete syntax that no page had named. The programs, the rules and the limits are in
[`experiments/lowering`](../../experiments/lowering/RESULTS.md).

The same was done for the **reference machine** on the same day, in the [trial](../../experiments/outside-check/TRIAL.md) of a package that is meant for other readers: an agent wrote a second one from the text alone. It allows exactly the same traces as ours
for 135 required cases and 300 hidden programs, over every order of steps. It also found two errata, E11 and E12, and nine errors in the key with which we had wanted to judge it. The same limits hold: one family of models, small programs, our generators.

**A model of another family** did it on 2 January 2027, OpenAI's GPT-6-Luna, with the same package ([results](../../experiments/outside-check/LUNA6.md)). Its machine gives the same traces for all required cases and for 289 of the 300 hidden programs, and no answer for the others, where it met limits of its own. Held against 6,818
programs whose traces are proven, with these limits off, it differs in 22: in 11 it follows a convention for runs without an end, and in 11 it has an error, which the specification decides. None speaks against StreamLog. It also noticed that five cases of our package lacked their inputs.

What is still to come is a person who reads from [outside](../../experiments/outside-check/owner/README.md), and more that is **proven** and runs ([roadmap](../../ROADMAP.md#the-beta-period)). There is a good part of it: the order of values, all 34 built-ins, unification, the search, the extensions of bulk queries and the steps of a run are functions in Lean, with the proof that
they do what the specification defines. The Rust code gives the same answers in 136,000 random calls of built-ins, 80,000 problems of unification and 5,630 searches, and the checker of runs in the table above is made of them ([what runs](../../proofs/README.md#what-runs)). So two things that were written down separately, the rules in Lean and the reference machine in Rust, have met for the
first time in something else than a reader's eye. They agreed.

**A definition in Lean can be wrong, too, and then a theorem is true and says too little.** That has happened three times. The first, from `1.0.0-beta.1` to `1.0.0-beta.28`, let a clause be taken with two channels of the environment exchanged, if they had the same type. So more traces counted as allowed than the specification allows, in every theorem
about runs, that of the checker of runs among them. What the checker *computes* was right, and so were the machines. No test could show it, and no proof of "what is accepted is allowed" either, since a definition that allows too much only makes such a proof easier. It came out on 1 January 2027 in the proof of the
other direction, that a task has only *one* step up to names. All theorems hold with the right definition, and [the case is kept](../../proofs/StreamLog/RegressionVariants.lean).

The second came out the same evening. In `1.0.0-beta.27` and `1.0.0-beta.28` the theorem on the checker of runs let a program end in a deadlock where there is none, if two of its tasks wrote the names of their new channels alike. The checker never accepted such an end, but its theorem did not say so. Now it does,
and [that case is kept](../../proofs/StreamLog/RegressionEnds.lean) too. Both would have made the next theorem false, and so it is a better guard than any test: for whole explorations the traces found are *exactly* those that the definitions allow ([what runs](../../proofs/README.md#what-runs)). That the definitions are those of the text is still for a reader to say.

The third was in this very theorem. In `1.0.0-beta.30` and `1.0.0-beta.31` two of its assumptions contradicted each other for every program whose initial process calls something, so for these it was true and said nothing. It came out on 2 January 2027, when a function was written that **decides** the assumptions instead of taking them for granted. This is the cure for this kind of
error, and it is in place since `1.0.0-beta.32`: a type checker that is proven right says of each program that is compared whether the theorems speak of it. Where it says yes, no assumption on the program is left.

**The work on that direction has found a fault in the explorer, too**, on which much of this page rests. Since `0.4.0` it could take two states for one that differ in something that nobody can reach any more, although a rule looks at it, and so leave a trace out. No case, no generated program and no reader had a program of this kind; the comparison with what is proven showed no difference.
But a fault that we had planted went unnoticed there, and that led to the question what else these programs could not show. The explorer is repaired in `1.0.0-beta.29`, and [the program](../../crates/streamlog-psi/tests/explore.rs) is among the tests.

## Evaluations of the skills

At some releases, assistants that had only the skills and the program wrote the programs that the release names: [0.2](evaluations/0.2.md), [0.3](evaluations/0.3.md), [0.4](evaluations/0.4.md),
[Beta](evaluations/1.0-beta.md).
