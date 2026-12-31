# How StreamLog is checked

Three things are kept together here: a specification, proofs in Lean, and programs in Rust. **The proofs are about the language, not about the Rust code.** What
connects the code with the language is tests.

```mermaid
%%{init: {"flowchart": {"wrappingWidth": 420}}}%%
flowchart TB
    spec["<b>Specification</b> v0.13.12<br/>rules, theorems, required cases"]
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
    lean -. "no proof about the code" .- psi
```

| Link | What holds it | What it does not show |
| --- | --- | --- |
| Specification to Lean | The rules are definitions there, and Theorems 1 to 5 are proved about them, with no axiom of our own. [`proofs/README.md`](../../proofs/README.md) says what each result assumes and how each rule is read | That the definitions say what the text says: people have compared them, and the regression cases of §4.5 are examples there |
| Specification to the reference machine | One function for each rule. After every step the state is checked for the typing that Theorem 1 speaks of. The [cases of the specification](../../conformance/README.md) pass, small ones under every interleaving | That no rule is misread in a way that no case shows |
| Reference machine to the parallel runtime | The same cases on 1 to 16 workers. Runs of generated programs are followed on the reference machine, each step an allowed one. The protocol by which tasks sleep and wake is model-checked with loom, on tiny programs and with at most three preemptions in most tests | Programs of a kind that the generators don't make, and schedules that didn't come up |
| Reference machine to the bulk engine | The same cases on every device, and generated programs whose relations must be those of the definition. Each primitive of a GPU gives bit for bit what the reference device gives | The same, and devices that we don't have |
| One version to the next | The [compatibility corpus](../../corpus/README.md): 588 programs with the traces that they may show | What none of them uses |

A test that never fails proves little. So we put mistakes into the code on purpose, such as a lost wake-up, a wrong order or a dropped row, and see whether the tests find them. The
changelog says for each version how many there were and which were not found.

The [white paper](../white-paper.md) has all this in more detail, with the errors that escaped (Section 6), and what the proofs assume (Section 4).

Where a proof or a machine disagreed with the specification, the case is in [`spec/ERRATA.md`](../../spec/ERRATA.md): nine so far, all corrected in the text by its author.

## Evaluations of the skills

At some releases, assistants that had only the skills and the program wrote the programs that the release names: [0.2](evaluations/0.2.md), [0.3](evaluations/0.3.md), [0.4](evaluations/0.4.md),
[Beta](evaluations/1.0-beta.md).
