# Part 2: a reference machine

Write the program that says, for a given program of the language, **every trace that it may show** according to Section 3: over every order in which its tasks can take their steps, and every choice that a rule leaves.

**You have** `../spec.md`, `../FORMAT.md`, and `cases/`: required cases of Sections 5.1 to 5.3, by their numbers; the specification says what they must show. (Some names have a form of the query in them, such as `G1-with-tabled-all`: where the specification writes `OP`.) Each file is an object with two fields: `program`, in the neutral form, and `inputs`, what the environment gives, each with its `channel` and its `value`, a term of the neutral form that is a value of the right type. `examples/` has four programs with inputs, and with the traces that are right for them, in the field `traces`.

**You write** `machine.py`, in one file. `python3 machine.py FILE...` prints one line for each file, in their order, as JSON: `{"case": "B2", "traces": [["out!1", "✓"]]}`.

**What a trace is**

- The visible labels (Section 3.2) of a run from the initial state, in their order, without `τ`. Each label is a text: `out!5`, `in?7`, `err(fail)`, `caught(closed)`, `✓`, `δ`. Values stand in the written form of Section 1.2, without blanks.
- A run ends when it halts; then its last label is `✓` or `δ`. Or it waits for the environment and nothing more comes; then it has no last label, and its trace is what it has shown until then.
- `traces` has each trace once. Their order does not matter.

**What the environment does.** It gives the inputs of the list in their order. It gives the next one only when no task can take a step of its own. If at that moment one or several tasks receive on its channel, one of them takes it (each choice is a run of its own). If none does, the input is skipped, and the next one is tried.

**What you may rely on**

- Every program given is accepted by the specification. You need not check it.
- Every run of every program given ends or comes to wait. None has more than 1,500 states, if states that differ only in the names of channels, futures, tasks and variables are taken as one. Programs are small; the search of a query ends.
- `tabled all` and `@gpu all` have the meaning of Section 3.6. You may compute the relation in any way.
- Take at most 60 seconds for a file. If you cannot answer, print the case with `"traces": null`.

Be literal: one function for each rule, as the specification has it, and no shortcuts for speed. Where it allows several things, all of them are traces. Test as you see fit. Other programs than those in `cases/` will be used afterwards.
