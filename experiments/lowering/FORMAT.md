# Programs in the neutral form

Each file holds one program as JSON: the abstract syntax of Section 1 of the specification, one object for each production, so that nobody has to read a notation. Nothing in it says whether the program is well-formed or well-typed, and it may be neither.

- **Program**: `data`, `ext` (each channel with the type of what it carries), `predicates` (declared by `pred`), `tables`, `procedures`, `main` (the initial process). The prelude of 1.9 is not written; it belongs to every program.
- **Types**: `{"type":"int"}`, `rat`, `string`; `data` with `name` and `args`; `param` with `name` and `name_free` (true for a parameter written with the sign for name-free types); `ch`, `snd`, `rcv` with `payload` and `promises` (for `ch(τ ; prom(τ₁), …)` the types `τ₁, …`); `fut` and `set` with `of`. In the signature of a procedure, `{"promise": τ}` is a parameter of the type `prom(τ)`; all others have `mode` and `type`.
- **Terms**: `var`, `int`, `rat`, `string` (numbers as texts), `con` (a constant or constructor with `args`), `name` (a channel or future), `end` (`pole` is `send` or `receive`), `set` with `elements`, `tuple`, and `ascription` (`of`, `as`).
- **Pure goals** are lists of steps in their order, without the `0` at the end: `unify`, `call`, `not`, `exists` (its scope is the rest of the list), `aggregate` (`count`, `sum`, `min`, `max`, with `destination`, `tuple` and `query`).
- **Processes**: `0`, `act` (`act`, `then`), `if`, `par`, `on`, `new channel`, `new future`, `exists`.
- **Actions**: `send` (with `capabilities`), `receive` (binds `variable`, and the promise variables in `promises`), `unify`, `resolve` (`φ! := t`), `wait` (binds `variable`), `call`, `spawn`, `group` (`outcome` is its write capability), `once`, `all` (`form` is `all`, `tabled all` or `@gpu all`).
- **Write capabilities** stand as `{"capability":"future","name":…}` for `φ!` and `{"capability":"variable","name":…}` for a promise variable. In the arguments of a call either a term or a capability may stand.
- Binders have been renamed apart where a name was bound twice: a variable, a channel or a future whose name ends in `#` and a number is another one than that without it.

# Runs

`lowering schedules` and `lowering record` write one object on a line for each program: `id`, `program` in the form above, and `runs`. A run has

- `machine`: `reference` or `parallel`, the one that took it;
- `steps`, each a list: the number of the task, the name of the rule, and for an input its value. The first task has the number 0. New tasks get the numbers above all that are there, for `par` first the left side and then the right one; a task that has gone leaves its number free. The steps within a search,
  `R-SEARCH` and `R-ALL-ANS`, are left out, since they concern nobody else: the rule with which the search ends stands for them;
- `trace`: what was shown, each with a `label`: `out` and `in` with `channel` and `value`, `err` and `caught` with `error`, a list of words such as `["poisoned","fail"]`;
- `end`: `ok` for `✓`, `dead` for `δ`, or `waits`: the run waits for the environment, which gives nothing more. Runs without an end are not written.

Beside `program` stands `instances`: for the calls of predicates and procedures whose signatures have type parameters, the types that these stand for at the call (1.9), in the order in which the calls stand, for each clause in `predicates` and `procedures` and for `main`. Our checker has found them. Nobody has to believe it, since a reader can check them, as the one in Lean does.

`lowering checked` writes `id`, `program`, `instances` and `refused`: the kind of reason for which our checker refuses the program, or nothing.

`lowering explored`, and `lowering whole` for one program in a file, write `id`, `program`, `states`, the number of states that the explorer in Rust has seen, `inputs`, the values that the environment gives, each with `channel` and `value`, and `traces`: every trace that the program may show for them, each with its `trace` and `end` as above. The next value comes when the program waits, and is left out if no task receives on its channel. Where a program reads input, `early` has `inputs` and `traces` once more: those values that some task takes, if each may come as soon as a task receives on its channel, and the environment may stop at any time. Programs with too many states are left out, and those with a run that goes on showing something for ever; how many, and why, stands on standard error.
