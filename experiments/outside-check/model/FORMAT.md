# Programs in the neutral form

Each file holds one program as JSON: the abstract syntax of Section 1 of the specification, one object for each production, so that nobody has to read a notation. Nothing in it says whether the program is well-formed or well-typed, and it may be neither.

- **Program**: `data`, `ext`, `predicates` (declared by `pred`), `tables`, `procedures`, `main` (the initial process). The prelude of 1.9 is not written; it belongs to every program.
- **Types**: `{"type":"int"}`, `rat`, `string`; `data` with `name` and `args`; `param` with `name` and `name_free` (true for a parameter written with the sign for name-free types); `ch`, `snd`, `rcv` with `payload` and `promises` (for `ch(τ ; prom(τ₁), …)` the types `τ₁, …`); `fut` and `set` with `of`. In the signature of a procedure, `{"promise": τ}` is a parameter of the type `prom(τ)`; all others have `mode` and `type`.
- **Terms**: `var`, `int`, `rat`, `string` (numbers as texts), `con` (a constant or constructor with `args`), `name` (a channel or future), `end` (`pole` is `send` or `receive`), `set` with `elements`, and `ascription` (`of`, `as`).
- **Pure goals** are lists of steps in their order, without the `0` at the end: `unify`, `call`, `not`, `exists` (its scope is the rest of the list), `aggregate` (`count`, `sum`, `min`, `max`, with `destination`, `tuple` and `query`).
- **Processes**: `0`, `act` (`act`, `then`), `if`, `par`, `on`, `new channel`, `new future`, `exists`.
- **Actions**: `send` (with `capabilities`), `receive` (binds `variable`, and the promise variables in `promises`), `unify`, `resolve` (`φ! := t`), `wait` (binds `variable`), `call`, `spawn`, `group` (`outcome` is its write capability), `once`, `all` (`form` is `all`, `tabled all` or `@gpu all`).
- **Write capabilities** stand as `{"capability":"future","name":…}` for `φ!` and `{"capability":"variable","name":…}` for a promise variable. In the arguments of a call either a term or a capability may stand.
- Binders have been renamed apart where a name was bound twice: a variable whose name ends in `#` and a number is another variable than the one without it.
- **What the files no longer show.** They were written by a program that keeps numbers, sets and tables in one form: `4/2` stands as `2`, the elements of a set and the rows of a table stand in canonical order and without repetition. So a file cannot show that your program reads another order rightly.
