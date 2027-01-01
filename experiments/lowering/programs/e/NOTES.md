# What `check.py` assumes about the language

Sources: `TASK.md`, `FORMAT.md`, the programs in `cases/` (their verdicts are not given, so they only show which questions the specification asks) and general knowledge of typed logic languages, Datalog and linear types. "Sure", "likely" and "open" say how much I trust an assumption. The numbers are the ones used in the comments of `check.py`.

## Names and declarations

- **A1, likely.** Predicates, tables, procedures and built-in predicates share one name space; a second declaration is rejected. The same holds for types, for constructors, and for external channels, each among themselves. A type and its constructor may have one name (`pair`, `bag`). *Alternative:* procedures have a space of their own.
- **A2, likely.** The prelude has `list` (`nil`, `cons`), `pair` (`pair`) and `std::outcome` (`std::done`, others under `std::`), and a program may not declare them again. `option`, `maybe`, `bool`, `unit` are guesses: they are known, and a declaration of the program replaces them. Constructors `std::…` that I do not know are taken as `std::outcome`.
- **A3, open.** The prefixes `int rat ord set string str std` are reserved. Other prefixes (`lists::len`) belong to the program. Certain built-ins: `int::add/sub/mul`, `ord::lt/le/gt/ge/eq/ne`, `set::card`, `set::insert`, `member`. Others are guessed with their usual signature; a name with a reserved prefix that I do not know is let through with any types. *Alternative:* reject it.
- Everything used must be declared, in scope and have the right number of arguments. External channels are visible everywhere, other channels and futures only in their scope.

## Types

- **A4, sure.** Every argument has the declared type. A whole number is an `int` or a `rat`, as the place demands, and an `int` if nothing decides (N15, N32, N40); a term of type `rat` is never an `int`. No other conversion.
- A type that stays undetermined (`nil`, `{}` without a hint) is rejected and needs an ascription (N19, N22). Inference looks at one goal or action at a time.
- Type parameters are rigid within a clause (N37) and must occur in the signature (N35). Tables, `ext` and the initial process have none (N30).
- **Name-free types, sure:** `int`, `rat`, `string`, sets, data types without channels, ends or futures inside, and parameters with the sign. Sets, `ord::*`, columns of tables, aggregates, answers of `all` and parameters with the sign demand them. *Alternative:* unification of channels could demand it too; I allow it.
- **A5, likely.** Recursion at other types is allowed if the types do not grow around a cycle: N23 and N24 are rejected, N25 (two parameters swapped) is accepted. This goes for data types, predicates and procedures. *Alternative:* recursion only at the same types; then N25 is rejected.
- **A6, likely.** `ch` is not silently a `snd` or `rcv`: the end has to be written (N67 rejected, N67-end accepted). Sending and receiving on a `ch` itself is allowed (N59-one-name). *Alternative:* a channel fits where an end is expected, as in Go; then N67 is accepted.
- The capacity of a channel is at least 1 (open: 0 might be a rendezvous).

## Modes

- **A7, sure in the main.** Inputs are complete at the call; outputs are complete after it, and at the end of each clause. An output argument may be any term (N12-control). `x = t` completes one side if the other is complete; equations between incomplete terms are remembered, so `z = cons(h, r), app(t, y, r)` is accepted. *Alternative:* such equations give nothing, and that order is rejected.
- **A8, open.** The elements of a written set must be complete, also where it is used as a pattern.
- Messages, values for promises and arguments of `spawn` and `group` are complete. `spawn` and `group` take no procedure with outputs, since nobody waits for them (N07, N12).
- **A9, open.** `if` may bind variables; they are complete in the `then` branch only. *Alternative:* the question must be complete, as under `not`.
- **A10, open.** An incomplete variable may not occur in both sides of a `par`. An output may be completed in either side.
- `not`: all variables complete (N43). Aggregates: all variables besides their own complete (N47), their own answered by the query (N49). In `all`, variables that are neither complete nor in the template are allowed (N18); those of the template must be answered.

## Promises

- **A11, sure in the main.** Linear: each right to write is used exactly once on every path: by `resolve`, as an argument, in a message, or as the outcome of a group. Branches of `if` and `on` must use the same ones; the sides of a `par` share them out. A promise is no value, and a future may be read at any time.
- An unused promise is rejected even where the process can never reach its end (N42). *Alternative:* N42 is accepted because its `once` always fails.
- No check for deadlock.

## Negation, aggregates, whole relations

- **A12.** `count` gives an `int`; `sum` needs `int` or `rat` (N50); `min` and `max` any name-free type. With several variables the value is the first; a destination that fits only the last is let through.
- **A13, sure.** No recursion through `not` or an aggregate, whether or not the predicate is asked (N45, N46).
- **A14, likely.** `tabled all` and `@gpu all` take the same predicates; the controls of N18 and N52 make no sense otherwise. *Alternative, and the literal reading of TASK.md:* only `@gpu all` is restricted.
- **A15, open.** Suited is a predicate that can be computed as a whole relation, with all that it calls:
  - name-free parameters;
  - of the built-ins only `ord::*`, `member`, and `int::*`, `rat::*`; not `set::*`, `string::*` (N55 rejected);
  - in a clause that calls its own recursion no arithmetic and no building of terms (N52 rejected). Arithmetic elsewhere is fine (N18 and N53 accepted: they have the same form, so they must share their verdict);
  - its clauses bind their variables even if the inputs are not given, apart from inputs that are sets, which are relations as values (N54). So `path(+, -)` over a table is suited, and `fib(+, -)` is not. *Alternatives:* any input but a set is rejected, or inputs are no matter.
  - Compound answers such as a whole `pair` are allowed (N55-both). *Alternative:* columns must be written out.

## Other

- A file that is no program, or cannot be read, is rejected.
- The cases I am least sure of: N55-both, N55, N67, N25, N42, N18.
- `own_tests.py` holds the programs of my own, with the verdicts that follow from the above, and random changes of the cases, which only show that the checker always answers.
