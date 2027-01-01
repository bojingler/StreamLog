# First steps

These pages lead from a first line of StreamLog to a server that several callers use at the
same time. They are for programmers who know no logic programming and no StreamLog. You
write a few programs and run them, and the programs grow: first a network of ferries that
answers questions, then a desk that sells seats, then rules over timetables in files, and at
the end a harbour that answers on the network.

| Part | What you build | Whose programs you can read afterwards |
| --- | --- | --- |
| 1. This page | A network of ferries, and a program that finds the quickest way | 0.2, searches: the queens, the zebra |
| 2. [Tasks](first-steps-tasks.md) | A desk that several clients ask at once, and a mistake that shows once in a while | 0.2, tasks: the bank, the sieve |
| 3. [Knowledge](first-steps-knowledge.md) | Rules over files: what is cut off today, how many, and why | 0.3: authorization, vulnerable packages |
| 4. [Systems](first-steps-systems.md) | Streams that end, failures that stay where they happen, time limits, files, TCP | 0.4: the hub, the workflow, the key-value server |

Each part needs those before it. If you know Prolog, KL1, Datalog or an actor language, the
[other guides](README.md) are shorter for you.

## Before you start

You need the command `streamlog`. Take the package for your system from the
[releases](https://github.com/bojingler/StreamLog/releases), or let Cargo build it, which needs
Rust 1.85 or later and nothing else:

```text
cargo install streamlog --version 1.0.0-beta.29
```

`streamlog --version` says what you have; these pages show what version 1.0.0-beta.29 prints, and
earlier ones print some values otherwise. To look before you install anything, open the
[page in the browser](https://bojingler.github.io/StreamLog/): it checks and runs the
programs of parts 1 and 2 that stand in one file, but answers no `query`.

Make an empty directory and save the programs in it under the names given; every command
below is run there, in a shell such as bash or zsh. A line that starts with `$` is what you
type, and the lines after it are what the command prints. The tests of this repository save
the same files and run the same commands in the same order, and compare what comes.

## A first program

Save this as `hello.kl1`:

```kl1 hello.kl1
% One message to the outside.
:- ext out : ch(string).
main :- out ! "hello".
```

```console
$ streamlog run hello.kl1
out!"hello"
```

A program is a list of items, and each ends with a full stop. `:- ext out : ch(string).`
declares a **channel** to the outside (*ext*ernal) that carries strings. `main` is where the
program begins, and `out ! "hello"` sends a message. The command prints every message that
leaves the program as a line: the channel, `!`, and the value. `%` starts a comment.

Everything in a program has a type, and the checker looks at the whole program before
anything runs. You can ask for the check alone, which is the quickest way to find a mistake
while you write:

```console
$ streamlog check hello.kl1
hello.kl1: well-formed and well-typed
```

**Two ways of writing.** StreamLog has two syntaxes for one language. These pages use the one
that looks like KL1, the language of Japan's Fifth Generation project from which StreamLog
descends; its files end in `.kl1`. The other, in files that end in `.sl`, is the notation of
the [specification](../../spec/foundation_specification.md). Both are read into the same
program, and `streamlog fmt` turns one into the other:

```console
$ streamlog fmt hello.kl1 --formal
% One message to the outside.
ext out : ch(string)
main = out⟨"hello"⟩ . 0
```

You need the second one only to read the specification, and now and then a message of the
checker that quotes it.

## Facts, and questions about them

In most languages you write down how to find something. Here you write down what is the case,
and then ask. This is a network of ferries between six ports. Save it as `ferries.kl1`:

```kl1 ferries.kl1
:- data port = alva | brim | cray | dunn | eday | fara.

% From, to, and the minutes it takes.
:- table ferry(-port, -port, -int) = {
    (alva, brim, 40), (alva, dunn, 90), (brim, cray, 110), (dunn, cray, 35), (cray, eday, 60)}.

main :- true.
```

`data` declares a type by listing its values, and `table` a set of facts, one per row: a
ferry goes from `alva` to `brim` in 40 minutes. (The `-` before each type has its explanation
further down.) A program has to have a `main`, and this one does nothing.

`streamlog query` asks a program a question:

```console
$ streamlog query ferries.kl1 'ferry(alva, To, Minutes)'
To = brim, Minutes = 40
To = dunn, Minutes = 90
```

A question looks like a row with holes in it. A name that starts with a capital letter is
such a hole, a **variable**; every other name is a value. The answers are all the ways to
fill the holes so that the row is a fact. Any place may be the hole, so one table answers
many questions. `_` is a hole whose value you do not want to see:

```console
$ streamlog query ferries.kl1 'ferry(From, cray, _)'
From = brim
From = dunn
$ streamlog query ferries.kl1 'ferry(alva, cray, _)'
no
```

A comma means *and*, and a variable that stands in two places has the same value in both. So
this asks for the ports where one can change on the way from `alva` to `cray`:

```console
$ streamlog query ferries.kl1 'ferry(alva, Via, First), ferry(Via, cray, Second)'
Via = brim, First = 40, Second = 110
Via = dunn, First = 90, Second = 35
```

Since the ports are a type, a misspelt one is an error and not an empty answer:

```console
$ streamlog query ferries.kl1 'ferry(alva, crya, _)'
<query>:1:13: unknown identifier `crya`
  1 | ferry(alva, crya, _)
    |             ^
```

## A rule

The table knows single ferries. A trip may take several, one after another, and we would
rather not write down every trip there is. A **rule** says what a trip is. Save this as
`trips.kl1`:

```kl1 trips.kl1
:- data port = alva | brim | cray | dunn | eday | fara.

:- table ferry(-port, -port, -int) = {
    (alva, brim, 40), (alva, dunn, 90), (brim, cray, 110), (dunn, cray, 35), (cray, eday, 60)}.

% A trip and its minutes: one ferry, or a ferry and a trip from where it lands.
:- pred trip(+port, -port, -int).
trip(From, To, M) :- ferry(From, To, M).
trip(From, To, M) :- ferry(From, Via, M1), trip(Via, To, M2), M = M1 + M2.

main :- true.
```

`pred` declares a **predicate**, something that holds of some values and not of others, as a
table does, but by rules. Each rule is a **clause**. Read `:-` as *if*: there is a trip from
`From` to `To` in `M` minutes if there is a ferry that does it; and also if there is a ferry
to some `Via`, a trip from there, and `M` is the sum. The second clause uses `trip` itself;
this recursion is how StreamLog says "any number of times".

```console
$ streamlog query trips.kl1 'trip(alva, To, M)'
To = brim, M = 40
To = dunn, M = 90
To = cray, M = 150
To = eday, M = 210
To = cray, M = 125
To = eday, M = 185
$ streamlog query trips.kl1 'trip(alva, eday, M)'
M = 210
M = 185
```

**How the answers are found.** The clauses are tried in the order in which they stand, and
the conditions of a clause from left to right. When a condition holds in several ways, the
first is taken, and the others are kept for later; when one does not hold, the search goes
back to the last choice that is left and takes the next. So the first two answers come from
the first clause. The next two begin with the ferry to `brim`, and the last two with the
ferry to `dunn`. This is called depth-first search with backtracking, and you will rely on
its order less often than you expect.

**Given and found.** The signs in `trip(+port, -port, -int)` are the **modes**. `+` is an
input: whoever asks gives it. `-` is an output: the predicate finds it. An output may still
be given, as `eday` was above, and then only the answers that agree with it remain. An input
must be given:

```console
$ streamlog query trips.kl1 'trip(From, eday, M)'
<query>:1:1: clause 1 of query: the input argument `From` of `trip` is not known to be ground (query)
  1 | trip(From, eday, M)
    | ^
```

What do you get for this rule? When `M = M1 + M2` is computed, both numbers are there, and a
message that is sent has no holes in it. The checker shows this before the program runs, for
every way it could run. The price is that a predicate has the direction it declares. Here
nothing speaks for a direction: change `+port` into `-port`, and the question has its answers.

## A program that asks

`query` is for you at the keyboard. A program has to ask by itself and do something with the
answer. Save this as `asking.kl1`:

```kl1 asking.kl1
:- data port = alva | brim | cray | dunn | eday | fara.
:- ext first : ch(int), times : ch(set(int)), shortest : ch(int), says : ch(string).

:- table ferry(-port, -port, -int) = {
    (alva, brim, 40), (alva, dunn, 90), (brim, cray, 110), (dunn, cray, 35), (cray, eday, 60)}.

:- pred trip(+port, -port, -int).
trip(From, To, M) :- ferry(From, To, M).
trip(From, To, M) :- ferry(From, Via, M1), trip(Via, To, M2), M = M1 + M2.

main :-
    once trip(alva, eday, M), first ! M,
    S = all(N : trip(alva, eday, N)), times ! S,
    once set::min(S, Best), shortest ! Best,
    if trip(alva, fara, _) then says ! "to fara: yes" else says ! "to fara: no".
```

```console
$ streamlog run asking.kl1
first!210
times!{185,210}
shortest!185
says!"to fara: no"
```

StreamLog keeps two worlds apart. A predicate is **pure**: it only says what holds, so a
search may try it, go back and try again. `main` is a **process**: it acts, and a message
that has been sent cannot be taken back. A process therefore asks a predicate in one of
three ways, and each has finished its search before the process goes on:

- `once` takes the first answer, in the order of the search. That is not the best one: here
  it is the slow way over `brim`. If there is no answer, the process fails; part 2 shows
  what happens then.
- `S = all(N : trip(alva, eday, N))` collects every answer: "all `N` such that". The result
  is a **set**. It has no duplicates, and it is always printed in the same order, whatever
  the order in which the answers were found.
- `if … then … else …` asks whether there is an answer. What the first answer found is known
  after `then`.

`set::min` is one of the predicates that are [built in](../reference/standard-library.md#built-ins), and is
asked like any other. The part before `::` only groups names. If you forget the `once`, the
checker tells you: *`trip` is a pure predicate; effectful code reaches it only through
`once`, `if` or an `all` form*.

## A way back, and lists

Now let a ferry go from `eday` back to `alva`. Save `trips.kl1` once more, with one row more:

```kl1 trips.kl1
:- data port = alva | brim | cray | dunn | eday | fara.

:- table ferry(-port, -port, -int) = {
    (alva, brim, 40), (alva, dunn, 90), (brim, cray, 110), (dunn, cray, 35), (cray, eday, 60),
    (eday, alva, 120)}.

:- pred trip(+port, -port, -int).
trip(From, To, M) :- ferry(From, To, M).
trip(From, To, M) :- ferry(From, Via, M1), trip(Via, To, M2), M = M1 + M2.

main :- true.
```

With that, a trip can go round and round, and the search follows it. Tell `query`
how many answers you want, or it goes on for ever:

```console
$ streamlog query trips.kl1 'trip(alva, eday, M)' --answers 4
M = 210
M = 540
M = 870
M = 1200
```

Each answer has gone round once more, always over `brim`, and the quicker way over `dunn`
never gets its turn. `all` would not come back at all. StreamLog does not guess that you did
not mean it. (Part 3 has a form that always ends, for rules that compute nothing.) A sensible
trip calls at no port twice, so the rule has to know where it has been.

For this we need lists. `[]` is the empty list, `[alva, brim]` one with two elements, and
`[P | Rest]` is a list with the first element `P` and `Rest` after it. Save this as
`network.kl1`. It has no `main`, since other programs will include it:

```kl1 network.kl1
:- data port = alva | brim | cray | dunn | eday | fara.

:- table ferry(-port, -port, -int) = {
    (alva, brim, 40), (alva, dunn, 90), (brim, cray, 110), (dunn, cray, 35), (cray, eday, 60),
    (eday, alva, 120)}.

% The port P is not in the list.
:- pred absent(+port, +list(port)).
absent(_, []).
absent(P, [Q | Rest]) :- P \== Q, absent(P, Rest).

% The ways from a port to another that call at no port twice: the minutes, and the ports in
% their order. Seen holds the ports called at so far.
:- pred way(+port, +port, +list(port), -int, -list(port)).
way(To, To, _, 0, [To]).
way(From, To, Seen, M, [From | Rest]) :-
    From \== To, ferry(From, Via, M1), absent(Via, Seen),
    way(Via, To, [Via | Seen], M2, Rest), M = M1 + M2.
```

`absent` shows how one goes through a list. The head of a clause can take an argument apart,
and there is a clause for each form that a list can have. Every port is absent from the empty
list, so the first clause has no condition. In the second, `P` differs from the first element
and is absent from the rest. `\==` and `==` compare two values that are known;
`=` makes two sides equal and may fill a variable doing so.

`way` has a clause for having arrived, where `To` stands twice in the head and so must be
the same port, and one for taking another ferry. The list of ports is put together from the
back: the way from `Via` comes first, and `From` is put before it.

```console
$ streamlog query network.kl1 'way(alva, eday, [alva], M, Ports)'
M = 210, Ports = cons(alva,cons(brim,cons(cray,cons(eday,nil))))
M = 185, Ports = cons(alva,cons(dunn,cons(cray,cons(eday,nil))))
```

A list is printed as `cons(first,rest)`, with `nil` for the empty one. This is its written
form in all output, and `[alva, brim]` is a shorter notation for writing it. Both can be read.

## Questions from outside

So far the questions stand in the program. This one takes them from standard input and
answers with the quickest way. Save it as `routes.kl1`:

```kl1 routes.kl1
% input: ask?trip(alva,eday)
% input: ask?trip(alva,fara)
% events: ask?trip(alva,eday) best!route(185,cons(alva,cons(dunn,cons(cray,cons(eday,nil))))) ask?trip(alva,fara) best!no_route

:- include("network.kl1").
:- data question = trip(port, port).
:- data answer = route(int, list(port)) | no_route.
:- ext ask : ch(question), best : ch(answer).

% N counts the questions.
:- proc serve(+int).
serve(N) :- ask ? Q, reply(Q), serve(N + 1).

:- proc reply(+question).
reply(trip(From, To)) :-
    S = all(route(M, Ports) : way(From, To, [From], M, Ports)),
    if set::min(S, Best) then best ! Best else best ! no_route.

main :- serve(1).
```

```console
$ printf 'ask?trip(alva,eday)\nask?trip(alva,fara)\n' | streamlog run routes.kl1
best!route(185,cons(alva,cons(dunn,cons(cray,cons(eday,nil)))))
best!no_route
streamlog: terminated at the end of input; the run was waiting for input on ask (the state was quiescent); no error was shown (no `err` label); 1 task remained
```

- The values of a `data` type may have parts. `route(185, [alva, dunn, cray, eday])` is one
  value, and `no_route` another of the same type. Such names have one meaning in a program,
  so the predicate could not be called `route` too.
- `proc` declares a **procedure**, a piece of a process with a name. It acts, so it may send
  and receive. `ask ? Q` receives: it waits until a message comes.
- `serve` calls itself at its end, and this is how a process goes on for ever: there is no
  loop statement. What it has to remember goes into its arguments. A procedure has at least
  one, so this one counts the questions, although nobody asks for the number yet.
- `all` collects a `route` for every way. Values are compared part by part, the minutes
  first, so the least `route` is the quickest. Since `set::min` has no answer for an empty
  set, the `if` finds out that there is no way at all.

An input is a line `channel?value`, and it is read when the program waits for it. When the
input ended here, the program was waiting for the next question, and the last line says so.
That is no error, but it is not an end of the program's own either, and the exit status of
the command tells them apart: 0 for a run that came to its end, 4 for one that was still
waiting. A line that does not fit is reported and skipped:

```console
$ printf 'ask?trip(alva,glas)\nask?trip(eday,brim)\n' | streamlog run routes.kl1
streamlog: input `ask?trip(alva,glas)` ignored: 1:15: `glas` is not a constant of the program
best!route(160,cons(eday,cons(alva,cons(brim,nil))))
streamlog: terminated at the end of input; the run was waiting for input on ask (the state was quiescent); no error was shown (no `err` label); 1 task remained
```

## Tests

The first three lines of `routes.kl1` are a test. `% input:` is a line of input, and
`% events:` says what a run has to show, inputs and outputs in their order:

```console
$ streamlog test routes.kl1
ok   routes.kl1 (16 runs; every run explored, 557 states)
1 of 1 files passed
```

To the program they are comments. `streamlog test` ran it sixteen times, on two machines. The
**parallel runtime** is what `streamlog run` uses. The **reference machine** carries out the
rules of the specification one by one and checks its own state after every step. It is slow
and there to be right; `streamlog ref run` starts it. Then the reference machine went through
every order in which the steps of this program can happen, 557 states in all. If a run shows
something else, the test says `FAIL` with both lines. You get the text for the line from a run with `--trace`, which
also prints the inputs, the failures and how the run ended:

```console
$ streamlog run asking.kl1 --trace
first!210
times!{185,210}
shortest!185
says!"to fara: no"
✓
```

The `✓` says that the program came to its end. The test of `routes.kl1` has none, since that
run was waiting. Read a line before you make it a test: one that repeats whatever was printed
shows nothing.

## Read on: the searches of 0.2

You can now read a good part of [`examples/`](../../examples/README.md), the programs of
release 0.2. [`queens.kl1`](../../examples/queens.kl1) places N queens on a board so that
none attacks another:

```console
$ printf 'size 6\nsize 8\n' | streamlog run examples/queens.kl1
solutions!4
solutions!92
streamlog: terminated at the end of input; the run was waiting for input on size (the state was quiescent); no error was shown (no `err` label); 1 task remained
```

(In a clone of the repository, from its top directory; `size 8` is a shorter way to write
`size?8`.) You have met its parts:

- `between(L, H, X)` has each number from `L` to `H` as an answer. It is the table of this
  program, written as a rule because the size of the board is not known before.
- `safe` is `absent` with one more argument: a queen differs from every queen of the list by
  row, and by diagonal, for which it has to know how many columns lie between them.
- `place` is `way`. It takes a row from `between`, asks whether it is `safe`, and goes on with
  a longer list. When no row is safe, the search goes back to the queen before. No line of
  the program says so.
- `serve` answers one size after another, with `all` and `set::card`, which counts a set.

Then take [`money.kl1`](../../examples/money.kl1) (SEND + MORE = MONEY),
[`zebra.kl1`](../../examples/zebra.kl1), a puzzle that is nearly only its conditions,
[`derivative.kl1`](../../examples/derivative.kl1), where a `data` type holds formulas, and
[`sudoku.kl1`](../../examples/sudoku.kl1).

**Things to try.** Let `routes.kl1` answer with the way that has the fewest ferries. Let a
question name a port that must be on the way. Put a second ferry from `alva` to `brim` into
the table, with other minutes, and see what each program makes of it.

**Stuck, or something here is wrong?** [Ask](https://github.com/bojingler/StreamLog/discussions/categories/q-a), or
[report it](https://github.com/bojingler/StreamLog/issues/new/choose). A place that you had to read twice is worth a line too.

Next: [part 2, tasks](first-steps-tasks.md).
