# First steps, part 3: knowledge

[Part 1](first-steps.md) · [part 2](first-steps-tasks.md) · part 3 · [part 4](first-steps-systems.md)

The ferries stood in the program so far. Now they come from files, some of them are cancelled
today, and the questions change: not "how do I get there" but "what is cut off, how many
ports are left, and why". This part is about rules over many facts. It has little to do with
tasks, and at its end the two come together.

## Facts in files

A timetable belongs to someone else, and a new port should not change the program. Save these
two files, with a tab between the columns:

```text ports.tsv
alva
brim
cray
dunn
eday
fara
```

```text ferries.tsv
# from	to	minutes
alva	brim	40
alva	dunn	90
brim	cray	110
dunn	cray	35
cray	eday	60
eday	alva	120
fara	cray	45
```

and this program as `reach.kl1`:

```kl1 reach.kl1
% events: from_alva!{"alva","brim","cray","dunn","eday"} ✓

:- table ferry(-string, -string, -int) from "ferries.tsv".
:- ext from_alva : ch(set(string)).

% There is a way from X to Y: one ferry, or a way to some port and a ferry from there.
:- pred reach(-string, -string).
reach(X, Y) :- ferry(X, Y, _).
reach(X, Z) :- reach(X, Y), ferry(Y, Z, _).

main :- S = tabled all(Y : reach("alva", Y)), from_alva ! S.
```

```console
$ streamlog run reach.kl1
from_alva!{"alva","brim","cray","dunn","eday"}
```

The file is read when the program is loaded, by every command, and its rows are the rows of
the table. The ports are strings now, since the program does not know them. What does not fit
the declaration is reported at its place in the file:

```text late-ferry.tsv
alva	brim	forty
```

```kl1 late.kl1
% expect-error: is not an integer

:- table ferry(-string, -string, -int) from "late-ferry.tsv".
main :- true.
```

```console
$ streamlog check late.kl1
late-ferry.tsv:1:11: `forty` is not an integer: a cell of an `int` column is a numeral, or a decimal whose value is whole (`12.0`)
  1 | alva	brim	forty
    |     	    	^
```

**A form that ends.** The ferries go round, and the rule has no list of ports it has been to.
By the search of part 1 this would never end. `tabled all` takes another way to the same set.
It starts from the facts instead of the question: every ferry is a way, by the first clause.
Then it puts the second clause to all the ways it has, and gets longer ones, again and again,
until a round brings nothing new. There are only so many pairs of ports, so that point comes.

Two conditions belong to it. All parameters are outputs, since the whole relation is computed
and the question then picks its rows; and the rules make no new values as they go round. The
minutes of `trip` in part 1 would be such values: each time round makes a longer trip, and
the end would never come. The checker refuses `tabled all` for such a rule and says why. So
`all` and `tabled all` are two tools. Which one is used stands in the program, and StreamLog
never changes from one to the other by itself.

`streamlog query` always searches, as `once` and `all` do. Ask it `reach("alva", Y)` and it
gives the same ports again and again, so tell it how many answers you want:

```console
$ streamlog query reach.kl1 'reach("alva", Y)' --answers 6
Y = "brim"
Y = "dunn"
Y = "cray"
Y = "cray"
Y = "eday"
Y = "eday"
```

## Why is that so?

When an answer comes out of facts and rules, you can ask for its reasons:

```console
$ streamlog explain reach.kl1 'reach("alva", "eday")'
reach("alva", "eday")                clause 2 of reach, reach.kl1:9
├─ reach("alva", "cray")             clause 2 of reach, reach.kl1:9
│  ├─ reach("alva", "brim")          clause 1 of reach, reach.kl1:8
│  │  └─ ferry("alva", "brim", 40)   table ferry, ferries.tsv:2
│  └─ ferry("brim", "cray", 110)     table ferry, ferries.tsv:4
└─ ferry("cray", "eday", 60)         table ferry, ferries.tsv:6
```

Every line is something that holds, and the lines below it are what it rests on, down to a row
of a file with its line number. Of all the reasons it is a shortest one. When a table is
wrong, this leads to the wrong row. If there is no answer, it says so:

```console
$ streamlog explain reach.kl1 'reach("alva", "fara")'
no
streamlog: reach("alva", "fara") matches no row of reach
```

## What is not so, and how many

Today a ferry is cancelled:

```text cancelled.tsv
# from	to
dunn	cray
```

Which ports have no way to `alva` today? How many ports can one get to from each? The first
question is about something that is *not* there, the second counts:

```kl1 today.kl1
% events: stranded!{"dunn"} onward!{pair("alva",5),pair("brim",5),pair("cray",5),pair("dunn",0),pair("eday",5),pair("fara",5)} ✓

:- table port(-string) from "ports.tsv".
:- table ferry(-string, -string, -int) from "ferries.tsv".
:- table cancelled(-string, -string) from "cancelled.tsv".
:- ext stranded : ch(set(string)), onward : ch(set(pair(string, int))).

% The ferries that sail today.
:- pred sails(-string, -string).
sails(X, Y) :- ferry(X, Y, _), not cancelled(X, Y).

:- pred reach(-string, -string).
reach(X, Y) :- sails(X, Y).
reach(X, Z) :- reach(X, Y), sails(Y, Z).

% A port from which there is no way to alva.
:- pred cut_off(-string).
cut_off(X) :- port(X), X \== "alva", not reach(X, "alva").

% How many ports one can get to from X.
:- pred ports_from(-string, -int).
ports_from(X, N) :- port(X), N = count{Y | reach(X, Y)}.

main :-
    S = tabled all(X : cut_off(X)), stranded ! S,
    T = tabled all(pair(X, N) : ports_from(X, N)), onward ! T.
```

```console
$ streamlog run today.kl1
stranded!{"dunn"}
onward!{pair("alva",5),pair("brim",5),pair("cray",5),pair("dunn",0),pair("eday",5),pair("fara",5)}
```

(From `alva` one can get to five ports, `alva` included: the ferries go round.)

`not cancelled(X, Y)` holds when `cancelled(X, Y)` has no answer. It cannot find anything: it
is a yes or a no about values that are there already. That is why `port(X)` comes first in
`cut_off`; it says which ports are meant. For the same reason `not ferry(X, _, _)`, "no
ferry leaves `X`", is refused: `_` is a value to be found. Give "some ferry leaves `X`" a name,
as a predicate of its own, and negate that.

`N = count{Y | reach(X, Y)}` counts the `Y`, for the `X` that is there. There are also `sum`,
`min` and `max`. `port(X)` gives every port a row, `dunn` included, whose count is 0.

Both need the *whole* relation that they ask about before they can say "no" or "that many".
So a predicate must not depend on its own negation or its own count, and the checker sees to
it. The explanation shows both, a missing row and a count:

```console
$ streamlog explain today.kl1 'cut_off("dunn")'
cut_off("dunn")              clause 1 of cut_off, today.kl1:18
├─ port("dunn")              table port, ports.tsv:4
├─ ord::ne("dunn", "alva")   built-in
└─ ¬reach("dunn", "alva")    no row of reach
$ streamlog explain today.kl1 'ports_from("dunn", N)'
N = 0
ports_from("dunn", 0)                clause 1 of ports_from, today.kl1:22
├─ port("dunn")                      table port, ports.tsv:4
└─ count{Y | reach("dunn", Y)} = 0   aggregate over 0 rows of reach
```

A set of rows can go to a file instead of the screen, in the form in which a table reads it:

```console
$ streamlog run today.kl1 --write onward=onward.tsv
stranded!{"dunn"}
```

## Facts that change

A table is fixed for the whole run. But ferries are cancelled at noon. In StreamLog there is
no store of facts that everyone changes; part 2 has the pattern already. What changes belongs
to a task, as the free seats did, and here it is a **set** of cancelled ferries. The rules get
that set as an argument. Save the rules as `sailing.kl1`; part 4 uses them again:

```kl1 sailing.kl1
:- table port(-string) from "ports.tsv".
:- table ferry(-string, -string, -int) from "ferries.tsv".

% The ferries that sail when those in Off are cancelled.
:- pred sails(+set(pair(string, string)), -string, -string).
sails(Off, X, Y) :- ferry(X, Y, _), not member(pair(X, Y), Off).

:- pred reach(+set(pair(string, string)), -string, -string).
reach(Off, X, Y) :- sails(Off, X, Y).
reach(Off, X, Z) :- reach(Off, X, Y), sails(Off, Y, Z).
```

`member` asks whether something is in a set. An input that is a set of rows, like `Off`, is
the one kind of input that `tabled all` allows. Save the program as `service.kl1`:

```kl1 service.kl1
% input: ask?ports("dunn")
% input: ask?cancel("dunn","cray")
% input: ask?ports("dunn")
% input: ask?restore("dunn","cray")
% input: ask?ports("dunn")
% input: ask?stop
% events: ask?ports("dunn") reached!{"alva","brim","cray","dunn","eday"} ask?cancel("dunn","cray") ask?ports("dunn") reached!{} ask?restore("dunn","cray") ask?ports("dunn") reached!{"alva","brim","cray","dunn","eday"} ask?stop ✓

:- include("sailing.kl1").
:- data request = cancel(string, string) | restore(string, string) | ports(string) | stop.
:- ext ask : ch(request), reached : ch(set(string)).

% Off holds the cancelled ferries.
:- proc service(+set(pair(string, string))).
service(Off) :- ask ? R, serve(R, Off).

:- proc serve(+request, +set(pair(string, string))).
serve(cancel(X, Y), Off) :- once set::insert(pair(X, Y), Off, New), service(New).
serve(restore(X, Y), Off) :-
    once set::insert(pair(X, Y), {}, One), once set::diff(Off, One, New), service(New).
serve(ports(X), Off) :- S = tabled all(Y : reach(Off, X, Y)), reached ! S, service(Off).
serve(stop, _).

main :- service({}).
```

```console
$ printf 'ask?cancel("dunn","cray")\nask?ports("dunn")\nask?ports("brim")\nask?stop\n' | streamlog run service.kl1
reached!{}
reached!{"alva","brim","cray","dunn","eday"}
```

`set::insert` does not change a set. It has a new one as its answer, and the service goes on
with that. So whoever was given the old set still has it, unchanged. In part 4 many callers
will ask at the same time, each about the set it was given, while the harbour cancels ferries.

## Many questions, and other devices

There is a third form, `@gpu all`. It has the same conditions and the same answer as `tabled
all`, always; the difference is where the work is done. When several tasks ask at the same
time, their questions are collected into a **batch** and evaluated together, on the device
that the command names. Write `@gpu` for `tabled` in `service.kl1`, and the program shows the
same as before, with any of these:

```text
streamlog devices                            the devices, and which of them this machine has
streamlog run service.kl1 --device cores     on all cores of the processor
streamlog run service.kl1 --device metal     on the GPU of a Mac; cuda, opencl for others
streamlog run service.kl1 --batches          says at the end which batches there were
```

Without `--device` the batches are evaluated on `cpu`, a plain device that is there on every
machine. A GPU is not faster by being one. On the Mac on which StreamLog is developed, the
cores beat it for the ways through a random graph at every size measured, and it beat them
for large relations that are dense; on two other machines an NVIDIA card was the fastest for
the random graph from about five million rows on ([Speed](../../README.md#speed)). Our seven ferries need neither. Write `@gpu
all` where many tasks ask or relations are large, and measure on your own machine. `streamlog plan
today.kl1 'reach(X, Y)'` shows how a relation was computed, round by round.

## Read on: the knowledge of 0.3

The programs of [`examples/knowledge/`](../../examples/README.md#knowledge-rules-over-data-in-files)
read their tables from files in `data/`. Start with
[`authorization.kl1`](../../examples/knowledge/authorization.kl1): who may read what.

```console
$ streamlog run examples/knowledge/authorization.kl1
may!{"docs","report.pdf"}
may!{"docs","plan.txt","report.pdf","shared"}
may!{"lobby.txt"}
counts!{pair("ann",3),pair("bob",2),pair("cid",6),pair("eve",1)}
```

- `in_group` and `within` are `reach` twice: groups within groups, and folders within folders.
- `granted` joins them: a member of a group may do what the group was granted, on the thing
  itself or on a folder around it.
- `allowed` is `granted` and `not denied`, as `sails` is `ferry` and `not cancelled`. That the
  exception wins over the rule is this one line.
- `reads` counts, for every user. `main` starts three tasks, each with a question of its own,
  and their `@gpu all` meet in batches.

Ask it why, and why not:

```console
$ streamlog explain examples/knowledge/authorization.kl1 'allowed("eve", "read", R)'
R = "lobby.txt"
allowed("eve", "read", "lobby.txt")          clause 1 of allowed, examples/knowledge/authorization.kl1:44
├─ granted("eve", "read", "lobby.txt")       clause 1 of granted, examples/knowledge/authorization.kl1:35
│  ├─ in_group("eve", "guests")              clause 1 of in_group, examples/knowledge/authorization.kl1:25
│  │  └─ belongs("eve", "guests")            table belongs, examples/knowledge/data/auth-members.tsv:6
│  └─ grant("guests", "read", "lobby.txt")   table grant, examples/knowledge/data/auth-grants.tsv:5
└─ ¬denied("eve", "read", "lobby.txt")       no row of denied
$ streamlog explain examples/knowledge/authorization.kl1 'denied("bob", "read", "plan.txt")'
denied("bob", "read", "plan.txt")    clause 1 of denied, examples/knowledge/authorization.kl1:40
└─ deny("bob", "read", "plan.txt")   table deny, examples/knowledge/data/auth-denies.tsv:2
```

[`vulnerable.kl1`](../../examples/knowledge/vulnerable.kl1) finds the products that a faulty
package reaches, however deep in their dependencies. [`chart.kl1`](../../examples/knowledge/chart.kl1)
parses a sentence, and the explanation of an answer is its parse tree.
[`authz-service.kl1`](../../examples/knowledge/authz-service.kl1) is `authorization.kl1` with
members who join and leave: our `service.kl1` with better rules. The larger
[public data sets](../../public-data/README.md) run with the same kind of program.

**Things to try.** Let `today.kl1` also say which ports nobody can get to from `alva`. Put a row
with a misspelt port into `ferries.tsv`, and write a predicate that finds such rows with the
help of `ports.tsv`. Let `service.kl1` answer which ports are cut off now.

Next: [part 4, systems](first-steps-systems.md).
