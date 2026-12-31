# Built-ins and the standard library

What a program can call without writing it: the built-in predicates, which the specification defines (§1.8), and the modules of the library, which are written in StreamLog and included by name.

## Built-ins

The built-ins are the table of §1.8 of the specification, which gives each one's signature,
its answers and its conditions; the specification is the reference. In short:

| Built-in | Signature | Holds when |
| --- | --- | --- |
| `member(x, s)` | `−⋄α × +set(⋄α)` | `x` is an element of `s`; one answer per element, in the order `≺` |
| `int::add(a, b, c)`, `int::sub`, `int::mul` | `+int × +int × −int` | `c` is `a + b`, `a − b`, `a · b` |
| `int::div(a, b, q)`, `int::mod(a, b, r)` | `+int × +int × −int` | `b ≠ 0` and `q`, `r` are the quotient and remainder of floored division (`int::div(-7, 2, q)` gives `-4`, `int::mod(-7, 2, r)` gives `1`) |
| `rat::add(p, q, r)`, `rat::sub`, `rat::mul` | `+rat × +rat × −rat` | `r` is `p + q`, `p − q`, `p · q`, exactly |
| `rat::div(p, q, r)` | `+rat × +rat × −rat` | `q ≠ 0` and `r` is `p / q` |
| `rat::make(n, d, q)` | `+int × +int × −rat` | `d ≠ 0` and `q` is `n / d` (`rat::make(2, 4, q)` gives `1/2`; a negative `d` is allowed) |
| `rat::num(q, n)`, `rat::den(q, d)` | `+rat × −int` | `n / d` is `q` in lowest terms with `d > 0` (`rat::num(-1/2, n)` gives `-1`) |
| `rat::of_int(n, q)` | `+int × −rat` | `q` is `n` |
| `rat::floor(q, n)` | `+rat × −int` | `n` is the greatest integer `≤ q` (`rat::floor(-7/2, n)` gives `-4`) |
| `ord::lt(a, b)`, `ord::le`, `ord::eq`, `ord::ne` | `+⋄α × +⋄α` | `a ≺ b`, `a ⪯ b`, `a = b`, `a ≠ b` in the canonical order (§1.2): numeric on `int` and `rat`, by scalar values on `string` |
| `string::length(s, n)` | `+string × −int` | `n` is the number of Unicode scalar values of `s` |
| `string::concat(s, t, u)` | `+string × +string × −string` | `u` is `s` followed by `t` |
| `string::slice(s, i, n, t)` | `+string × +int × +int × −string` | `t` is the `n` scalar values of `s` from position `i` on, counted from 0, and they exist |
| `string::code(s, i, n)` | `+string × +int × −int` | `n` is the number of the scalar value at position `i` of `s`, counted from 0, and there is one; `textkit::codes` gives the numbers of a whole text |
| `string::of_code(n, s)` | `+int × −string` | `s` is the one scalar value whose number is `n`, and there is one |
| `string::of_int(n, s)`, `string::to_int(s, n)` | `+int × −string`, `+string × −int` | `s` is a decimal numeral of `n`: `of_int` writes the shortest one; `to_int` accepts an optional `-` and digits, leading zeros and `-0` included |
| `set::insert(x, s, t)` | `+⋄α × +set(⋄α) × −set(⋄α)` | `t` is `s` with `x` |
| `set::union(s, t, u)`, `set::inter`, `set::diff` | `+set(⋄α) × +set(⋄α) × −set(⋄α)` | `u` is `s ∪ t`, `s ∩ t`, `s ∖ t` |
| `set::card(s, n)` | `+set(⋄α) × −int` | `n` is the number of elements of `s` |
| `set::min(s, x)`, `set::max(s, x)` | `+set(⋄α) × −⋄α` | `s` is not empty and `x` is its least or greatest element |
| `set::to_list(s, l)` | `+set(⋄α) × −list(⋄α)` | `l` is the elements of `s` in the order `≺`; a fold over a set is written over `l` |

`⋄α` stands for any name-free type: one without channels, futures and unrestricted type
parameters in it. A call with no answer, such as
`int::div(1, 0, q)`, `string::code("ab", 2, n)` or `set::min({}, x)`, fails its branch of the
search, like a query that matches no clause; it is not an error (§3.4). A process meets
it as a failed `once` or the `else` of an `if`. A built-in with no `−` argument (the
`ord::` ones) is a **test**: it binds nothing and only keeps or drops its branch. Tests may
be used everywhere in the clauses of a predicate that `tabled all` or `@gpu all` evaluates; those that compute a value between base types only
outside recursion (§3.6).

Arithmetic never wraps around. A result that does not fit in the memory the run may use,
a huge integer or string, ends the run with a resource stop (status 5, `--max-memory`),
never with a wrong value.

A set value never changes. `streamlog run` makes the new set of `set::insert`, `set::union` and `set::diff` out of the old one all the same if nothing in the program reads
that again: neither the clause or the procedure, nor what a search comes back to, another task, a message or a kept relation. So a set that is built one element after the other
costs a search for the place and a move for each. If the old set is read again, the two share what they have in common: a set of up to 512 elements is copied, once; a larger one is cut into pieces of
some hundred elements at its first change, and from then on a change copies one of them. So it is, too, where a procedure passes its set to a predicate of the program that changes it, instead of asking the built-in itself.

## The standard library

Five modules, written in StreamLog (KL1-flavoured) over the prelude, with their source in
`crates/streamlog-syntax/lib/` of the repository and compiled into the binary, so `include listkit` needs no
installation. Each declares its names in a namespace of its own, `listkit::`, `mapkit::`,
`numkit::`, `textkit::` and `host::` (whose two environment channels, `host_out` and `host_in`, carry
the module's name as a prefix instead: a channel name is never qualified, §1.1), so a
program that includes a module keeps its own names: its own `append`
does not clash with `listkit::append` (O40-own). A program that declares a name of a module
it includes is refused (O40-clash), and an unknown module is refused with the list of
modules (O40-module). The tests in `lib/tests` hold each module to the answers below on
both machines (`streamlog test lib/tests`).

StreamLog has no higher-order predicates, so there is no `map`, `filter` or `fold`: each
fold is a predicate of its own, as `sum` is. A mode is fixed per predicate (§1.6), so a
predicate that Prolog runs both ways is two here (`append` and `split`). Names are for
integers; their versions for rationals begin with `rat_`. `''a` is a name-free type
(§1.9): those predicates compare in the canonical order `≺` (§1.2).

**Which predicates enumerate.** `listkit::elem`, `listkit::select`,
`listkit::permutation`, `listkit::split`, `numkit::between`, `textkit::find`, and `mapkit::get` on a set
with two pairs for one key: each has one answer per solution, in the order given, so
`once` takes the first, `if` tries them in turn and `all` collects them. Every other
predicate has at most one answer for given inputs, and fails where the table says.

**What is promised** (§1.1 of the specification, *Library modules*; since 0.4.13). The tables
below list the *public names*. A program that includes a module

- uses only its public names: the predicates that a module has for itself are refused (O42-helper);
- declares nothing in its namespace (O42-declares), while the namespace of a module that it does not
  include is as free as any other (O42), so a new module takes no name from any program;
- does not use the module's channels itself (O42-channel). They are `host_out` and `host_in`, no module
  gets another one, and what passes on them is seen in the trace, in records and in tests.

For given inputs a public predicate keeps the sequence of its answers, and its search ends (below);
its clauses may change. No public predicate can be asked by `tabled all` today, since each has a type
parameter or an input that is no relation (§3.6). A public name can be added later and is never taken
back. No module includes another.

A public type may keep its constructors to the module. `host::message` and `host::order` do: they are
what the ends that a program holds carry, and a program writes `snd(host::message)` in its signatures
and cannot build or take apart a message (O42-constructor). Both hold ends of channels, so they are not
name-free (§1.2): no comparison, no set and no trace ever shows their order or how they are written.
`host::link` and `host::reply` are public with their constructors.

A public type with its constructors is **open** or **closed**, and `host::reply` is the one open type.
A later version may add cases to an open type: at its end, with the cases before them unchanged, so
that their order `≺`, the way they are written and what programs do with them stay, and only such that
the type stays name-free and external if it is, as well as every other property on which the
GPU-eligibility of a public predicate rests (§1.1, *Open and closed public types*). So a clause set over an open type ends with a clause
that has a variable in its place, even if all of today's cases stand before it (O43, O43-closed). A
predicate needs no such clause: a call that no clause matches fails, and `if` has its *else*. A closed
type stays as it is. `host::link` is closed, since the reason in `host::no_link(why)` is a
`host::reply`. An open type may be closed later, and the clause for further cases then stays
accepted; a closed one is never opened. `host::opened` is a case that the module keeps to itself: no
program ever receives it. `std::error` and `std::outcome` are closed for good.

**Every search ends**, for all inputs and whatever stands at the outputs, because a measure of the
inputs falls at each recursive call and each clause body makes finitely many calls:

| Measure | Predicates |
| --- | --- |
| the length of the list (of either, for two) | `length`, `append`, `reverse`, `nth`, `last`, `take`, `drop`, `elem`, `select`, `split`, `zip`, `concat`, `sum`, `rat_sum`, `to_set`, `max`, `min`; `of_list`, `put_all` |
| the length of the list: `select` hands on one element less, after finitely many answers | `permutation` |
| the length of the list: each half of two elements or more is shorter; then the sum of both lengths while they are merged | `msort` |
| the number of pairs of the map, listed once in their order | `has`, `put`, `del`, `keys`, `values` |
| `h − l`, while `l ≤ h` | `between`, `numlist` |
| the second number, which is never negative: `x mod y < y` | `gcd`, and `lcm`, which asks it once |
| the exponent: `e div 2 < e` for `e > 0` | `pow` |
| the guess, a positive integer that falls until it is the root | `isqrt` |
| the number of characters (for a search, of positions) still to be looked at: each half of more than 32 is smaller, and a piece of 32 is walked to its end | `codes`, `find`, `contains`, `cut`, `lines`, `words`, `trim`, `replace`, and `split` of `textkit` |
| the number of texts: each half of two or more is smaller | `join`, `of_codes`, and `concat` of `textkit` |
| none needed: no recursion | `get`, `abs`, `rat_abs`, `sign`, `rat_sign`, `min` and `max` of `numkit`, `divides`, `even`, `odd`, `rat_ceiling`, `starts_with`, `ends_with` |

**listkit**: lists. Indices count from 0, as in `string::code`.

| Predicate | Answer |
| --- | --- |
| `length(+list('a), −int)` | the number of elements |
| `append(+list('a), +list('a), −list('a))` | the first list followed by the second |
| `reverse(+list('a), −list('a))` | the list in reverse order |
| `nth(+int, +list('a), −'a)` | the element at that index; fails past the end and for a negative index |
| `last(+list('a), −'a)` | the last element; fails on `[]` |
| `take(+int, +list('a), −list('a))` | the first `n` elements: all of them when `n` is at least the length, none when `n ≤ 0` |
| `drop(+int, +list('a), −list('a))` | the list without its first `n` elements: `[]` when `n` is at least the length, the list when `n ≤ 0` |
| `elem(−'a, +list('a))` | enumerates the elements, from the first (`member` is the built-in for sets) |
| `select(−'a, +list('a), −list('a))` | enumerates each element with the rest of the list, from the first |
| `permutation(+list('a), −list('a))` | enumerates the permutations, the list itself first |
| `split(−list('a), −list('a), +list('a))` | enumerates the ways to split the list into a prefix and a suffix, the empty prefix first |
| `zip(+list('a), +list('b), −list(pair('a, 'b)))` | the pairs of corresponding elements; **fails** when the lengths differ |
| `concat(+list(list('a)), −list('a))` | the lists one after the other |
| `sum(+list(int), −int)`, `rat_sum(+list(rat), −rat)` | the sum; `0` for `[]` |
| `msort(+list(''a), −list(''a))` | sorted in the order `≺`, duplicates kept (merge sort) |
| `to_set(+list(''a), −set(''a))` | the set of the elements |
| `max(+list(''a), −''a)`, `min` | the greatest, least element in the order `≺`; fail on `[]` |

**mapkit**: finite maps. A map is a set of pairs, `set(pair(''k, ''v))`, with one pair per
key; `{}` is the empty map, and every predicate that builds a map keeps one pair per key.
A lookup walks the set, so it costs the size of the map; an indexed lookup would be a
built-in, which is the specification's matter.

| Predicate | Answer |
| --- | --- |
| `get(+''k, +map, −''v)` | the value of the key; fails when it is absent. For a set with two pairs for one key, which no predicate here builds, it enumerates both values, the least first, so `once` takes the least |
| `has(+''k, +map)` | the key has a value |
| `put(+''k, +''v, +map, −map)` | the map with that value for the key: **replaces** the key's pairs |
| `del(+''k, +map, −map)` | the map without the key's pairs; the map itself when the key is absent |
| `keys(+map, −set(''k))` | the set of keys |
| `values(+map, −list(''v))` | the values in the order `≺` of their keys; a value of two keys is there twice |
| `of_list(+list(pair(''k, ''v)), −map)` | the map of the pairs; a **later** pair of a key replaces an earlier one |
| `put_all(+list(pair(''k, ''v)), +map, −map)` | the map with each pair put in, from the first |

**numkit**: numbers.

| Predicate | Answer |
| --- | --- |
| `between(+int, +int, −int)` | enumerates the integers from the first to the second, ascending; none when the first is greater |
| `numlist(+int, +int, −list(int))` | the list of those integers; `[]` when the first is greater |
| `abs(+int, −int)`, `rat_abs(+rat, −rat)` | the absolute value |
| `sign(+int, −int)`, `rat_sign(+rat, −int)` | `-1`, `0` or `1` |
| `min(+''a, +''a, −''a)`, `max` | the lesser, greater of two values in the order `≺`, at any name-free type |
| `gcd(+int, +int, −int)` | the greatest common divisor, never negative: `gcd(-12, 18)` is `6`, **`gcd(0, 0)` is `0`** |
| `lcm(+int, +int, −int)` | the least common multiple, never negative; `0` when an argument is `0` |
| `pow(+int, +int, −int)` | `b` to the power `e` by repeated squaring; **`pow(0, 0)` is `1`**; **fails** for a negative exponent |
| `isqrt(+int, −int)` | the greatest `r` with `r · r ≤ n` (Newton's method); fails for a negative `n` |
| `divides(+int, +int)` | **`divides(d, n)`**: `d` divides `n`, that is `n` is `d` times an integer; `divides(0, n)` holds only for `n = 0` |
| `even(+int)`, `odd(+int)` | `n` is even, odd; for negative numbers too |
| `rat_ceiling(+rat, −int)` | the least integer `≥ q` (`rat::floor` is the built-in for the other side) |

**textkit** (1.0.0-beta.2): text. A position counts characters (Unicode scalar values) from 0, as in
`string::slice`. A blank is one of the characters 9 to 13 (tab, line feed, vertical tab, form feed, carriage
return) and 32 (space), and no other. Nothing is said about letters, upper case or alphabets. The
built-ins `string::code`, `string::slice` and `string::length` find a position in a text of any length at once (until
`1.0.0-beta.16` they counted from the front at each call, so a walk along a long text took time with the square of its
length). For a walk of your own take them, or the list of `codes`.

| Predicate | Answer |
| --- | --- |
| `codes(+string, −list(int))` | the numbers of the characters, in order |
| `of_codes(+list(int), −string)` | the text of the characters with these numbers; fails when one is the number of none |
| `concat(+list(string), −string)` | the texts one after the other; `""` for `[]` |
| `join(+list(string), +string, −string)` | the texts with the second argument between them; `""` for `[]` |
| `find(+string, +string, −int)` | **`find(t, p, i)`** enumerates the positions at which `p` stands in `t`, from the first, overlapping ones too: `1` and `3` for `"ana"` in `"banana"`. `""` stands at every position, the end included |
| `contains(+string, +string)` | **`contains(t, p)`**: `p` stands somewhere in `t` |
| `starts_with(+string, +string)`, `ends_with` | the first argument begins, ends with the second |
| `cut(+string, +string, −string, −string)` | **`cut(t, p, a, b)`**: the text before the first `p` and the text after it; fails when `p` does not stand in `t` |
| `split(+string, +string, −list(string))` | the pieces between the occurrences of the second argument, which are taken from the left without overlap: `["a", "", "b"]` for `"a,,b"` at `","`, and the whole text as the one piece when there is none, `""` included; **fails** at `""` |
| `replace(+string, +string, +string, −string)` | **`replace(t, p, r, u)`**: `t` with every `p` replaced by `r`, taken as by `split`; **fails** for `p = ""` |
| `lines(+string, −list(string))` | the lines without their ends, a line feed or a carriage return with a line feed; what follows the last end is a line unless it is `""`, so `[]` for `""` |
| `words(+string, −list(string))` | the longest pieces without a blank |
| `trim(+string, −string)` | the text without the blanks at its beginning and its end |

**host** (0.3.14): the services of the host, for programs run by `streamlog run` and
`streamlog ref run` ([*Services of the host*](host-protocol.md#services-of-the-host)). `K` is the server's channel, of type
`snd(host::message)`; start the server once and pass `K` to every task that asks.

| Procedure | Does |
| --- | --- |
| `start(−snd(host::message))` | creates the server's channel and spawns the server, which ends when no task holds the channel any more |
| `now(+K, −int)` | the time in milliseconds since 1970-01-01 00:00 UTC |
| `after(+K, +int, prom(int))` | a timer: binds the promise, to the time it fired, at least the given milliseconds later; spawn it to race it against something else |
| `random(+K, +int, −int)` | a random integer `x` with `0 ≤ x < n`, for `n > 0` |
| `args(+K, −list(string))` | the arguments given after `--` on the command line; the tool reads none of them, `--help` and `--max-memory` included |
| `env(+K, +string, −host::reply)` | the environment variable: `host::text(v)`, `host::unset`, or `host::failed("not allowed")` without `--allow-env` |
| `alarm(+K, +int, +string, prom(host::reply))` | a timer with a name: binds the promise to `host::fired(t)` at least the given milliseconds later, or to `host::cancelled` as soon as it is cancelled (0.3.20) |
| `cancel(+K, +string)` | cancels every timer of that name that has not fired; a name with none is no error, and a timer that is set later stands: the task of an `alarm` may begin after the work is done, if the machine has much to do, and who waits for its word then waits until it fires |
| `read_file(+K, +string, −host::reply)` | the text of a file: `host::text(s)`, or `host::failed(why)` (0.3.15) |
| `write_file(+K, +string, +string, −host::reply)` | replaces a file's text, creating the file: `host::done`, or `host::failed(why)` |
| `append_file(+K, +string, +string, −host::reply)` | adds text at the end of a file, creating it: `host::done`, or `host::failed(why)` |
| `list_dir(+K, +string, −host::reply)` | the names in a directory, sorted: `host::strings(names)`, or `host::failed(why)` |
| `listen(+K, +string, −host::link)` | a listener on an address, `"127.0.0.1:7000"` ([*TCP*](host-protocol.md#tcp); 0.4.4) |
| `connect(+K, +string, +int, −host::link)` | a connection to an address, within so many milliseconds |
| `accept(+L, +int, −host::link)` | the next connection that reaches a listener |
| `receive(+C, +int, −host::reply)` | text from the other side, as much as has come: `host::text(s)`, `host::ended`, `host::late`, or `host::failed(why)` |
| `receive_line(+C, +int, −host::reply)` | the next line, without its line end; replies as `receive` |
| `send(+C, +string, +int, −host::reply)`, `send_line` | text to the other side, `send_line` with a line end after it: `host::done`, `host::late`, or `host::failed(why)` |
| `finish(+C, −host::reply)` | tells the other side that nothing more comes; receiving goes on. Another `finish` is `host::done` as well, and a `send` after it `"connection lost"` |
