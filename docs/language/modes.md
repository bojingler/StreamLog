# Modes and promises

The checker knows for each parameter in which direction data goes, and follows through every clause which variables have a value at which moment. So no program asks a question with half a value, and nobody waits for a result that was forgotten.

| Written | Means | The caller | The body |
| --- | --- | --- | --- |
| `+int` | input | must have a value | can use it at once |
| `-int` | output | gets a value when the call is done | must give it one by the end of each clause |
| `prom(int)` | the promise of a future | hands it over and has it no longer | must keep it or hand it on, exactly once |

## Inputs and outputs

```kl1
% events: out!10 ✓
:- ext out : ch(int).

:- pred double(+int, -int).
double(N, D) :- D = N * 2.

main :- once double(5, D), out ! D.
```

After `once double(5, D)` the variable `D` has a value, and can be sent. The other way round it is refused, with the place and the rule:

```kl1
% expect-error: the input argument `N` of `double` is not known to be ground
:- ext out : ch(int).

:- pred double(+int, -int).
double(N, D) :- D = N * 2.

main :- once double(N, D), out ! D.
```

*Ground* means: a value, without a variable in it. An output that a clause leaves open is refused as well:

```kl1
% expect-error: `D` must be ground when the body finishes and is not known to be
:- pred pick(+int, -int).
pick(N, D) :- N > 3.

main :- true.
```

A predicate with outputs alone can be asked with values in their places: `way(a, Y)` and `way(a, d)` are both allowed, since the search compares its answers with what is there already. That is why the predicates of relations have only outputs
([relations.md](relations.md)).

The checker looks at a clause from left to right and does not guess. It may refuse a program in which a variable would in fact have a value; it never accepts one in which it might have none. Usually another order of the goals helps.

## Promises

`new A : fut(int)` gives two things: `A`, which anybody may read and pass around, and `A!`, the promise to give it a value. A promise is **linear**: it is used exactly once. These uses count:

- keep it: `A! := 5`;
- hand it to a procedure or a new task: `work(N, A!)`, `spawn work(N, A!)`;
- send it along in a message: `Ask ! (5 ; A!)`;
- give it to a group, which keeps it when its last member has gone: `group End! team(L)`.

Using it twice is refused:

```kl1
% expect-error: the write capability `A!` is used more than once
:- ext out : ch(int).
main :- new A : fut(int), A! := 1, A! := 2, wait(A, X), out ! X.
```

And so is forgetting it. In every branch of an `if`, and in every clause of a procedure, the same promises must be kept or handed on:

```kl1
% expect-error: the promise parameter `Reply` is never bound or passed on
:- data question = known(int) | unknown.
:- ext out : ch(int).

:- proc answer(+question, prom(int)).
answer(known(N), Reply) :- Reply := N.
answer(unknown, Reply) :- true.

main :- new A : fut(int), answer(unknown, A!), wait(A, X), out ! X.
```

So the mistake that leaves a client without an answer for ever, a case in which nobody thought of replying, is found before the program runs. What happens to a promise whose holder *fails* is on the page
[concurrency.md](concurrency.md#who-holds-the-promise).
