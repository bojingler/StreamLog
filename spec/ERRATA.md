# Errata of the specification

The specification (`foundation_specification.md`) is its author's text and is not edited by
the implementation work. Where a machine, a test or a proof finds that a statement of it does
not hold as written, the finding is recorded here and reported to the author. Each entry
names the version, the place, what was found and by what, and its status.

## E1 (v0.10, §4.1): `Δ ⊢ S` does not ask for closed types in the processes of tasks

**Found by** the Lean development (`proofs/`, 2026-12-10), while bringing Theorem 1 to v0.10.

**Statement.** v0.10 adds to the definition of `Δ ⊢ S` (§4.1) that every type in `Δ` is
closed, and says nothing about the types written in the processes of the tasks. With that
definition Theorem 1 (preservation) fails for a well-typed state.

**Counterexample.** `Φ = M = ∅`, `Δ = ∅` (no `Ext`), and one task
`⟨(νc:⋄α,1) c(y) . (∃x:⋄α) (x = y) . 0, run⟩`, typed under `Γ = Π = ∅` by (newc) at `⋄α`,
(recv) with `y : ⋄α`, (exists) and (unify) at `⋄α`. So `∅ ⊢ S`. R-NEWC allocates `c`. Every
`Δ'` with `Δ' ⊢ S'` gives `c` a type `ch(τ)` with `τ` closed; (recv) then gives `y : τ`, and
(unify) asks for `⋄α = τ`, which no closed `τ` satisfies.

**Consequence.** None for programs: no execution of a program reaches such a state, because
the types written in `P₀` are closed (§1.9) and R-PROC and S-CALL take variants at closed
instances (Lemma 10(b)). The conformance verdicts are not affected. Theorem 1, however,
ranges over all well-typed states.

**Suggested correction.** The paragraph *Type parameters* of §4 already reads "a state … and
the contexts under which its tasks and search branches are typed contain closed types only
(§4.1)". §4.1 would say the same in the definition: every type written in the process of a
task, and in a search status, is closed. With that condition the statement holds; the Lean
development proves it in that form (`lemma10b`, `proofs/StreamLog/Closed.lean`), and
Theorem 1 without any closedness condition (`theorem1'`).

**Status.** Reported to the author on 2026-12-10, and **corrected in v0.10.1** the same day:
§4.1 now requires closed types in the contexts and in the binders of every task, §1.7 says
that a variant taken in a state is at a closed instance, and R30 of §4.5 is this
counterexample (Appendix A, item 9). Implemented in `0.1.8`: the reference machine takes the
variants of R-PROC and S-CALL at closed instances, and its validator rejects a state whose
world, task contexts or written types are not closed, R30 included. v0.11 keeps the
correction (its Appendix A, item 3).

## E2 (v0.12, §2.4): (p-agg) admits a tuple variable that the atom does not bind

**Found by** the checker's implementation of (p-agg) (`0.2.23`, 2026-12-15), while writing
the rule's premises down one by one.

**Statement.** (p-agg) checks the atom under `Γ, z̄:τ̄ᵘ` and asks that the group be ground,
but nothing asks that the atom ground the tuple variables. The text after the rule says that
"tuple variables stand at output positions only, and every answer of the atom gives each of
them a value"; that follows for a tuple variable that occurs in `ū` (N49 is the case of an
input position), but not for one that does not occur in `ū` at all.

**Counterexample.** `pred k : −int` with `k(n) :- (n = count{y:int, w:int | item(y)}) . 0`
and `table item : −int` with one row `1`. Every premise of (p-agg) holds: `y, w ∉ dom Γ`,
the atom is typed under `Γ, y:intᵘ, w:intᵘ`, the group is empty, `res(count, (int, int)) =
int`. The set `S` of §3.6 and the exhaustion of S-AGG range over the answers of the atom,
which leave `w` unbound: in §3.6 `S = { (1, w) | w an int }` is infinite, against the
sentence "S is finite because E and W̄ are", and in §3.4 the answers of the sub-search are
not tuples of values.

**Consequence.** No accepted program of the conformance cases is affected; none has such a
tuple variable.

**Suggested correction.** Add to the premises of (p-agg) `gr_{Γ₁}(z)` for every `z ∈ z̄`,
which is what the explanation after the rule already says. The implementation checks it
(`streamlog-check`, the (p-agg) arm of `Checker::goal`), and the front ends reject a tuple
variable that does not occur in the atom before typing.

**Status.** Found and reported to the author on 2026-12-15, and **corrected in v0.12.1**, which its author issued on 2026-12-16 (Appendix A, *Corrections in v0.12.1*).

## E3 (v0.12, §2.6): the verdict of N18 is that of v0.11

**Found by** the conformance suite (`0.2.23`, 2026-12-15), on the first run of the checker of
v0.12.

**Statement.** N18 still says *reject*: "`nxt` is not GPU-eligible: a built-in with an
output occurs in its clause (§3.6)". In v0.12, §3.6 allows a computing built-in in a
clause of a predicate whose group is not recursive. `nxt(x, y) :- item(x) . int::add(x, 1,
y) . 0` has all its positions `−`, calls a table and `int::add` (all types `int`) with
simple terms, and its group, `nxt` alone, does not use itself: `nxt` is flat and so
GPU-eligible. N53 is the same case with `int::mul` and is *accept*.

**Consequence.** The checker follows §3.6 and accepts N18; `conformance/static/N18.sl`
says so and names this entry. No machine runs it yet (W5).

**Suggested correction.** N18 becomes a control (*accept*), or its clause is made
recursive (as N52 is) to keep a rejection.

**Status.** Found and reported to the author on 2026-12-15, and **corrected in v0.12.1**, which its author issued on 2026-12-16 (Appendix A, *Corrections in v0.12.1*).

## E4 (v0.12, §2.6, §5.1): N46, N53 and G30 use constants of `node` as variables

**Found by** the conformance suite (`0.2.23`, 2026-12-15).

**Statement.** The declarations for N19 to N55 have `data node = a | b | c | d`. N46 writes
`dist(x, d)` and N53 `cost(x, c)` with `d` and `c` as variables of type `int`; by §1.1 the
classes of symbols are disjoint, so in a program with those declarations `d` and `c` are
constants. The intended verdicts are clear (N46 is not stratified, N53 is eligible). The
same holds for G30 of §5.1, whose program `(sn = OP(pair(x, c) : dbl(x, c)))` and whose
clause `dbl(x, c) :- …` use `c` as a variable of type `int` under the fixture's `data node =
a | b | c | d` (found with `0.2.24`). Unrelated but close: G27 and G28 both use `m`, at
`node` and at `string`, which one prefix of binders cannot give both.

**Consequence.** None for the verdicts or the required events. The case files rename the
variables to `k`, and G28 collects `w`.

**Suggested correction.** Another letter for the variables of N46, N53 and G30.

**Status.** Found and reported to the author on 2026-12-15, and **corrected in v0.12.1**, which its author issued on 2026-12-16 (Appendix A, *Corrections in v0.12.1*).

## E5 (v0.13, §5.3): the fixture declares a procedure named `cons`, a name of the prelude

**Found by** the conformance suite (W6, slice 2, 2026-12-17), when the reference machine
first ran B35 to B45.

**Statement.** The fixture of §5.3 declares `proc cons : +rcv(int) × +int`, the consumer
of B35 and B36. `cons` is the constructor of the prelude's `list(α)` (§1.9), and "every
program contains these five declarations, and cannot redeclare their names (§1.1)"; N34
rejects `pred none` for the same reason. So every program over the fixture of §5.3 is
rejected, B1 to B45 included, as soon as the declarations of v0.13 are added to it.

**Consequence.** None for the required traces. The case files call the procedure `consume`
(`conformance/fixtures/controls-v013.sl`, and B35 and B36 in `controls/cases-v013.txt`).

**Suggested correction.** Another name for the consumer of B35 and B36, such as `consume`.

**Status.** Found and reported to the author on 2026-12-17, and **corrected in v0.13.1**,
which its author issued the same day (Appendix A, *Correction in v0.13.1*): the procedure
is now `consume`, as in the case files.

## E6 (v0.13, §3.3 and §5): a send that finds room on an abandoned channel

**Found by** the parallel runtime's books (W6, slice 3, 2026-12-17), when deciding how
exactly a send must notice that nobody can receive any more.

**Statement.** R-SEND required `c` not abandoned, so a send on an abandoned channel had only
R-SEND-GONE. §5 let an implementation detect abandonment *eventually*, with no bound on the
delay. For `(νc:int, 1) c⁺⟨1⟩ . out⟨0⟩ . 0` the two disagree: §3 gives only `err(closed)
✓`, while an implementation that notices abandonment late, as §5 allowed, sends the message
into the room the mailbox has and shows `out!0 ✓`.

**Consequence.** None for the machines: the parallel runtime decides abandonment exactly at
every send on an end (`streamlog_pim::holders`), so it gives `err(closed) ✓`, which both
texts allow; the reference machine follows §3. The case is a test of this implementation
(`a_send_with_room_on_an_abandoned_channel_fails` in `crates/streamlog-pim/tests/ends.rs`).

**Status.** Reported to the author on 2026-12-17 (register C35), and **corrected in
v0.13.2** (Appendix A, *Correction in v0.13.2*): a channel is *plainly abandoned* when
neither `c` nor `c⁻` occurs anywhere in the state; there a send must fail, and nothing may
be late (the reported program is now B46). Where a receive end survives but nobody can
reach it, R-SEND is allowed beside R-SEND-GONE, the message is dropped at once, and a new
fairness clause (iii) says such sends do not go on for ever (§4.5, R39). §5 lists exactly
what an implementation may notice late.

## E7 (v0.13.2, §4.2): Lemma 11 forgets the names of `Ext` that a procedure body brings

**Found by** the Lean proof of Lemma 11 (W6 slice 4b, 2026-12-18).

**Statement.** Lemma 11 says that every name of `reach(S')` is in `reach(S)` or is a name
allocated by the step. Its sketch notes that R-PROC brings the body of a clause, "which has
no free name but those of `Ext`", and treats that as adding nothing. But a name of `Ext`
need not be in `reach(S)`: in the state with the one task `emit(1) . 0`, for `emit(n) :-
out⟨n⟩ . 0` and `out ∈ Ext`, no task holds `out`, so `out ∉ reach(S)`; after R-PROC the
task is `out⟨1⟩ . 0`, and `out ∈ reach(S')`. `out` is not allocated by the step. So the
first sentence of the lemma is false as written.

**Consequence.** None for what the lemma is used for. A channel of `Ext` has no mailbox and
is never closed or abandoned, so the stability of closed and abandoned channels, and the
empty queue of a closed one, hold as stated. The Lean statement (`lemma11`,
`proofs/StreamLog/Lemma11.lean`) admits the names of `Ext` as a third case: every name of
`reach(S')` is in `reach(S)`, was not allocated in `S`, or is a name of `Ext`; the three
corollaries are proved from it as the specification states them. A possible wording: "…
is in `reach(S)`, is a name allocated by the step, or is a name of `Ext`."

**Status.** Reported to the author on 2026-12-18 (register C44), and **corrected in v0.13.3**
on 2026-12-22 (Appendix A, *Correction in v0.13.3*): the names of `Ext` are the third case of
the statement, with the reason why they do not concern its consequences, and the example
above is the regression case R40 (§4.5). No rule, verdict or trace changes.

## E8 (v0.13, §4.3): Theorem 4(b) and (c) need a settled state

**Found by** the Lean proof of Theorem 4 for the calculus of v0.13 (2026-12-23).

**Statement.** The theorem assumes that one of `S_all`, `S_tab`, `S_gpu` is well-typed. `Δ ⊢ S`
(§4.1) does not ask that an abandoned channel has an empty queue; that is the second half of
*settled* (§3.1), and since every step settles, the first step of a state that is not settled
does more than its rule. Take `Φ(φ) = None`; a channel `c` that no task holds, with the message
`⟨0 ; φ!⟩` in its queue; a task `⟨φ(z) . 0, waitf(φ)⟩`; and the designated task
`({1} = all(x : p(x))) . 0` for a `p` without clauses. The state is well-typed: the message owns
`φ!`. In `S_all`, R-QUERY is a `τ` step; settling then empties the queue and poisons `φ`, the
waiting task fails, and `err(poisoned(dropped))` is a trace. The only step of `S_tab` is
R-TAB-FAIL, so every trace of it that is not empty begins with `err(fail)`. This refutes `≈` and
`≈ₜᵣ` in (b), and, with a divergent predicate in place of `p`, `Tr(S_all) ⊆ Tr(S_tab)` in (c).

**Consequence.** None for a program: the initial state is settled, and so is every state after a
transition (§3.1), so no execution reaches such a state. Part (a) holds in every state. In Lean the
condition is part of the well-typed state (`WTW13`, `State13.Settled` in
`proofs/StreamLog/ConfigTyping13.lean`), and the counterexample is checked with every other
hypothesis of the theorem (`r41_b`, `r41_c` in `Theorem4v13Witness.lean`).

**Suggested correction.** "Assume one of them is well-typed **and settled**; then all three are"
(they have the same free names, so they are settled together).

**Status.** Reported to the author on 2026-12-23, and **corrected in v0.13.8** the same day
(Appendix A, *Corrections in v0.13.8*), in a better place than suggested: the condition is part of
`Δ ⊢ S` (§4.1), beside the one that no group is without members, so a well-typed state is settled
and Theorems 1, 3 and 4 speak of such states. The example is the regression case R41 (§4.5). The
reference machine checks the condition after every transition.

## E9 (v0.13, §4.3): a divergent `all` in a group does end when another member fails

**Found by** the Lean proof of Theorem 4 for the calculus of v0.13 (2026-12-23), and confirmed by
both machines.

**Statement.** Part (c) says of the designated task that "the program never halts", that `Ω`
"never terminates", that `Tr(S_Ω)` contains no outcome label, and that `S_all ≉ₜᵣ S_tab` holds as
soon as `S_tab` can halt. Since v0.13 a task may be a member of a group, and R-KILL removes it when
another member fails, as the note on Theorem 4 in §4 itself says of `Ω`. In a group with the two
members `({} = all(x : loop(x))) . 0` and `(0 = 1) . 0`, and nothing else, `caught(fail) ✓` is a
trace of `S_all` and of `S_Ω`.

**Consequence.** None for the machines: `run` and `ref run` both give `caught(fail) ✓` for such a
program. What (c) says apart from halting holds in every group and is proved there: `S_all ≈ S_Ω`,
`Tr(S_all) = Tr(S_Ω) ⊆ Tr(S_tab)`, and that the task never reaches its continuation. The statements
on halting are proved for a designated task in no group (`theorem4_c_13_halting`); the
counterexample is `r42` in `Theorem4v13Witness.lean`.

**Suggested correction.** The three statements on halting for a designated task with `grp(i) = ⊤`;
for a member of a group: "the task never reaches its continuation, and ends only if a failure of
another member removes it (R-KILL)".

**Status.** Reported to the author on 2026-12-23, and **corrected in v0.13.8** the same day
(Appendix A, *Corrections in v0.13.8*): the statements on halting are made for a designated task in
no group, and what holds for a member of a group is said beside them. The example is the regression
case R42 (§4.5).

## E10 (v0.13 to v0.13.12, §1.9): the uses of a procedure leave out the call of a group

**Found by** three implementations of the type checker that agents wrote from the specification
alone (2027-01-01, `experiments/lowering`). Each of the three noted it.

**Statement.** §1.9 (*No polymorphic recursion*) says which occurrences of a predicate or procedure
are a *use*, and with them which declarations form a group: a call, a negated call, the atom of an
aggregate, a spawned call, the predicate of a query form. The call in `group w q(ē)`, which v0.13
added (§1.5), is not among them.

**Counterexample.** By the letter this program has no recursive group, and is accepted:

```
proc q : +α × prom(int)
q(x, u) :- (νw : std::outcome) (νr : int) group w! q(pair(x, x), r!) . (u := 1) . 0
```

From `q` at `int` the instances `q` at `pair(int, int)`, at `pair(pair(int, int), pair(int, int))`
and so on are reached, so Lemma 10(c), finitely many instances, fails for it.

**Consequence.** None for programs: the checker has counted the call as a use since it knows
groups (0.3.7), and refuses the program, as the three implementations do.

**Suggested correction.** "… as a spawned call, *as the call of a `group`*, or as the predicate of a
query form."

**Status.** Reported to the author on 2027-01-01, and **corrected in v0.13.13** the same day (Appendix A,
*Correction in v0.13.13*): the call of a group is a use (§1.9), and §2.5, §2.7 and the sketch of
Lemma 10 name (group) beside (proc) and (spawn). The regression case is N71 (§2.6). The specification,
closed on 2026-12-24, was reopened for it.

## E11 (v0.13 to v0.13.13, §3.1): the used identities leave out the task of a group

**Found by** a reference machine that an agent wrote from the specification alone (2027-01-01,
`experiments/outside-check`, trial of Part 2).

**Statement.** §3.1 (*Identity freshness belongs to executions, not to states*) says how the set `U` of
used identities changes: "R-PAR and R-SPAWN choose their new identities outside `U`, and add them to
`U`; every other rule leaves `U` unchanged". The same section says that `U` "contains the identity of
every task of `S`".

**Counterexample.** R-GROUP makes a task, too, and v0.13 added it. By the letter its identity is not in
`U`, against the second sentence, and a later R-SPAWN could choose it again. The two sentences that follow
from this leave it out as well: "no identity introduced by R-PAR or R-SPAWN occurs in any earlier state",
and, under *Task population*, "R-PAR and R-SPAWN each add one task".

**Consequence.** None for programs: identities are not observable, and both machines give the task of a
group an identity of its own, as R-SPAWN does. Another paragraph of §3.1 says already that R-GROUP is like
R-SPAWN for identities.

**Suggested correction.** Name R-GROUP beside R-PAR and R-SPAWN in these three places. It is the gap of
E10 again: a list from before v0.13 that the groups should have entered.

**Status.** Reported to the author on 2027-01-01, and **corrected in v0.13.14** the same day (Appendix A,
*Corrections in v0.13.14*): the three places name R-GROUP. The author found two more of the kind and
corrected them as well, which the report had missed: the actor of a step (§3.1), and the last sentence of Theorem 3(c).

## E12 (v0.13 to v0.13.13, §3.10): the example speaks of a version without ends

**Found by** the same agent.

**Statement.** §3.10 says of the server of its example: "channel names can be sent, write capabilities
cannot", and at its end that to tell an idle server from a deadlock "needs channel closing (§6, item 2).
Until then a server must be stopped by a message."

**What is wrong.** Since v0.13 a message may carry write capabilities (§1.2, §2.5), channels have ends and
are closed (§3.1), and item 2 of §6 is about something else. The trace of the example is right, since its
server uses the channel through its one name, which closes nothing (§5, *Closing and abandonment*).

**Consequence.** None: no rule and no trace depends on it.

**Suggested correction.** That the request *here* carries a channel and no capability; and that a server
whose clients hold send ends ends by itself (§3.1, `on`), while this one, which uses one name for both
directions, has to be stopped by a message.

**Status.** Reported to the author on 2027-01-01, and **corrected in v0.13.14** the same day. The section now
says that the program sends no write capability, and describes the variant with the ends of the channel,
which ends with `✓`. The author had derived that by hand; both machines show `out!7 out!7 ✓`, over every
order of steps (`conformance/coverage/programs/3.10-server-with-ends.sl`).
