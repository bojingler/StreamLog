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

**Status.** Reported to the author on 2026-12-10. The reference machine already keeps the
processes of its tasks closed: it gives the binders of a procedure body closed types at
R-PROC, and its validator types every state it reaches. The branches of a search keep the
types written in the clause variants they take at S-CALL, which no rule of §3 reads.
