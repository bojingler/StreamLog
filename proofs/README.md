# StreamLog proofs (Lean 4)

Machine-checked proofs for §4 of `spec/foundation_specification.md` (v0.9).
This file is the map from the specification to the development: where each
fact, lemma and theorem of §4 lives, whether it is proved, and which
hypotheses and readings the mechanization had to make explicit.

## Build

Lean 4.36.0 (`lean-toolchain`), Lean core and Std only, no Mathlib.

```
lake build                    # the root module StreamLog and everything it imports
lake build StreamLog.Open     # the statements that are formulated and not proved
```

State of the build: `lake build` succeeds (52 jobs) with no warning. No
`sorry` and no `axiom` occurs in any module that the root imports. A scan
of every constant of those modules with `Lean.collectAxioms` (2026-12-10:
2848 constants, among them 1217 theorems and 1199 definitions, auxiliary
ones included) finds only `propext`, `Classical.choice` and `Quot.sound`, no
`sorryAx`, and no declared axiom. `StreamLog/Open.lean` is not imported by the root; it holds no
statement at present (see "Open").

## Conventions of the development

- **Raw named syntax.** Variables and names are natural numbers, binders are
  named, and there is no quotient by α-equivalence, by renaming of the free
  variables of a task, or by variant equivalence `≐` of stacks. Wherever the
  specification says "α-rename" or "fresh", the Lean statement has a
  freshness premise. Substitution does not rename binders; it is
  capture-avoiding only for representatives whose binders are apart from the
  range of the substitution, and the lemmas state that
  (`Proc.BindersApart`).
- `Pi` stands for the linear context `Π`. `O` is a predicate on variables.
- A judgment `O;Γ;Δ;Π ⊢ P` is `Typed D O Γ Δ Pi P`; `O;Γ;Δ ⊢ₚ G` is
  `PTyped D Δ O Γ G`; `Δ ⊢ S` is `WT P Δ S`.

## Modules

| Module | Content |
| --- | --- |
| `Syntax`, `Typing`, `Subst`, `Basic` | §1, §2, the definitions of §4.2 (admissible substitution, `Γθ`, `Oθ`, realization, `ρ ; θ`); built-in symbols, signature schemas, name-free types and instances (§1.2, §1.8) |
| `Regression` | §4.5, the cases about the static layer: R1–R6, R9–R11, R14, R17, R18, R22 |
| `Facts` | (F1)–(F7), (U1)–(U3) |
| `Weaken` | Lemma 4(ii), Lemma 2ₚ(o), Lemma 9 |
| `SubstLemma` | Lemma 1, Lemma 3, Lemma 4(i) |
| `Compose`, `Promise`, `Expand` | Lemma 2ₚ(p), Lemma 2(i)–(iii), Lemma 4(iv) |
| `Dynamic` | §3: states, statuses, labels, `SStep` (§3.4, with S-BUILTIN), the reference traversal `DStep`/`Trav`, search moves, the search tree `Node`, branches with history `HChild`, the rules of §3.3–§3.6 (`LStep`, `Raises`, `TStep`, `Step`), identified configurations (`IStep`); `⟦b⟧`, `C_b` (`Program.Completes`), values (`Program.IsValue`) |
| `ConfigTyping` | §4.1: `WM`, `WellModed`, `WellModedH`, `Realized`, `StatusCoh`, `SearchInv`, `TaskTyped`, `WTW`/`WT`; the standing hypotheses `Program.Ok` and `MguTyped`; the conditions (B1)–(B4) on built-ins (`BuiltinOk`, `BuiltinsOk`) |
| `Builtin` | §1.8: `member` as an instance of the schema (`memberSchema`, `memberInterp`, `memberCompletions`, `member_instance`, `member_ok`) |
| `RegressionDyn` | §4.5, the cases about the dynamic layer: R7, R8, R12, R13, R15, R16, R19, R20, R21, R23, R24, R25; a fixture table of built-ins that satisfies (B1)–(B4) (`fixture_builtins_ok`) |
| `DynBasic`, `Strengthen`, `PureAux` | auxiliary: fresh variables, restriction of a context to the variables of a process (strengthening), typed lists, composition of substitutions on terms and goals |
| `Unify` | §1.7, §4.2: first-order unification with occurs check; existence of mgus (`exists_mgu`) and (A3) for every mgu (`mguTyped`), which discharge `MguExists` and `MguTyped` |
| `Search`, `SearchProgress` | Lemma 5, Lemma 6(b) as far as it does not rest on 6(a) |
| `PresAux`, `Preservation` | Theorem 1 |
| `Realize` | Lemma 4(iii) |
| `Open` | formulated, not proved (not imported by the root); no statement at present |

## Map of §4

Status: **P** proved; **P\*** proved under a hypothesis named in the next
section; **part** partly; **—** not formulated.

### §4.2, facts

| Spec | Lean | File | Status |
| --- | --- | --- | --- |
| (F1) | `F1` | `Facts` | P |
| (F2) | `F2` | `Facts` | P |
| (F3) | `F3`, `F3_vars`, `F3_term`, `F3_pair` | `Facts` | P |
| (F4) | `F4`, `F4_eq`, `F4_dom` | `Facts` | P |
| (F5) | `F5`, `F5'` | `Facts` | P |
| (F6) | `F6`, `F6_union` | `Facts` | P |
| (F7) | `F7`, `F7_mixed` | `Facts` | P |
| (U1) | `U1`, `U1_of_closed`, `U1_allU` | `Facts` | P |
| (U2) | `U2` | `Facts` | P |
| (U3) | `U3`, `U3_vars` | `Facts` | P |
| Existence of `mgu(t₁, t₂)` (convention before Lemma 1, §1.7): unifiable terms have an mgu in the sense of `IsMgu` | `exists_mgu`; `mguExists` (`SearchProgress`) | `Unify` | P |
| (A3) for `mgu(t₁, t₂)` (§4.2, after (A3)): every mgu of two lists typed at the same types is type-preserving | `mguTyped`; `TyPres.of_mgu`, `IsMgu.admissible'` | `Unify` | P |

### §4.2, lemmas

| Spec | Lean | File | Status |
| --- | --- | --- | --- |
| Lemma 1, value form | `lemma1_value` | `SubstLemma` | P |
| Lemma 1, admissible `θ` | `lemma1`, `lemma1_pure`, `lemma1_wf` | `SubstLemma` | P |
| Lemma 2(i) | `lemma2_i`, `lemma2_i_wf` | `Promise` | P |
| Lemma 2(ii) | `lemma2_ii`, `lemma2_ii_strong` (`Compose`), `lemma2_ii_reach` (`Expand`) | | P |
| Lemma 2(iii) | `lemma2_iii` | `Compose` | P |
| Lemma 2ₚ(o) | `lemma2p_o` | `Weaken` | P |
| Lemma 2ₚ(p) | `lemma2p_p`, `lemma2p_p_strong` | `Compose` | P |
| Lemma 3 | `lemma3`, `lemma3_wf` | `SubstLemma` | P |
| Lemma 4(i) | `lemma4_i`, `lemma4_i_wf`, `lemma4_i_head`, `lemma4_i_pure` | `SubstLemma` | P |
| Lemma 4(ii) | `lemma4_ii`, `lemma4_ii_names`, `Realizes.weaken_names` | `Weaken` | P |
| Lemma 4(iii-a) | `lemma4_iiia`, `Proc.ex_rename` | `Realize` | P |
| Lemma 4(iii-b), value for a binder | `lemma4_iiib_value`, `Realizes.upd_value` | `Realize` | P |
| Lemma 4(iii-b), unifier | `Realizes.seq`, `Realizes.seq_mark`, `Realizes.subst_seq`, `lemma4_iiib_unifier`; instances `lemma4_iiib_unify'` (R-UNIFY), `lemma4_iiib_dest'` (R-ALL-DONE, R-TAB-ALL, R-GPU-ALL), `lemma4_iiib_answer'`, `lemma4_iiib_once'` (R-ONCE-YES, R-IF-YES); the unprimed instances take `MguTyped` (proved) as a premise | `Realize` | P; P\* (`Program.Ok`) for `lemma4_iiib_once'` |
| Lemma 4(iii-b), new variable | `lemma4_iiib_newvar`, `Realizes.upd_var` | `Realize` | P |
| Lemma 4(iii), (iii-a) then (iii-b) for R-EXISTS | `lemma4_iii_exists` | `Realize` | P |
| Lemma 4(iv) | `lemma4_iv` | `Expand` | P |
| Lemma 5(a) | `lemma5_a`, `lemma5_a_sig` (`PresAux`) | `Search` | P |
| Lemma 5(b), the step keeps branches well-moded | `lemma5_b'`, `lemma5_b_stack'` (unprimed: with the premise `MguTyped`); the case of a built-in, one case for every built-in: `WM.builtin` | `Search` | P\* (`Program.Ok`) |
| Lemma 5(b), an S-rule applies; S-BUILTIN is never stuck; a call is a realized query | `lemma5_b_progress'` (unprimed: with the premise `MguExists`), `IsMgu.unifiable`, `WM.builtin_values`, `WM.call_realized` | `SearchProgress`, `Search` | P\* (`VariantsExist`) |
| Lemma 5(c) | `lemma5_c'` (unprimed: with `MguTyped`) | `Search` | P\* (`Program.Ok`) |
| Lemma 5(d) | `lemma5_d'` (unprimed: with `MguTyped`), `lemma5_d_answer`, `lemma5_d_subst` | `Search` | P\* (`Program.Ok`) |
| Lemma 5(e1) | `lemma5_e1'`, `lemma5_e1_step'` (unprimed: with `MguTyped`), `lemma5_e1_root` | `Search` | P\* (`Program.Ok`) |
| Lemma 5(e2), `O = ∅` and the history is variable-free and typed | `lemma5_e2` | `Search` | P |
| Lemma 5(e2), final instances `↓` | | | — |
| Lemma 5(e3) | | | — |
| Lemma 6(a) | | | — |
| Lemma 6(b) | `lemma6_b_answer` (the answer substitution at a ground `r` is unique as a substitution), `lemma6_b_ground` (`≐` is the identity on ground first components) | `Search` | part: the step-for-step agreement of two traversals rests on 6(a) |
| Lemma 6(c) | | | — |
| Lemma 7 | | | — (not in Stage 1-L) |
| Lemma 8, (I1) without "is a node of `𝒯`" | `Trav.inv'`, `lemma5_trav'` (unprimed: with `MguTyped`) | `Search` | P\* (`Program.Ok`) |
| Lemma 8, (I2), (I3), second part | | | — |
| Lemma 9 | `lemma9_ch`, `lemma9_fut`, `lemma9_set` | `Weaken` | P |

### §4.1 and §4.3

| Spec | Lean | File | Status |
| --- | --- | --- | --- |
| `Δ₀ ⊢ ⟨∅, ∅, {⟨P₀, run⟩}⟩` | `initial_wt` | `Preservation` | P |
| Theorem 1 | `theorem1'`; per rule `lstep_preserves'`, `tstep_preserves'`; `theorem1_identified'`, `theorem1_star'` (unprimed: with the premise `MguTyped`) | `Preservation` | P\* (`Program.Ok`) |
| Corollary 1.1, Theorems 2–5 | | | — (not in Stage 1-L) |

Theorem 1 covers every rule of the step relation: R-NEWC, R-NEWF, R-EXISTS,
R-UNIFY, R-SEND, R-SEND-BLK, R-OUT, R-RECV, R-RECV-EMPTY, R-IN, R-BIND,
R-WAIT-READY, R-WAIT-SUSP, R-WAKE (three forms), R-PROC, R-QUERY, R-SEARCH,
R-ONCE-YES, R-IF-YES, R-IF-NO, R-ALL-ANS, R-ALL-DONE, R-TAB-ALL and
R-GPU-ALL (`lstep_preserves`); R-END, R-PAR, R-SPAWN, and R-ERROR with its
raising rules R-UNIFY-FAIL, R-WAIT-ERR, R-ONCE-NO, R-ALL-FAIL, R-TAB-FAIL
and R-GPU-FAIL (`tstep_preserves`); R-HALT with `✓` and `δ` (`theorem1`).
The frame lemmas (`WTW.update_task`, `update_mbox`, `bind_fut`,
`remove_poison`, `split_task`, `new_chan`, `new_fut`) and the typing lemma of
each rule (`typed_ex_step`, `typed_unify_step`, `typed_value_step`,
`typed_answer_step`, `typed_all_done`, `typed_bulk_all`, `typed_proc_step`)
are in `PresAux`.

### §4.5, regression cases

All of R1–R25 are checked examples, in `Regression` (static layer) and
`RegressionDyn` (dynamic layer), each before the proofs that depend on it.
R25 is checked as far as the development states it: `⟦int::div⟧` has no
tuple `(1, 0, v)`, `int::div(1, 0, ·)` has no completion, and the traversal
of `p25(x)` is exhausted without an answer (`trav_p25`). Its first column,
"no `p(v)` is in `M_{Cls,Δ}`", is about the least model of §3.4, which the
development does not define (Theorem 5 is outside Stage 1-L). R23 is checked
as: both instances type the call ((query)), the completion `(0)` is typed at
the `−` position of both ((B4)), and S-BUILTIN gives the call exactly one
successor, which no instance enters. R24 is checked as: the single child of
`ord::lt(1, 2)` is `⟨r, G⟩`, and `ord::lt(2, 1)` has no child.

## Hypotheses and readings made explicit

"States": the specification says it in the statement or its proof.
"Convention": it follows from a convention of the specification (α-renaming,
well-formed judgments, identification of tasks up to renaming).
"Silent": the specification does not say it.

### Static layer (steps 1–3)

| Reading or hypothesis | Where | Specification |
| --- | --- | --- |
| Well-formedness of a judgment (`O ⊆ dom Γ`, `dom Γ ∩ pv(Π) = ∅`) is a separate predicate `WF`, not part of `Typed`; each lemma has a companion `…_wf` that the result is well-formed | `WF`; `lemma1_wf`, `lemma2_i_wf`, `lemma3_wf`, `lemma4_i_wf` | Convention (§2.1: every judgment is well-formed) |
| The scope conditions of Lemma 2(ii) on the continuation (`O_P ⊆ dom Γ`, free value variables in `dom Γ`) are not hypotheses of `lemma2_ii`: the raw judgment is derivable without them, and they are exactly what makes the conclusion well-formed (R9 is checked that way) | `lemma2_ii` | States them as hypotheses; unnecessary for the raw typing statement |
| "Normal exits" are an inductive relation on the body and its entry contexts (`Exit`, `PExit`), not the leaves of one derivation; the `_strong` forms let the continuation assume the body's obligation ground at the exit | `lemma2_ii`, `lemma2_ii_strong`, `lemma2p_p`, `lemma2p_p_strong` | States (exits in the statement; the ground obligation at the exit in the sketch) |
| The capability substitution is injective on the whole of `dom Π` and compatible with `Γ` (`CapSubstFor`), its image is `PCtx.IsImage`, and the binders of `B` are apart from the image | `lemma2_i` | States (R22); binder freshness by convention |
| In Lemma 4(iv), injectivity of the promise substitution is derived from the premise of (proc) that the promise actuals are pairwise distinct | `paramCSubst_inj`, `lemma4_iv` | States (sketch of Theorem 1) |
| "Fresh variant" in Lemma 4(iv) is three premises: parameters apart from `Γ` and `pv(Π)`; value binders of `B` apart from `Γ`, `pv(Π)` and the binders of `P`; bound names of `B` apart from `Δ`, `Π` and the bound names of `P` | `lemma4_iv` (`hys`, `hbv`, `hbn`) | States "fresh variant" and the ▹ side conditions of §1.7; the mechanization spells them out |
| `Δ` is a world: `World D Δ := D.ext.Le Δ`. Finiteness of `Δ` is not a hypothesis of (iv); it enters only through the existence of a variant satisfying the freshness premises (R7) | `lemma4_iv` | States |
| Lemma 4(ii): "extended by variables not occurring in `P`" is read as "not bound in `P`". A new variable cannot be free in `P`, because the free variables of `P` are in `dom Γ` | `lemma4_ii` (`hbv`), `lemma4_ii_names` (`hbn`) | States; the two readings agree for a typed `P` |
| Lemma 3: the binders of `B` are apart from the extended context `Γ` (the variables of `t` included) | `lemma3` (`hbv`) | Convention (§2.1, freshness by α-renaming) |
| Lemma 4(i): the value binders of `P` are apart from `dom Γ'` | `lemma4_i` (`P.BindersApart Γ'`) | States (capture-avoiding convention in the definition of a realization; R11) |
| Lemma 4(i) is proved from one general substitution statement (`Typed.subst_gen`) and not by the three-step bridge through Lemma 1 | `SubstLemma` | A different proof of the same statement |
| Lemma 9: the hypothesis "`v` is ground" is not needed; a term typed in the empty context is variable-free | `lemma9_ch`, `lemma9_fut`, `lemma9_set` | States it; unnecessary |

### Dynamic layer (step 4)

| Reading or hypothesis | Where | Specification |
| --- | --- | --- |
| `MguTyped D`: the mgu of terms typed at the same types is type-preserving, (A3). A premise of the unprimed statements of Lemma 5, of the unifier instances of Lemma 4(iii) and of Theorem 1, and **proved**: `mguTyped` (`Unify`); each of those statements has a primed form without it. Together with the mgu convention (`IsMgu.dom`, `IsMgu.rng`) it gives admissibility, `IsMgu.admissible'`. Proof: a Martelli–Montanari induction constructs one mgu whose bindings are made between terms of one type, and `TyPres.of_mgu` transfers type preservation to every `IsMgu` of the problem (the two mgus are instances of each other, and `θ` sends each residual variable of the constructed mgu to a variable of the same type) | `ConfigTyping`, `Unify` | States, by reference to "the standard argument for many-sorted unification" (§4.2, after (A3)). The term language is not literally many-sorted (the empty set value has every set type). The proof never needs the type of a term to be unique: its invariant (`TyEq`) gives each equation *some* common type, and the only uniqueness used is that of a variable's type in `Γ`, so the empty set value needs no special case |
| `MguExists`: unifiable terms have an mgu. **Proved**: `mguExists` (`SearchProgress`), from `exists_mgu` (`Unify`) for lists of terms. Set values are decomposed like constructor terms of their length; the occurs check is a size argument (`Term.occurs_no_unifier`) | `SearchProgress`, `Unify` | Convention (the mgu convention before Lemma 1; §1.7, occurs-check unification) |
| `IsMgu θ t̄ ū`: unifier; `θσ = σ` for every unifier `σ`; domain and range variables among those of the problem; range apart from the domain | `Dynamic` | States (convention before Lemma 1) |
| `Program.Ok`: environment names are channels and finitely many; every clause *variant* is well-typed; `ext(p)` consists of typed tuples of constants; the table of built-ins satisfies (B1)–(B4) (`BuiltinsOk`, see "Built-ins" below). Clause variants are parameters of `Program` (`predVariants`, `procVariant`), so "a variant of a well-typed clause is well-typed" is assumed and not derived | `ConfigTyping` | Standing hypotheses of §4; invariance of typing under renaming is a convention (§2.1, used in the proof of Lemma 4(i)); (B1)–(B4) are conditions that §1.8 states for its table |
| Tasks are raw representatives. R-NEWC and R-NEWF allocate the binder's own name and require it unallocated and not `ν`-bound in another task; R-EXISTS and S-EXISTS rename the binder to a variable that does not occur in the task or branch; R-PROC and S-CALL take a variant apart from the task or branch, with bound names unallocated. Theorem 1 is about this step relation; that every step of the specification has such a representative (α-renaming of a task preserves its typing) is not mechanized | `LStep`, `SStep` | Convention (§3.1: tasks are identified up to renaming; "the binder can be α-renamed") |
| The search invariant is exact reachability, `Trav P p ū (Ξ, Y)`, not agreement "up to `≐`". R-QUERY, R-SEARCH and R-ALL-ANS move the status along the traversal itself, so Theorem 1 needs neither Lemma 6(a) nor Lemma 8 | `SearchInv` | States it up to `≐`; without the quotient the exact form is the one that the rules preserve |
| Theorem 1 does not use Lemma 4(iii). A task is typed under some all-`ᵘ` context (§4.1), so the proof uses Lemma 1 with (U2)/(U3) directly. The case R1 (a variable fresh for the task but not for the context) is handled by restricting the context to the variables of the task (`Typed.restrictL`) instead of choosing another representative | `PresAux` | The sketch cites Lemma 4(iii); a different proof of the same statement |
| The signature of a query is taken from the typing derivation, because a built-in has a signature for every instance of its schema (`lemma5_a_sig`) | `PresAux` | States ((query) admits any instance, §2.3); no effect on any statement |
| R-SPAWN: the new task is typed under the spawner's context, not the empty one | `tstep_preserves` | States "the empty value context"; task typing only asks for some all-`ᵘ` context |
| Lemma 5(b), "an S-rule applies", needs that unifiable terms have an mgu (`MguExists`, proved: `mguExists`) and that fresh variants exist (`VariantsExist P`, a hypothesis because clause variants are a parameter of `Program`); `lemma5_b_progress'` has only the second | `lemma5_b_progress`, `lemma5_b_progress'` | Convention (the mgu convention; §1.7 and §2.1 for fresh variants) |
| Lemma 5(c) and (e1): a node is given by its path in `Node`, a path with history by `Star (HChild P)`; (d) by `Star (Move P)` | `Search` | States |
| Lemma 4(iii-a): finiteness of `Γ'` and `Π` is a list that covers `dom Γ'` and `pv(Π)`; the premise `x' ≠ x` of R-EXISTS is not needed for the lifting | `lemma4_iiia`, `lemma4_iii_exists` | States (finite contexts, §2.1) |
| Lemma 4(iii-b), new variable: `x''` is not a promise variable, `Π(x'') = none` | `lemma4_iiib_newvar` | Convention: (iii) is about a runtime task, where `pv(Π) = ∅` (§4.2, "Mixed contexts"); the Lean statement is for an arbitrary `Π` |
| Lemma 4(iii-b), the equations `P₁ρ[x ↦ v] = P₁(ρ, x ↦ v)` and `(P₁ρ)θ = P₁(ρ ; θ)`: the binder is outside `dom Γ'` (value, new variable); the binders of `P₁` are apart from `dom Γ'` and `P₁` is typed under a context with the domain of `Γ` (unifier) | `lemma4_iiib_value`, `lemma4_iiib_newvar`, `Realizes.subst_seq` | States for the value case (R11); convention for the unifier case |
| Lemma 4(iii-b), unifier: the general form is for any continuation context with the entries of `Γ` whose ground variables have variable-free images (`Realizes.seq`); (unify) is covered whether or not a side is ground | `Realize` | States the instances |

### Built-ins (§1.8, v0.9)

| Reading or hypothesis | Where | Specification |
| --- | --- | --- |
| The table of built-ins is a **parameter**: schemas `Decls.builtinSig`, interpretations `⟦b⟧` as `Program.interp`, completions as `Program.completions`. Every result is proved for every table that satisfies (B1)–(B4); no proof has a case for a particular built-in (the case of a call of a built-in is `WM.builtin`, from (B4) alone). `member` is an instance (`member_ok`), and the fixture's table with `member`, `set::card`, `ord::lt` and `int::div` satisfies the conditions (`fixture_builtins_ok`) | `Typing`, `Dynamic`, `ConfigTyping`, `Builtin` | States the table and the conditions; the mechanization abstracts the table so that a new built-in adds no case to a proof |
| Built-in symbols and declared symbols are two constructors of `PredSym` (`builtin b`, `user p`); the reservation of `member` and of the qualified names is this separation. S-CALL is stated for `user p` only, so dispatch is disjoint by the shape of the rules | `Syntax`, `Dynamic` | States (§1.1, §3.4 "Dispatch is disjoint") |
| Schemas: types with numbered type variables (`STy`); an instance replaces every variable by a name-free type (`IsInstance`). Name-free is the complement of `Ty.HasNames`, the least fixpoint of "`ch`/`fut` reachable through set types and constructor signatures" | `Typing` | States (§1.2, §1.8) |
| (B1) is `BuiltinOk.nameFree`. (B2): the completions are a function to finite lists, and `BuiltinOk.complete` says the list holds exactly `C_b(v̄)` as defined from `⟦b⟧` (`Program.Completes`); computability is not expressed, a Lean function being the representation. (B3) holds by construction: `completions b v̄` takes no state, world, schedule or time. (B4): `⟦b⟧` and the completions take no instance, so "the same completions under every instance" holds by construction; `BuiltinOk.typed` is the other half, stated in every world `Δ` (with (B1) the world is immaterial). Only (B4) enters a proof so far (Lemma 5(b)); (B1), `complete` and `sorted` are for the statements not yet formulated (Lemma 5(e3), Lemma 6(a), Lemma 8, Theorem 5) | `ConfigTyping` | States (B1)–(B4) |
| **Canonical order of completions.** S-BUILTIN enumerates the list `P.completions b v̄` in its order. `BuiltinOk.sorted` says the list ascends strictly in `≺` of tuples (`List.Pairwise (List.Lex P.lt)`; for a strict order this makes it duplicate-free) whenever the inputs are values in the sense of §1.3 (`Program.IsValue`: set values in canonical order). The proofs about typing and preservation use membership only. `≺` is the parameter `Program.lt`; `Program.canonical` (set values, R-ALL-DONE) is now defined from it, `vs.Pairwise P.lt`, instead of being a separate abstract predicate | `Dynamic`, `ConfigTyping` | States (`w̄₁ ≺ … ≺ w̄ₖ`, tuples ordered lexicographically, §1.2) |
| "`v̄ = in(ū)` are values" in S-BUILTIN is `varsL (in(ū)) = []`. Terms of the development may list a set value in any order (typing does not ask for the canonical order, `Syntax`), so the order condition of `sorted` is stated for `IsValue` inputs and not made a premise of the rule; otherwise a typed, realized call with a set value listed out of order would have no step | `Dynamic` | States "values"; the mechanization does not identify a set value with its canonical listing |
| `in(ū)` and `out(ū)` are `pick .inp` and `pick .out` of the modes of the schema, the same for every instance (`Schema.inst_modes`); `(out(ū) = w̄) . G` is `Goal.eqs`, one equation per `−` position in order, and `G` itself for a test | `Typing`, `Dynamic` | States (§2.1 Notation, §3.4 after S-BUILTIN) |
| The fixture's `ord::lt` compares integer literals only, with the fixture's `≺` (numeric order); its `set::card` takes the length of the listed elements, which is the cardinality for a set value of §1.3 | `RegressionDyn` | A fixture, not the table of §1.8; it only has to satisfy (B1)–(B4), which `fixture_builtins_ok` checks |

None of these is, in my judgment, a gap in a statement of the
specification: in each case the specification states the condition, or it
follows from a convention the specification declares. There is therefore no
`FINDINGS.md`; nothing formulated so far has turned out false.

## Open

`StreamLog/Open.lean`, not imported by the root, holds no statement at
present. The two that stood there are proved: `mguTyped : MguTyped D`
(`Unify`) and `mguExists : MguExists` (`SearchProgress`, from `exists_mgu`
in `Unify`). The transfer of type preservation to an arbitrary `IsMgu` does
not need uniqueness of mgus up to renaming (see the `MguTyped` row above).

Not formulated: Lemma 5(e2) final instances and (e3), Lemma 6(a), the
step-for-step part of 6(b), 6(c), Lemma 8 (I2), (I3) and its second part.
They need, and the development does not have: variant equivalence `≐` on
raw goals (a renaming that also renames binders, and that raw substitution
commutes with it), concrete clause variants in place of the abstract
`predVariants`, uniqueness of mgus up to renaming, and the ordered search
tree with paths and its left-to-right order.
