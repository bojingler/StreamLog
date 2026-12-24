/-
StreamLog v0.13.12, §4.3: **Theorems 4 and 5 and Corollary 1.1 on the standing hypotheses**.

The program is `Program.spec P cls ℓ` (`Standing13.lean`): its bulk queries read `ext(p)`, and its
negated calls and aggregates have the outcomes of the traversals of the levels below. The
hypotheses are `Program.Standing13 P cls ℓ` and what each statement is about: a well-typed state, a
realized query, a finite tree, an execution. What earlier modules asked besides (`Bulk13`,
`TreeOk`, `Program.SubSearchOk`, `Program.OutcomesTyped`, `VariantsExist`) is derived here.

Theorem 4(b) and Theorem 5(a) and (b) need two things that `Program.Core13` (Theorems 1 to 3) does
not say, and that do not follow from it:

* `Program.AggSet` (§3.4): `agg(S)` is a function of the *set* `S`. The development represents `S`
  by a list; a `count` that returns the length of the list satisfies `Program.Core13`, and its
  value depends on how often a traversal yields a tuple (`RExt.aggSet_not_derivable`).
* `Decls.RelInputs` (§3.6): the `+` positions of an eligible predicate have types without names,
  because they are relation positions (`Program.Standing13.relInputs`). For `p(+ch(int))` with the
  clause `p(c) :- 0`, declared eligible, `Program.Core13` holds; `p(c)` succeeds in the search for
  a channel `c`, and `ext(p)(c)`, whose rows are name-free, is empty (`RegressionRel13.lean`).

The statements with `Program.Core13` among the hypotheses need neither; `hP.toCore13` gives it
for `hP : Program.Standing13`. `RegressionExt.lean` has a program that satisfies all of it.

* `theorem4_a_v13`, `theorem4_b_v13`, `theorem4_c_v13`, `theorem4_c_continuation_v13`,
  `theorem4_c_halting_v13`; `theorem4_typed_v13` for "assume one of them is well-typed; then all
  three are", and `theorem4_b_answers_v13` for "the search ends with `A = A_fix`".
* `theorem5_a_v13`, `theorem5_b_v13` with `theorem5_b_positive_v13`, `theorem5_b_finite_v13` and
  `theorem5_b_exact_v13`; `theorem5_c_finite_v13`, `theorem5_c_infinite_v13`; `theorem5_d_all_v13`,
  `theorem5_d_all_end_v13`, `theorem5_d_first_v13`; `theorem5_e_v13`, `theorem5_e_run_v13`;
  `theorem5_f_v13`.
* `corollary1_1_v13`, `corollary1_1_every_v13`.
-/
import StreamLog.InstInv13
import StreamLog.Consumers13
import StreamLog.Theorem4v13Inst
import StreamLog.Corollary11v13
import StreamLog.Lifting13

namespace StreamLog

/-- **The `+` positions of `p` are relation positions** (§3.6), as far as Theorem 4 needs it:
their types have no names. -/
def Decls.RelInputs (D : Decls) (p : Sym) : Prop :=
  ∀ sig, D.predSig p = some sig → ∀ e, e ∈ sig → e.1 = .inp → e.2.NameFree D

/-- `𝒯` has a **divergent node** (§3.4): a node whose selected goal is a negated call or an
aggregate whose own traversal does not end. -/
def Program.HasDivergentNode (P : Program) (b₀ : Branch) : Prop :=
  ∃ π r G, Node P b₀ π (r, G) ∧ P.Divergent (r, [], G)

/-- A row typed at the types of a signature, column by column. -/
theorem TyL.at_sig {D : Decls} {Δ : NCtx} {Γ : Ctx} : ∀ {sig : List (IO × Ty)} {vs : List Term},
    TyL D Δ Γ vs (sig.map Prod.snd) → ∀ {e v}, (e, v) ∈ sig.zip vs → HasTy D Δ Γ v e.2
  | [], _, _, _, _, h => by simp at h
  | _ :: _, _, .cons hv hvs, _, _, h => by
    rw [List.zip_cons_cons, List.mem_cons] at h
    rcases h with h | h
    · cases h; exact hv
    · exact TyL.at_sig hvs h

section Derived

variable {P : Program} {cls : Sym → List (List Var × Goal)} {ℓ : Sym → Nat} {Δ : NCtx}

/-! ### What the standing hypotheses give -/

/-- The perfect model of the program of the specification is that of `P`. -/
theorem Program.spec_model (P : Program) (cls : Sym → List (List Var × Goal)) (ℓ : Sym → Nat)
    (Δ : NCtx) : PerfectModel (P.spec cls ℓ) cls Δ ℓ = PerfectModel P cls Δ ℓ := by
  unfold Program.spec Program.reference Program.leveled
  rw [PerfectModel.withOutcomes, PerfectModel.withOutcomes, PerfectModel.withExt]

/-- S-NOT and S-AGG have the outcomes of the traversals, in every world. -/
theorem Program.Core13.subSearch (h : P.Core13 cls ℓ) (Δ : NCtx) :
    (P.spec cls ℓ).SubSearchOk Δ :=
  Program.leveled_subSearchOk h.okD.base h.interp h.preds h.aggregates h.strat Δ

/-- They agree with the perfect model. -/
theorem Program.Core13.agree (h : P.Core13 cls ℓ) (hS : P.AggSet) (Δ : NCtx) :
    (P.spec cls ℓ).OutcomesAgree Δ (PerfectModel (P.spec cls ℓ) cls Δ ℓ) :=
  outcomesAgree_perfect h.wf.ok h.interp h.preds hS h.strat (h.subSearch Δ)

/-- The tree of a realized query satisfies the hypotheses of Lemmas 5 to 8. -/
theorem Program.Core13.tree (h : P.Core13 cls ℓ) {p : PredSym} {ū : List Term}
    (hq : Realized P.D Δ p ū) :
    ∃ sig, HasPredSig P.D p sig ∧ TreeOk (P.spec cls ℓ) cls Δ ū (sig.map Prod.snd)
        (rootBranch p ū) ∧
      WellModedH P.D Δ (sig.map Prod.snd) (ū, [], .call p ū .nil) := by
  obtain ⟨sig, hs, hroot⟩ := lemma5_a hq
  refine ⟨sig, hs, ⟨h.wf.ok.ok, h.preds, h.interp, hroot⟩, ?_⟩
  show WM P.D Δ (ū ++ ([] : List (Term × Ty)).map Prod.fst)
    (sig.map Prod.snd ++ ([] : List (Term × Ty)).map Prod.snd) (.call p ū .nil)
  simpa [rootBranch] using hroot.1

/-- **`ext(p)` is the perfect model at the instance of the query**: at rows of the types of the
signature, `ext(p)` of §3.6, which has no instance, holds the atoms of the model at the instance
that a call records (`PerfectModel.inst_inv`). -/
theorem Program.Core13.ext_iff (h : P.Core13 cls ℓ) {q : Ref}
    (he : P.D.gpuEligible q.sym) {sig : List (IO × Ty)} (hsig : HasPredSig P.D (.user q) sig)
    {ā : List Term} (hā : TyL P.D NCtx.empty Ctx.empty ā (sig.map Prod.snd)) :
    P.ExtOf cls ℓ q.sym ā ↔ PerfectModel P cls NCtx.empty ℓ q ā := by
  obtain ⟨ρ, F⟩ := h.flat _ he
  obtain ⟨sig₀, h₀, hi, rfl⟩ := hsig
  obtain ⟨sig₁, h₁, hc⟩ := F.sig _ .refl
  rw [h₀] at h₁
  cases h₁
  rw [Schema.inst_of_closed hc] at hā
  have hl : ā.length = sig₀.length := by simpa using hā.length
  have hin : InpVW P.D NCtx.empty sig₀ ā := by
    intro e v hev _
    have hty := hā.at_sig hev
    exact ⟨fun z hz => hty.vars_dom z hz rfl, hty⟩
  have hinv := fun s s' hs hs' => PerfectModel.inst_inv h.clauses h.dataWF h.builtins h.aggregates
    h.strat (root := q.sym) F.sig (Δ := NCtx.empty) (ℓ q.sym + 1) q.sym .refl (Nat.lt_succ_self _)
    s s' sig₀ ā hs hs' h₀ hl hin
  constructor
  · rintro ⟨_, sig', hsig', _, _, hm⟩
    exact hinv _ _ instSubst_id hi hm
  · intro hm
    exact ⟨he, sig₀, h₀, hl, hin, hinv _ _ hi instSubst_id hm⟩

/-- The `+` positions of an eligible predicate are relation positions, and row types are
name-free (§3.6). -/
theorem Program.Standing13.relInputs (h : P.Standing13 cls ℓ) {p : Sym}
    (he : P.D.gpuEligible p) : P.D.RelInputs p := by
  intro sig hs e hem hio
  obtain ⟨ρ, F⟩ := h.eligible p he
  obtain ⟨sig', hs', hF⟩ := F.sig p .refl
  rw [hs] at hs'
  cases hs'
  obtain ⟨τ, e₁, _, hn, _⟩ := (hF e hem).2 hio
  rw [e₁]
  exact hn.set

/-- **The hypotheses of `Theorem4v13Inst`** for the program of the specification. -/
theorem Program.Standing13.bulk (h : P.Standing13 cls ℓ) {q : Ref}
    (he : P.D.gpuEligible q.sym) :
    Bulk13 (P.spec cls ℓ) cls ℓ q where
  clauses := h.wf.ok
  variants := h.preds
  ground := h.interp
  outcomes := h.wf.outcomes
  aggSet := h.aggSet
  aggValues := h.aggregates
  strat := h.strat
  subSearch := h.subSearch
  eligible := he
  inputs := by
    rintro sig ⟨sig₀, h₀, _, rfl⟩ e hem hio
    obtain ⟨ρ, F⟩ := h.flat _ he
    obtain ⟨sig₁, h₁, hc⟩ := F.sig _ .refl
    have h₀' : P.D.predSig q.sym = some sig₀ := h₀
    rw [h₀'] at h₁
    cases h₁
    rw [Schema.inst_of_closed hc] at hem
    exact h.relInputs he _ h₀' e hem hio
  ext := fun sig hsig ā hā => by
    rw [Program.spec_model]
    exact h.ext_iff he hsig hā

end Derived

/-! ### Theorem 4 -/

section Theorem4

variable {P : Program} {cls : Sym → List (List Var × Goal)} {ℓ : Sym → Nat} {Δ : NCtx}
  {S : State13} {i : Ident} {k₀ k : AllKind} {d t : Term} {q : Ref} {ū : List Term} {Q : Proc}

/-- **Theorem 4, "assume one of them is well-typed; then all three are, under the same `Δ`".** -/
theorem theorem4_typed_v13 (he : P.D.gpuEligible q.sym)
    (hw : WT13 (P.spec cls ℓ) Δ (S.des i k₀ d t q ū Q)) (k : AllKind) :
    WT13 (P.spec cls ℓ) Δ (S.des i k d t q ū Q) :=
  wt_des_iff (P := P.spec cls ℓ) he S i k₀ k hw

/-- **Theorem 4(a) (transparency)** of v0.13: `S_gpu ∼ S_tab`. No hypothesis is needed, on the
program or on the state. -/
theorem theorem4_a_v13 (P : Program) (cls : Sym → List (List Var × Goal)) (ℓ : Sym → Nat)
    (S : State13) (i : Ident) (d t : Term) (q : Ref) (ū : List Term) (Q : Proc) :
    Bisimilar (CStep (P.spec cls ℓ)) (CStep (P.spec cls ℓ)) (some (S.des i .gpu d t q ū Q))
      (some (S.des i .tabled d t q ū Q)) :=
  theorem4_a_13 _ S i d t q ū Q

/-- **Theorem 4(b), the answers.** A search of the designated task that comes to the empty stack
has collected `A = A_fix`: exactly the `tη` with `ā` a row of `ext(q)` and `η = mgu(ū, ā)`. -/
theorem theorem4_b_answers_v13 (hP : P.Standing13 cls ℓ)
    (he : P.D.gpuEligible q.sym)
    (hw : WT13 (P.spec cls ℓ) Δ (S.des i k₀ d t q ū Q)) {A : List Term}
    (hA : Star (SearchStep13 (P.spec cls ℓ) (.act (.all .dfs d t (.user q) ū) Q))
      ([rootBranch (.user q) ū], []) ([], A)) :
    ∀ v, v ∈ A ↔ ∃ ā η, P.ExtOf cls ℓ q.sym ā ∧ IsMgu η ū ā ∧ v = t.subst η := by
  rw [searchStep13_eq] at hA
  exact des_collects (hP.bulk he) hw hA

/-- **Theorem 4(b)** of v0.13: if the depth-first search for the query terminates, `S_all ≈ S_tab`
and `S_all ≈ S_gpu` (`k` is `tabled` or `gpu`), and so the traces agree, outcome labels
included. One of the three states is well-typed (`k₀` says which). -/
theorem theorem4_b_v13 (hP : P.Standing13 cls ℓ) (he : P.D.gpuEligible q.sym)
    (hk : k ≠ .dfs)
    (hw : WT13 (P.spec cls ℓ) Δ (S.des i k₀ d t q ū Q))
    (hfin : FiniteAt (P.spec cls ℓ) (rootBranch (.user q) ū) []) :
    WBisimilar (CStep (P.spec cls ℓ)) (CStep (P.spec cls ℓ)) (some (S.des i .dfs d t q ū Q))
        (some (S.des i k d t q ū Q)) ∧
      TraceEq (CStep (P.spec cls ℓ)) (CStep (P.spec cls ℓ)) (some (S.des i .dfs d t q ū Q))
        (some (S.des i k d t q ū Q)) :=
  theorem4_b_13 (hP.bulk he) hk hw hfin

/-- **Theorem 4(c)** of v0.13: if the depth-first search for the query diverges, `S_all ≈ S_Ω`,
so `Tr(S_all) = Tr(S_Ω)`, and every trace of `S_Ω` is one of `S_tab` and of `S_gpu`. -/
theorem theorem4_c_v13 (hP : P.Core13 cls ℓ) (he : P.D.gpuEligible q.sym)
    (hw : WT13 (P.spec cls ℓ) Δ (S.des i k₀ d t q ū Q))
    (hinf : ¬ FiniteAt (P.spec cls ℓ) (rootBranch (.user q) ū) []) :
    WBisimilar (CStep (P.spec cls ℓ)) (OStep (P.spec cls ℓ) i) (some (S.des i .dfs d t q ū Q))
        (.omega (S.des i .dfs d t q ū Q)) ∧
      TraceEq (CStep (P.spec cls ℓ)) (OStep (P.spec cls ℓ) i) (some (S.des i .dfs d t q ū Q))
        (.omega (S.des i .dfs d t q ū Q)) ∧
      ∀ k w, Tr (OStep (P.spec cls ℓ) i) (.omega (S.des i .dfs d t q ū Q)) w →
        Tr (CStep (P.spec cls ℓ)) (some (S.des i k d t q ū Q)) w := by
  obtain ⟨Γ, Γ₁, hU, hq⟩ := des_query hw
  obtain ⟨_, _, ht, _⟩ := hP.tree ⟨Γ, Γ₁, hU, hq⟩
  have hG := des_good (P := P.spec cls ℓ) he hw
  have hB := theorem4_c_13_core hP.wf.ok.ok hP.wf.outcomes ht hinf S i hG
  exact ⟨hB, hB.traceEq, fun k w hx =>
    theorem4_c_13_traces_core hP.wf.ok.ok hP.wf.outcomes ht hinf k S i hG ((hB.traceEq w).2 hx)⟩

/-- **Theorem 4(c), the designated task never reaches its continuation**: after every execution
from `S_all` it is at its query, before or in its search, or the execution contains the R-KILL
step of the task, in a state where its group is marked. -/
theorem theorem4_c_continuation_v13 (hP : P.Core13 cls ℓ)
    (he : P.D.gpuEligible q.sym) (hw : WT13 (P.spec cls ℓ) Δ (S.des i k₀ d t q ū Q))
    (hinf : ¬ FiniteAt (P.spec cls ℓ) (rootBranch (.user q) ū) []) {w : List Label13}
    {o : Option State13} (hx : Run (CStep (P.spec cls ℓ)) (some (S.des i .dfs d t q ū Q)) w o) :
    (∃ S₁ st, o = some S₁ ∧ S₁.T i = some ⟨.act (.all .dfs d t (.user q) ū) Q, st⟩ ∧
        DesSt (P.spec cls ℓ) d t q ū Q st) ∨
      ∃ S₁ w₁ w₂, Run (CStep (P.spec cls ℓ)) (some (S.des i .dfs d t q ū Q)) w₁ (some S₁) ∧
        (∃ st, S₁.T i = some ⟨.act (.all .dfs d t (.user q) ū) Q, st⟩ ∧
          DesSt (P.spec cls ℓ) d t q ū Q st) ∧
        Doomed S₁ i ∧
        Run (CStep (P.spec cls ℓ))
          (some (settle (S₁.killed i (.act (.all .dfs d t (.user q) ū) Q)))) w₂ o ∧
        w = w₁ ++ w₂ := by
  obtain ⟨Γ, Γ₁, hU, hq⟩ := des_query hw
  obtain ⟨_, _, ht, _⟩ := hP.tree ⟨Γ, Γ₁, hU, hq⟩
  exact theorem4_c_13_no_continuation hP.wf.ok.ok hP.wf.outcomes ht hinf S i
    (des_good (P := P.spec cls ℓ) he hw) hx

/-- **Theorem 4(c), halting**, for a designated task in no group (`grp i = ⊤`): after every
execution from `S_all` it is still at its query and the program cannot halt; no trace of `S_all`
or `S_Ω` has an outcome label; and if `S_tab` (or `S_gpu`) can halt, then `S_all ≉ₜᵣ S_tab`. -/
theorem theorem4_c_halting_v13 (hP : P.Core13 cls ℓ)
    (he : P.D.gpuEligible q.sym) (hw : WT13 (P.spec cls ℓ) Δ (S.des i k₀ d t q ū Q))
    (hinf : ¬ FiniteAt (P.spec cls ℓ) (rootBranch (.user q) ū) []) (hg : S.grp i = none) :
    (∀ w o, Run (CStep (P.spec cls ℓ)) (some (S.des i .dfs d t q ū Q)) w o → ∃ S₁, o = some S₁ ∧
        (∃ st, S₁.T i = some ⟨.act (.all .dfs d t (.user q) ū) Q, st⟩ ∧
          DesSt (P.spec cls ℓ) d t q ū Q st) ∧ ∀ l, ¬ Step13 (P.spec cls ℓ) S₁ l none) ∧
      (∀ w, Tr (CStep (P.spec cls ℓ)) (some (S.des i .dfs d t q ū Q)) w → .ok ∉ w ∧ .dead ∉ w) ∧
      (∀ w, Tr (OStep (P.spec cls ℓ) i) (.omega (S.des i .dfs d t q ū Q)) w →
        .ok ∉ w ∧ .dead ∉ w) ∧
      ∀ k w, Tr (CStep (P.spec cls ℓ)) (some (S.des i k d t q ū Q)) w → (.ok ∈ w ∨ .dead ∈ w) →
        ¬ TraceEq (CStep (P.spec cls ℓ)) (CStep (P.spec cls ℓ)) (some (S.des i .dfs d t q ū Q))
          (some (S.des i k d t q ū Q)) := by
  obtain ⟨Γ, Γ₁, hU, hq⟩ := des_query hw
  obtain ⟨_, _, ht, _⟩ := hP.tree ⟨Γ, Γ₁, hU, hq⟩
  have hG := des_good (P := P.spec cls ℓ) he hw
  have hB := theorem4_c_13_core hP.wf.ok.ok hP.wf.outcomes ht hinf S i hG
  have hno : ∀ w, Tr (CStep (P.spec cls ℓ)) (some (S.des i .dfs d t q ū Q)) w →
      .ok ∉ w ∧ .dead ∉ w := fun w ⟨_, hx⟩ =>
    (theorem4_c_13_no_outcome hP.wf.ok.ok hP.wf.outcomes ht hinf S i hG hg hx).2
  exact ⟨fun w o hx =>
      (theorem4_c_13_no_outcome hP.wf.ok.ok hP.wf.outcomes ht hinf S i hG hg hx).1,
    hno, fun w hx => hno w ((hB.traceEq w).2 hx), fun k w hx hh =>
    theorem4_c_13_strict hP.wf.ok.ok hP.wf.outcomes ht hinf k S i hG hg hx hh⟩

end Theorem4

/-! ### Theorem 5 -/

section Theorem5

variable {P : Program} {cls : Sym → List (List Var × Goal)} {ℓ : Sym → Nat} {Δ : NCtx}
  {p : PredSym} {ū : List Term}

/-- An atom of the perfect model has a ground proof as a query. -/
theorem query_of_atomIn {P : Program} (hs : Stratified cls ℓ) {sig : List (IO × Ty)}
    (hsig : HasPredSig P.D p sig) (hl : ū.length = sig.length) {γ : Subst}
    (hγ : P.AtomIn (PerfectModel P cls Δ ℓ) p (Term.substL γ ū)) :
    Derives (P.withModel (PerfectModel P cls Δ ℓ)) cls (WVal P Δ) γ (.call p ū .nil) := by
  cases p with
  | user r => exact ((PerfectModel.fixpoint hs r _).1 hγ).query
  | builtin b =>
    obtain ⟨sch, hsch, σ, _, rfl⟩ := hsig
    exact .builtin hsch ⟨_, hγ, by rw [Term.length_substL, hl]; simp [Schema.inst], rfl, rfl⟩ .nil

theorem Realized.length {D : Decls} (hq : Realized D Δ p ū) {sig : List (IO × Ty)}
    (hsig : HasPredSig D p sig) : ū.length = sig.length := by
  obtain ⟨Γ, Γ₁, _, sig', hs', ha, _⟩ := hq
  rw [← ha.length_eq]
  cases p with
  | builtin b =>
    obtain ⟨sch, h, _, _, rfl⟩ := hsig
    obtain ⟨sch', h', _, _, rfl⟩ := hs'
    rw [h] at h'; cases h'
    simp [Schema.inst]
  | user r =>
    obtain ⟨sch, h, _, rfl⟩ := hsig
    obtain ⟨sch', h', _, rfl⟩ := hs'
    rw [h] at h'; cases h'
    rfl

/-- **Theorem 5(a) (soundness)** of v0.13. Let `p(ū)` be realized under `Δ`, and `η` the answer
substitution of a success leaf of its tree. Then `ūη` has no variables, so `p(ū)η` is its only
ground instance, and it is in `M_{Cls,Δ}`. -/
theorem theorem5_a_v13 (hP : P.Standing13 cls ℓ) (hq : Realized P.D Δ p ū)
    {π : List Nat} {η : Subst} (ha : AnswerAt (P.spec cls ℓ) (rootBranch p ū) ū π η) :
    (∀ z, z ∉ Term.varsL (Term.substL η ū)) ∧
      P.AtomIn (PerfectModel P cls Δ ℓ) p (Term.substL η ū) := by
  obtain ⟨sig, hsig, ht, hroot⟩ := hP.tree hq
  obtain ⟨r, hn, hη⟩ := ha
  have hg := (theorem5_a_tree hP.wf.ok hP.interp hroot hn).1
  have hm := atomIn_of_leaf hP.wf.ok hP.interp hP.aggSet hP.strat hroot
    ((hP.agree hP.aggSet Δ).at _) hn
  rw [Program.spec_model] at hm
  rw [hη.unif, Term.substL_of_ground hg]
  exact ⟨hg, hm⟩

/-- A success leaf with the answer `ūγ` has an answer substitution that is `γ` on `vars(ū)`. -/
theorem answerAt_of_leaf (hP : P.Core13 cls ℓ) (hq : Realized P.D Δ p ū) {γ : Subst}
    {b' : HBranch} (hs : Star (HChild (P.spec cls ℓ)) (ū, [], .call p ū .nil) b')
    (hnil : b'.2.2 = .nil) (hr : b'.1 = Term.substL γ ū) :
    ∃ π η, AnswerAt (P.spec cls ℓ) (rootBranch p ū) ū π η ∧
      ∀ x, x ∈ Term.varsL ū → η.app x = γ.app x := by
  obtain ⟨sig, _, _, hroot⟩ := hP.tree hq
  obtain ⟨π, hn⟩ := Star.node hs
  rw [hnil, hr] at hn
  have hg := (theorem5_a_tree hP.wf.ok hP.interp hroot hn).1
  obtain ⟨η, hη⟩ := exists_mgu (ts := ū) (us := Term.substL γ ū)
    ⟨γ, by rw [Term.substL_of_ground hg]⟩
  refine ⟨π, η, ⟨_, hn, hη⟩, Term.app_eq_of_substL_eq ū ?_⟩
  rw [hη.unif, Term.substL_of_ground hg]

/-- **Theorem 5(b) (completeness, up to divergent nodes)** of v0.13. If `p(ū)γ ∈ M_{Cls,Δ}`, there
is an answer substitution `η` of a success leaf that is `γ` on `vars(ū)` (so it is more general
than `γ` there), or the tree has a divergent node. -/
theorem theorem5_b_v13 (hP : P.Standing13 cls ℓ) (hq : Realized P.D Δ p ū)
    {γ : Subst} (hγ : P.AtomIn (PerfectModel P cls Δ ℓ) p (Term.substL γ ū)) :
    (∃ π η, AnswerAt (P.spec cls ℓ) (rootBranch p ū) ū π η ∧
        ∀ x, x ∈ Term.varsL ū → η.app x = γ.app x) ∨
      (P.spec cls ℓ).HasDivergentNode (rootBranch p ū) := by
  obtain ⟨sig, hsig, _, hroot⟩ := hP.tree hq
  have hd := query_of_atomIn (P := P.spec cls ℓ) (Δ := Δ) hP.strat hsig (hq.length hsig) (γ := γ)
    (by rw [Program.spec_model]; exact hγ)
  rcases theorem5_b_perfect hP.wf.ok hP.interp hP.preds (hP.agree hP.aggSet Δ) hP.aggSet hroot
    hd with
    ⟨b', hs, hnil, hr⟩ | ⟨b', hs, hdiv⟩
  · exact .inl (answerAt_of_leaf hP.toCore13 hq hs hnil hr)
  · obtain ⟨π, hn⟩ := Star.node hs
    exact .inr ⟨π, _, _, hn, hdiv⟩

/-- **What a divergent node is** (§3.4), for the program of the specification: a node whose
selected goal is a negated call `¬q(v̄)`, with `v̄` ground, whose traversal is infinite and yields
nothing, or an aggregate over `q(ē)` whose traversal is infinite. -/
theorem divergentNode_v13 (hP : P.Core13 cls ℓ) (hq : Realized P.D Δ p ū)
    (h : (P.spec cls ℓ).HasDivergentNode (rootBranch p ū)) :
    ∃ π r, (∃ q vs G, Node (P.spec cls ℓ) (rootBranch p ū) π (r, .neg q vs G) ∧
        Term.varsL vs = [] ∧ ∀ c, Trav (P.spec cls ℓ) q vs c → c.1 ≠ [] ∧ c.2 = []) ∨
      ∃ k d zs q es G, Node (P.spec cls ℓ) (rootBranch p ū) π (r, .agg k d zs q es G) ∧
        ∀ c, Trav (P.spec cls ℓ) q es c → c.1 ≠ [] := by
  obtain ⟨_, _, ht, _⟩ := hP.tree hq
  obtain ⟨π, r, G, hn, hd⟩ := h
  have hwm := (lemma5_c' ht.ok ht.root hn).1
  obtain ⟨O, Γ, hU, hty, _⟩ := hwm
  refine ⟨π, r, ?_⟩
  cases G with
  | nil => exact hd.elim
  | unify => exact hd.elim
  | call => exact hd.elim
  | ex => exact hd.elim
  | neg q vs G =>
    obtain ⟨hv, hinf⟩ := hd
    cases hty with
    | neg hQ _ _ => exact .inl ⟨q, vs, G, hn, hv, (hP.subSearch Δ).infinite hQ hv hinf⟩
  | agg k d zs q es G =>
    obtain ⟨hz, hinf⟩ := hd
    cases hty with
    | agg hfr hnd hQ _ htg _ _ _ =>
      exact .inr ⟨k, d, zs, q, es, G, hn, (hP.subSearch Δ).collectsInfinite hQ hnd hfr htg hz hinf⟩

/-- **Theorem 5(b), a finite tree**: completeness has no second alternative. -/
theorem theorem5_b_finite_v13 (hP : P.Standing13 cls ℓ) (hq : Realized P.D Δ p ū)
    (hfin : FiniteAt (P.spec cls ℓ) (rootBranch p ū) []) {γ : Subst}
    (hγ : P.AtomIn (PerfectModel P cls Δ ℓ) p (Term.substL γ ū)) :
    ∃ π η, AnswerAt (P.spec cls ℓ) (rootBranch p ū) ū π η ∧
      ∀ x, x ∈ Term.varsL ū → η.app x = γ.app x := by
  obtain ⟨sig, hsig, _, hroot⟩ := hP.tree hq
  have hd := query_of_atomIn (P := P.spec cls ℓ) (Δ := Δ) hP.strat hsig (hq.length hsig) (γ := γ)
    (by rw [Program.spec_model]; exact hγ)
  obtain ⟨b', hs, hnil, hr⟩ := theorem5_b_perfect_finite hP.wf.ok hP.interp hP.preds
    ((hP.agree hP.aggSet Δ).at _) hP.aggSet hroot hfin hd
  exact answerAt_of_leaf hP.toCore13 hq hs hnil hr

/-- **Theorem 5(b), a finite tree, exactly**: `Ans(p(ū))` is the set of the `γ`, on `vars(ū)`,
with `p(ū)γ ∈ M_{Cls,Δ}`. -/
theorem theorem5_b_exact_v13 (hP : P.Standing13 cls ℓ) (hq : Realized P.D Δ p ū)
    (hfin : FiniteAt (P.spec cls ℓ) (rootBranch p ū) []) (γ : Subst) :
    P.AtomIn (PerfectModel P cls Δ ℓ) p (Term.substL γ ū) ↔
      ∃ π η, AnswerAt (P.spec cls ℓ) (rootBranch p ū) ū π η ∧
        ∀ x, x ∈ Term.varsL ū → η.app x = γ.app x := by
  refine ⟨theorem5_b_finite_v13 hP hq hfin, ?_⟩
  rintro ⟨π, η, ha, he⟩
  rw [← Term.substL_congr ū he]
  exact (theorem5_a_v13 hP hq ha).2

/-- **Theorem 5(b) without negated calls and aggregates**: completeness is unconditional. The
model is then the least model of the clauses (`PerfectModel.positive`), and `Program.AggSet` is
not needed. -/
theorem theorem5_b_positive_v13 (hP : P.Core13 cls ℓ)
    (hpos : ∀ q c, c ∈ cls q → c.2.Positive) (hq : Realized P.D Δ p ū) {γ : Subst}
    (hγ : P.AtomIn (PerfectModel P cls Δ ℓ) p (Term.substL γ ū)) :
    ∃ π η, AnswerAt (P.spec cls ℓ) (rootBranch p ū) ū π η ∧
      ∀ x, x ∈ Term.varsL ū → η.app x = γ.app x := by
  obtain ⟨sig, hsig, _, hroot⟩ := hP.tree hq
  have hd := query_of_atomIn (P := P.spec cls ℓ) (Δ := Δ) hP.strat hsig (hq.length hsig) (γ := γ)
    (by rw [Program.spec_model]; exact hγ)
  have hd' := (Derives.withModel_positive hpos (G := .call p ū .nil)
    (by cases p <;> trivial)).1 hd
  obtain ⟨π, η, ha, he⟩ := theorem5_b_tree hP.wf.ok hP.interp hP.preds hroot hd'
  exact ⟨π, η, ha, Term.app_eq_of_substL_eq ū he⟩

/-- **Theorem 5(c), a finite tree**: the traversal ends in `([], Y)`, where `Y` lists the answer
substitutions of all success leaves in left-to-right order, one entry per leaf. -/
theorem theorem5_c_finite_v13 (hP : P.Core13 cls ℓ) (hq : Realized P.D Δ p ū)
    (hfin : FiniteAt (P.spec cls ℓ) (rootBranch p ū) []) :
    ∃ A : List (List Nat × Subst), Trav (P.spec cls ℓ) p ū ([], A.map Prod.snd) ∧
      (A.map Prod.fst).Pairwise PathLeft ∧
      (∀ e, e ∈ A → AnswerAt (P.spec cls ℓ) (rootBranch p ū) ū e.1 e.2) ∧
      ∀ l, l ∈ A.map Prod.fst ↔ IsLeaf (P.spec cls ℓ) (rootBranch p ū) l := by
  obtain ⟨_, _, ht, _⟩ := hP.tree hq
  obtain ⟨A, h₁, h₂⟩ := lemma8_finite_root ht hfin
  exact ⟨A, h₁, h₂.order, h₂.answerAt, fun l => (h₂.leaves l).trans (and_iff_left trivial)⟩

/-- **Theorem 5(c), an infinite tree**: it has a leftmost infinite branch; the traversal is
infinite and never reaches an empty stack; every answer that it yields is the answer of a success
leaf to the left of that branch, in left-to-right order; and every such leaf is yielded after
finitely many steps. -/
theorem theorem5_c_infinite_v13 (hP : P.Core13 cls ℓ) (hq : Realized P.D Δ p ū)
    (hinf : ¬ FiniteAt (P.spec cls ℓ) (rootBranch p ū) []) :
    (∀ n, ∃ π, π.length = n ∧ OnLeftmost (P.spec cls ℓ) (rootBranch p ū) π) ∧
    (∀ π π', OnLeftmost (P.spec cls ℓ) (rootBranch p ū) π →
      OnLeftmost (P.spec cls ℓ) (rootBranch p ū) π' → (∃ τ, π' = π ++ τ) ∨ ∃ τ, π = π' ++ τ) ∧
    (∀ c, Trav (P.spec cls ℓ) p ū c → c.1 ≠ [] ∧ ∃ c', DStep (P.spec cls ℓ) ū c c') ∧
    (∀ c, Trav (P.spec cls ℓ) p ū c → ∃ A : List (List Nat × Subst), A.map Prod.snd = c.2 ∧
      (A.map Prod.fst).Pairwise PathLeft ∧
      ∀ e, e ∈ A → AnswerAt (P.spec cls ℓ) (rootBranch p ū) ū e.1 e.2 ∧
        LeftOfLeftmost (P.spec cls ℓ) (rootBranch p ū) e.1 ∧
        ¬ RightOfLeftmost (P.spec cls ℓ) (rootBranch p ū) e.1) ∧
    (∀ l, IsLeaf (P.spec cls ℓ) (rootBranch p ū) l →
      LeftOfLeftmost (P.spec cls ℓ) (rootBranch p ū) l →
      ∃ c, Trav (P.spec cls ℓ) p ū c ∧ ∃ A : List (List Nat × Subst), A.map Prod.snd = c.2 ∧
        ∃ η, (l, η) ∈ A ∧ AnswerAt (P.spec cls ℓ) (rootBranch p ū) ū l η) := by
  obtain ⟨_, _, ht, _⟩ := hP.tree hq
  exact theorem5_c_infinite ht hinf

/-- **Theorem 5(d) for `all`** of v0.13. The search configurations of `all(t : p(ū))` are those of
the reference traversal with the answers projected through `t`. The task reaches the empty stack
iff the tree is finite, and then it has collected `{ tη | η ∈ Ans(p(ū)) }`; if the tree is
infinite, the search always has a next step. -/
theorem theorem5_d_all_v13 (hP : P.Core13 cls ℓ) (hq : Realized P.D Δ p ū) (d t : Term)
    (Q : Proc) :
    (∀ Ξ A, Star (SearchStep13 (P.spec cls ℓ) (.act (.all .dfs d t p ū) Q))
        ([rootBranch p ū], []) (Ξ, A) ↔
      ∃ Y, Trav (P.spec cls ℓ) p ū (Ξ, Y) ∧ A = Y.map (fun η => t.subst η)) ∧
    ((∃ A, Star (SearchStep13 (P.spec cls ℓ) (.act (.all .dfs d t p ū) Q))
        ([rootBranch p ū], []) ([], A)) ↔ FiniteAt (P.spec cls ℓ) (rootBranch p ū) []) ∧
    (∀ A, Star (SearchStep13 (P.spec cls ℓ) (.act (.all .dfs d t p ū) Q))
        ([rootBranch p ū], []) ([], A) →
      ∀ v, v ∈ A ↔ ∃ l η, AnswerAt (P.spec cls ℓ) (rootBranch p ū) ū l η ∧ v = t.subst η) ∧
    (¬ FiniteAt (P.spec cls ℓ) (rootBranch p ū) [] →
      ∀ c, Star (SearchStep13 (P.spec cls ℓ) (.act (.all .dfs d t p ū) Q))
        ([rootBranch p ū], []) c →
      c.1 ≠ [] ∧ ∃ c', SearchStep13 (P.spec cls ℓ) (.act (.all .dfs d t p ū) Q) c c') := by
  obtain ⟨_, _, ht, _⟩ := hP.tree hq
  rw [searchStep13_eq]
  exact ⟨fun _ _ => theorem5_d_all, theorem5_d_all_exhausted ht,
    fun _ hA => theorem5_d_all_set ht hA, fun hinf _ hc => theorem5_d_all_diverges ht hinf hc⟩

/-- **Theorem 5(d) for `all`, the end of the search**: on the empty stack the collected set has a
value `s`, and R-ALL-DONE applies if `s` unifies with the destination, R-ALL-FAIL if not. The
process is typed, as it is in a well-typed state. -/
theorem theorem5_d_all_end_v13 (hP : P.Core13 cls ℓ) {Γ : Ctx} {Pi : PCtx} (hU : Γ.AllU)
    {d t : Term} {Q : Proc}
    (hty : Typed P.D VSet.empty Γ Δ Pi (.act (.all .dfs d t p ū) Q)) {A : List Term}
    (hA : Star (SearchStep13 (P.spec cls ℓ) (.act (.all .dfs d t p ū) Q))
      ([rootBranch p ū], []) ([], A)) (S : State13) (others : Name → Prop) :
    ∃ s, SetOf (P.spec cls ℓ) (fun v => v ∈ A) s ∧
      ((∃ θ, IsMgu θ [d] [s] ∧ LStep13 (P.spec cls ℓ) S others
          ⟨.act (.all .dfs d t p ū) Q, .srch [] A⟩ .tau S.Φ S.M ⟨Q.subst θ, .run⟩) ∨
        (¬ Unifiable [d] [s] ∧
          Raises13 (P.spec cls ℓ) S ⟨.act (.all .dfs d t p ū) Q, .srch [] A⟩ .fail)) := by
  rw [searchStep13_eq] at hA
  obtain ⟨Y, ht, rfl⟩ := theorem5_d_all.1 hA
  obtain ⟨s, hs⟩ := allSet_exists hP.wf.ok.ok hP.wf.order hU hty ht
    (A := Y.map (fun η => t.subst η)) (fun v => by
      rw [List.mem_map]
      exact ⟨fun ⟨η, h, e⟩ => ⟨η, h, e.symm⟩, fun ⟨η, h, e⟩ => ⟨η, h, e.symm⟩⟩)
  refine ⟨s, hs, ?_⟩
  by_cases hu : Unifiable [d] [s]
  · obtain ⟨θ, hθ⟩ := mguExists d s hu
    exact .inl ⟨θ, hθ, .allDone hs hθ⟩
  · exact .inr ⟨hu, .allFail hs hu⟩

/-- **Theorem 5(d) for `once` and `if`** of v0.13. The search configurations of the task are those
of the reference traversal before its first answer.

* The YES rule takes the unifier `θ` iff `θ` is the first answer that the traversal yields; and
  the task comes to the YES rule iff the traversal yields an answer.
* The task comes to the empty stack, where the NO rule applies, iff the traversal ends with
  `Y = ε`, which is iff the tree is finite without a success leaf.
* It searches for ever iff the traversal is infinite and yields nothing. -/
theorem theorem5_d_first_v13 (hP : P.Core13 cls ℓ) (hq : Realized P.D Δ p ū) {H : Proc}
    (hH : (∃ Q, H = .act (.once p ū) Q) ∨ ∃ Q₁ Q₂, H = .ite p ū Q₁ Q₂) :
    (∀ Ξ A, Star (SearchStep13 (P.spec cls ℓ) H) ([rootBranch p ū], []) (Ξ, A) ↔
      A = [] ∧ Trav (P.spec cls ℓ) p ū (Ξ, [])) ∧
    (∀ Ξ θ, (∃ r A, Star (SearchStep13 (P.spec cls ℓ) H) ([rootBranch p ū], [])
          ((r, .nil) :: Ξ, A) ∧ IsMgu θ ū r) ↔
        ∃ Ξ₀, Trav (P.spec cls ℓ) p ū (Ξ₀, []) ∧ DStep (P.spec cls ℓ) ū (Ξ₀, []) (Ξ, [θ])) ∧
    ((∃ r Ξ A, Star (SearchStep13 (P.spec cls ℓ) H) ([rootBranch p ū], [])
          ((r, .nil) :: Ξ, A)) ↔ ∃ c, Trav (P.spec cls ℓ) p ū c ∧ c.2 ≠ []) ∧
    ((∃ A, Star (SearchStep13 (P.spec cls ℓ) H) ([rootBranch p ū], []) ([], A)) ↔
      Trav (P.spec cls ℓ) p ū ([], [])) ∧
    (Trav (P.spec cls ℓ) p ū ([], []) ↔ FiniteAt (P.spec cls ℓ) (rootBranch p ū) [] ∧
      ¬ ∃ l, IsLeaf (P.spec cls ℓ) (rootBranch p ū) l) ∧
    ((∀ c, Star (SearchStep13 (P.spec cls ℓ) H) ([rootBranch p ū], []) c →
        c.1 ≠ [] ∧ (∀ r Ξ, c.1 ≠ (r, .nil) :: Ξ) ∧ ∃ c', SearchStep13 (P.spec cls ℓ) H c c') ↔
      ¬ FiniteAt (P.spec cls ℓ) (rootBranch p ū) [] ∧
        ∀ c, Trav (P.spec cls ℓ) p ū c → c.2 = []) := by
  obtain ⟨_, _, ht, _⟩ := hP.tree hq
  rw [searchStep13_eq]
  have hno : (∃ A, Star (SearchStep (P.spec cls ℓ) H) ([rootBranch p ū], []) ([], A)) ↔
      Trav (P.spec cls ℓ) p ū ([], []) :=
    ⟨fun ⟨_, h⟩ => ((theorem5_d_first hH).1 h).2, fun h => ⟨[], (theorem5_d_first hH).2 ⟨rfl, h⟩⟩⟩
  refine ⟨fun _ _ => theorem5_d_first hH, fun _ _ => theorem5_d_first_yields hH, ⟨?_, ?_⟩, hno,
    hno.symm.trans (theorem5_d_no hH ht), theorem5_d_first_diverges hH ht⟩
  · rintro ⟨r, Ξ, A, hs⟩
    obtain ⟨_, h⟩ := (theorem5_d_first hH).1 hs
    obtain ⟨L, hL, hnodes, _⟩ := lemma8_I2 ht h
    cases L with
    | nil => cases hL
    | cons e L =>
      obtain ⟨he, -⟩ := List.cons.inj hL
      have hn := hnodes e List.mem_cons_self
      rw [he] at hn
      obtain ⟨η, hη⟩ := answer_exists ht hn
      exact ⟨_, h.tail (.yield hη), by simp⟩
  · rintro ⟨c, h, hc⟩
    obtain ⟨Ξ₀, Ξ, θ, h₀, hd⟩ := h.first hc
    obtain ⟨r, A, hs, _⟩ := (theorem5_d_first_yields hH).2 ⟨Ξ₀, h₀, hd⟩
    exact ⟨r, Ξ, A, hs⟩

/-- **Theorem 5(e) (scheduling independence)** of v0.13, one step. The step of a searching task
that is not doomed depends on nothing but the task: it is a `τ` step that rewrites the task, or,
on the empty stack, a failure with `fail`; and the task has the same step in every state in which
it is the same and not doomed. A doomed task is killed (R-KILL). Every step settles. -/
theorem theorem5_e_v13 {S S' : State13} {l : Label13} {i : Ident} {H : Proc} {Ξ : Stack}
    {A : List Term} (hi : S.T i = some ⟨H, .srch Ξ A⟩) (hs : TStep13 (P.spec cls ℓ) S l i S') :
    (¬ Doomed S i ∧ ∃ t', l = .tau ∧ S' = settle { S with T := setAt S.T i (some t') } ∧
      ∀ S₂ : State13, S₂.T i = some ⟨H, .srch Ξ A⟩ → ¬ Doomed S₂ i →
        TStep13 (P.spec cls ℓ) S₂ .tau i (settle { S₂ with T := setAt S₂.T i (some t') })) ∨
    (¬ Doomed S i ∧ Ξ = [] ∧ (l = .err .fail ∨ l = .caught .fail) ∧ S'.T i = none ∧
      ∀ S₂ : State13, S₂.T i = some ⟨H, .srch Ξ A⟩ → ¬ Doomed S₂ i →
        ∃ l₂ S₃, (l₂ = .err .fail ∨ l₂ = .caught .fail) ∧ TStep13 (P.spec cls ℓ) S₂ l₂ i S₃ ∧
          S₃.T i = none) ∨
    (Doomed S i ∧ l = .tau ∧ S'.T i = none) :=
  theorem5_e_13 hi hs

/-- **Theorem 5(e)**, every interleaving. From a state in which a task searches, let any steps
follow, of this task and of others. The task is still in its search, at a configuration that its
own search steps reach; or its search went through such configurations up to the step of its own
that ended it. With 5(d): what the search answers is what the reference traversal yields,
whatever the interleaving. -/
theorem theorem5_e_run_v13 {S S' : State13} {i : Ident} {H : Proc} {Ξ : Stack} {A : List Term}
    (hi : S.T i = some ⟨H, .srch Ξ A⟩)
    (hs : Star (fun S₁ S₂ => ∃ l j, TStep13 (P.spec cls ℓ) S₁ l j S₂) S S') :
    (∃ Ξ' A', S'.T i = some ⟨H, .srch Ξ' A'⟩ ∧
      Star (SearchStep13 (P.spec cls ℓ) H) (Ξ, A) (Ξ', A')) ∨
    ∃ S₁ l S₂ Ξ₁ A₁, Star (fun S₁ S₂ => ∃ l j, TStep13 (P.spec cls ℓ) S₁ l j S₂) S S₁ ∧
      S₁.T i = some ⟨H, .srch Ξ₁ A₁⟩ ∧ Star (SearchStep13 (P.spec cls ℓ) H) (Ξ, A) (Ξ₁, A₁) ∧
      TStep13 (P.spec cls ℓ) S₁ l i S₂ ∧ (¬ ∃ Ξ₂ A₂, S₂.T i = some ⟨H, .srch Ξ₂ A₂⟩) ∧
      Star (fun S₁ S₂ => ∃ l j, TStep13 (P.spec cls ℓ) S₁ l j S₂) S₂ S' :=
  theorem5_e_13_run hi hs

/-- **Theorem 5(f) (world independence)** of v0.13: for `Δ ⊆ Δ'` and an atom whose arguments at
the `+` positions are values of `Δ` of their types (so for every ground atom over `Val_Δ`), the
models of the two worlds agree. That the tree and its answers are the same in both worlds holds
by construction: `Node` and `AnswerAt` have no world. -/
theorem theorem5_f_v13 (hP : P.Core13 cls ℓ) {Δ' : NCtx} (hΔ : Δ.Le Δ')
    {sig : List (IO × Ty)} {vs : List Term} (hsig : HasPredSig P.D p sig)
    (hl : vs.length = sig.length) (hin : InpVW P.D Δ sig vs) :
    P.AtomIn (PerfectModel P cls Δ' ℓ) p vs ↔ P.AtomIn (PerfectModel P cls Δ ℓ) p vs := by
  cases p with
  | builtin b => exact Iff.rfl
  | user r =>
    exact theorem5_f_v12 hP.clauses hP.dataWF hP.builtins hP.aggregates hP.strat hΔ hsig hl hin

end Theorem5

/-! ### Corollary 1.1 -/

section Corollary1

variable {P : Program} {cls : Sym → List (List Var × Goal)} {ℓ : Sym → Nat} {Δ : NCtx}
  {S : State13} {Pis : Ident → PCtx} {i : Ident} {q : Ref} {es : List Actual} {Pc : Proc}
  {xs : List Var} {τs : List Ty} {Γ : Ctx} {sig : List ParamTy} {Sₙ : State13}

/-- **Corollary 1.1 (ground outputs on normal return)** of v0.13, for a tracked execution prefix
from the call `q(ē) . P` that returns, with any steps of other tasks interleaved: the outputs
are ground and typed in the world of the final state, and the return map realizes the context
after the call (`Returned13`). -/
theorem corollary1_1_v13 (hP : P.Core13 cls ℓ) (hw : WTW13 (P.spec cls ℓ) Δ S Pis)
    (hU : Γ.AllU) (hi : S.T i = some ⟨.act (.call q es) Pc, .run⟩)
    (hty : Typed P.D VSet.empty Γ Δ (Pis i) (.act (.call q es) Pc))
    (hdom : ∀ x, Γ x ≠ none ↔ x ∈ xs) (hxτ : TyL P.D Δ Γ (xs.map Term.var) τs)
    (hsig : P.D.HasProcSig q sig) {rₙ : List Term}
    (hexec : TExec13 (P.spec cls ℓ) i xs Pc S (xs.map Term.var) (.act (.call q es) .nil) Sₙ rₙ
      .nil) : Returned13 (P.spec cls ℓ) Δ Γ i xs Pc (pOuts sig es) Sₙ rₙ :=
  corollary1_1_13 hP.wf.ok.ok hP.wf.outcomes hw hU hi hty hdom hxτ hsig hexec

/-- **Corollary 1.1 for every execution** of v0.13, without the convention that the variables of a
step are fresh for the tuple: the execution has a tracked one through the same states, whose
final tuple represents the same task, and the conclusions hold for that tuple. -/
theorem corollary1_1_every_v13 (hP : P.Core13 cls ℓ) (hw : WTW13 (P.spec cls ℓ) Δ S Pis)
    (hU : Γ.AllU) (hi : S.T i = some ⟨.act (.call q es) Pc, .run⟩)
    (hty : Typed P.D VSet.empty Γ Δ (Pis i) (.act (.call q es) Pc))
    (hdom : ∀ x, Γ x ≠ none ↔ x ∈ xs) (hxτ : TyL P.D Δ Γ (xs.map Term.var) τs)
    (hsig : P.D.HasProcSig q sig) {uₙ : List Term}
    (hexec : UExec13 (P.spec cls ℓ) i xs Pc S (xs.map Term.var) (.act (.call q es) .nil) Sₙ uₙ
      .nil) :
    ∃ rₙ : List Term,
      RExec13 (P.spec cls ℓ) i xs Pc S (xs.map Term.var) (.act (.call q es) .nil) Sₙ rₙ .nil ∧
      Pc.subst (Subst.zip xs rₙ) = Pc.subst (Subst.zip xs uₙ) ∧
      Returned13 (P.spec cls ℓ) Δ Γ i xs Pc (pOuts sig es) Sₙ rₙ :=
  corollary1_1_13_every hP.wf.ok.ok hP.wf.outcomes hw hU hi hty hdom hxτ hsig hexec

end Corollary1

end StreamLog
