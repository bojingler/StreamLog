/-
# R32: the perfect model and a divergent node (§3.4, §4.5)

`pred late : −int` with `late(x) :- late(x) . 0` and `late(x) :- (x = 1) . 0`,
`pred nlate : +int` with `nlate(x) :- ¬late(x) . 0`, and the query `nlate(1)`.

`late(1)` is in the model, by the second clause, but the traversal of `late(1)` descends the
first clause forever and yields nothing. So the node `¬late(1)` is divergent, `nlate(1)` is
not in the model, and no answer is lost and none is given (§4.5, R32). The cases below check
the definitions of `Perfect.lean` on it, before the proofs of `Theorem5Perfect.lean`:

* the program is stratified, `late` at level 0 and `nlate` at level 1;
* `late(1)` is in the perfect model, `late(2)` is not (the first clause gives it no ground
  proof: it would need one of `late(2)` itself);
* so `nlate(1)` is not in it and `nlate(2)` is: the negated call is read in the level below;
* with the true outcomes (every traversal of `late` and `nlate` is infinite), the branch at
  `¬late(1)` is divergent, and it steps to itself and to nothing else;
* those outcomes agree with the perfect model (`Program.OutcomesAgree`), so the hypothesis
  of Theorem 5 for the perfect model is not vacuous. The built-ins are decided in `⟦b⟧`, and
  the other predicates, which have no clauses here, are never in the model.
-/
import StreamLog.Perfect
import StreamLog.RegressionV12

namespace StreamLog

namespace V12

namespace R32

open Fx FxD

def late : PredSym := .user (.plain "late")
def nlate : PredSym := .user (.plain "nlate")

/-- the clause parameter -/
def x : Var := 0

/-- The clauses as written. -/
def cls (q : Sym) : List (List Var × Goal) :=
  if q = "late" then [([x], .call late [.var x] .nil), ([x], .unify (.var x) (lit 1) .nil)]
  else if q = "nlate" then [([x], .neg late [.var x] .nil)]
  else []

/-- The levels of §1.6: `nlate` uses `late` negatively. -/
def ℓ (q : Sym) : Nat := if q = "nlate" then 1 else 0

theorem strat : Stratified cls ℓ := by
  intro q c hc
  by_cases h₁ : q = "late"
  · subst h₁
    simp [cls] at hc
    rcases hc with rfl | rfl <;> simp [Goal.Strat, ℓ, late, Ref.plain]
  · by_cases h₂ : q = "nlate"
    · subst h₂
      simp [cls] at hc
      subst hc
      simp [Goal.Strat, PredSym.Below, ℓ, late, Ref.plain]
    · simp [cls, h₁, h₂] at hc

/-- The declarations: the fixture's, with the two predicates. -/
def D32 : Decls :=
  { Dd with
    predSig := fun p =>
      if p = "late" then some [(.out, int)]
      else if p = "nlate" then some [(.inp, int)]
      else Dd.predSig p }

/-- The empty interpretation. -/
def none₀ : Interp := fun _ _ => False

/-- The program with the true outcomes: every traversal of `late` and of `nlate` is infinite
(each descends the first clause of `late` forever); a built-in is decided in `⟦b⟧`; the
other predicates have no clauses, so their traversals are exhausted without an answer. -/
noncomputable def P32 : Program :=
  { Pd with
    D := D32
    negates := fun q vs => match q with
      | .user r => if r.sym = "late" ∨ r.sym = "nlate" then .infinite
          else Pd.negatesIn none₀ q vs
      | .builtin _ => Pd.negatesIn none₀ q vs
    collects := fun q a n => match q with
      | .user r => if r.sym = "late" ∨ r.sym = "nlate" then .infinite
          else Pd.collectsIn none₀ q a n
      | .builtin _ => Pd.collectsIn none₀ q a n }

/-! ### The model -/

theorem ℓ_late : ℓ "late" = 0 := by simp [ℓ]
theorem ℓ_nlate : ℓ "nlate" = 1 := by simp [ℓ]

/-- `late(1)` is at level 0, at every instance, by the ground clause instance
`late(1) :- (1 = 1) . 0`. -/
theorem late_one (Δ : NCtx) (s : Inst) : Perf P32 cls Δ 1 ⟨"late", s⟩ [lit 1] := by
  refine .call (c := ([x], .unify (.var x) (lit 1) .nil)) (Subst.zip [x] [lit 1])
    (by simp [cls]) rfl (fun y _ => (Term.subst_empty _).symm) ?_ .nil
  simp only [Goal.tsubst]
  exact .unify (by simp [x, lit, Term.subst, Subst.zip, Subst.upd, Subst.app]) .nil

theorem late_one_perfect (Δ : NCtx) (s : Inst) :
    PerfectModel P32 cls Δ ℓ ⟨"late", s⟩ [lit 1] := by
  show Perf P32 cls Δ (ℓ "late" + 1) _ _
  rw [ℓ_late]
  exact late_one Δ s

/-- `late(2)` has no ground proof: the second clause needs `2 = 1`, the first a ground
proof of `late(2)` itself, and a ground proof is finite. -/
theorem late_two_not (Δ : NCtx) (s : Inst) : ¬ Perf P32 cls Δ 1 ⟨"late", s⟩ [lit 2] := by
  intro h
  suffices H : ∀ σ G, Derives (P32.withModel (Perf P32 cls Δ 0)) cls (WVal P32 Δ) σ G →
      ∀ r ū G', G = .call (.user r) ū G' → r.sym = "late" → Term.substL σ ū = [lit 2] → False from
    H _ _ h _ _ _ rfl rfl (by simp [Term.substL, Term.subst, lit])
  intro σ G hd
  induction hd with
  | @call σ p ū₀ G₀ c σ' hc _ hpar hb _ ihb _ =>
    intro r ū G' e hr hu
    cases e
    rw [hr] at hc
    simp [cls] at hc
    obtain ⟨u, rfl⟩ : ∃ u, ū₀ = [u] := by
      match ū₀, hu with
      | [u], _ => exact ⟨u, rfl⟩
      | [], h => simp [Term.substL] at h
      | _ :: _ :: _, h => simp [Term.substL] at h
    have hc1 : c.1 = [x] := by rcases hc with rfl | rfl <;> rfl
    have hx : σ'.app x = lit 2 := by
      rw [hpar x (by rw [hc1]; simp [Subst.zip, Subst.upd]), hc1]
      simpa [Term.substL, Subst.zip, Subst.upd, Subst.app, Subst.empty] using hu
    rcases hc with rfl | rfl
    · simp only [Goal.tsubst, late, PredSym.tsubst] at ihb
      exact ihb _ _ _ rfl rfl (by simp [Term.substL, Term.subst, hx])
    · simp only [Goal.tsubst] at hb
      cases hb with
      | unify he _ =>
        simp only [Term.subst] at he
        rw [hx] at he
        simp [lit, Term.subst] at he
  | nil => intro _ _ _ e; cases e
  | unify => intro _ _ _ e; cases e
  | ex => intro _ _ _ e; cases e
  | builtin => intro _ _ _ e; cases e
  | neg => intro _ _ _ e; cases e
  | agg => intro _ _ _ e; cases e

/-- **`nlate(1)` is not in the perfect model**, at any instance: its negated call `¬late(1)`
is read in the level below, where `late(1)` is. -/
theorem nlate_one_not (Δ : NCtx) (s : Inst) :
    ¬ PerfectModel P32 cls Δ ℓ ⟨"nlate", s⟩ [lit 1] := by
  show ¬ Perf P32 cls Δ (ℓ "nlate" + 1) _ _
  rw [ℓ_nlate]
  intro h
  cases h with
  | call σ' hc _ hpar hb _ =>
    simp [cls] at hc
    subst hc
    simp only [Goal.tsubst, late, PredSym.tsubst] at hb
    cases hb with
    | neg hn _ =>
      have hx : σ'.app x = lit 1 := by
        rw [hpar x (by simp [Subst.zip, Subst.upd])]
        simp [Subst.zip, Subst.upd, Subst.app, Term.subst, lit]
      apply Program.negatesIn_exhausted.1 hn.2
      simp only [Term.substL, Term.subst, hx]
      exact late_one Δ _

/-- **`nlate(2)` is in it**: `late(2)` is not in the level below. -/
theorem nlate_two (Δ : NCtx) : PerfectModel P32 cls Δ ℓ (.plain "nlate") [lit 2] := by
  show Perf P32 cls Δ (ℓ "nlate" + 1) _ _
  rw [ℓ_nlate]
  refine .call (c := ([x], .neg late [.var x] .nil)) (Subst.zip [x] [lit 2])
    (by simp [cls, Ref.plain]) rfl (fun y _ => (Term.subst_empty _).symm) ?_ .nil
  rw [Ref.plain, Goal.tsubst_id]
  refine .neg ⟨by simp [x, lit, Term.substL, Term.subst, Subst.zip, Subst.upd, Subst.app,
    Term.varsL, Term.vars], ?_⟩ .nil
  refine Program.negatesIn_exhausted.2 ?_
  simp only [x, Term.substL, Term.subst, Subst.zip, Subst.upd, Subst.app, ↓reduceIte]
  exact late_two_not Δ Inst.id

/-! ### The search -/

/-- The branch at the negated call, after S-CALL on the clause of `nlate` for `nlate(1)`. -/
def b : HBranch := ([lit 1], [], .neg late [lit 1] .nil)

/-- It is a divergent node. -/
theorem divergent : P32.Divergent b := ⟨rfl, rfl⟩

/-- Its one child is itself (§3.4), and S-NOT has no other case for it: no answer is given,
as `nlate(1)` is not in the model, and none is lost. -/
theorem only_itself {b' : HBranch} (h : HChild P32 b b') : b' = b := by
  cases h with
  | notNo _ h₂ => cases h₂
  | notDiv => rfl

example {b' : HBranch} (h : Star (HChild P32) b b') : b' = b := by
  induction h with
  | refl => rfl
  | tail _ hs ih => subst ih; exact only_itself hs

/-! ### The outcomes agree with the perfect model -/

/-- A predicate without clauses is never in the model. -/
theorem not_in (Δ : NCtx) {r : Ref} (h₁ : r.sym ≠ "late") (h₂ : r.sym ≠ "nlate")
    (vs : List Term) : ¬ PerfectModel P32 cls Δ ℓ r vs := by
  show ¬ Perf P32 cls Δ (ℓ r.sym + 1) _ _
  intro h
  cases h with
  | call _ hc => simp [cls, h₁, h₂] at hc

/-- On a predicate other than `late` and `nlate`, the perfect model and the empty
interpretation agree. -/
theorem atomIn_other (Δ : NCtx) {q : PredSym}
    (hq : ∀ r : Ref, q = .user r → r.sym ≠ "late" ∧ r.sym ≠ "nlate") (vs : List Term) :
    P32.AtomIn (PerfectModel P32 cls Δ ℓ) q vs ↔ Pd.AtomIn none₀ q vs := by
  cases q with
  | builtin b => exact Iff.rfl
  | user r =>
    obtain ⟨h₁, h₂⟩ := hq r rfl
    exact ⟨fun h => not_in Δ h₁ h₂ vs h, fun h => h.elim⟩

/-- **The hypothesis of Theorem 5 for the perfect model holds for R32.** -/
theorem agree (Δ : NCtx) : P32.OutcomesAgree Δ (PerfectModel P32 cls Δ ℓ) where
  answer := by
    intro Γ Γ₁ q vs _ _ h
    cases q with
    | builtin b =>
      apply Classical.byContradiction
      intro hn
      have hn' : ¬ Pd.AtomIn none₀ (.builtin b) vs := hn
      simp [P32, Program.negatesIn, hn'] at h
    | user r =>
      simp only [P32] at h
      split at h
      · cases h
      · simp [Program.negatesIn, Program.AtomIn, none₀] at h
  exhausted := by
    intro Γ Γ₁ q vs _ _ h
    cases q with
    | builtin b =>
      exact Program.negatesIn_exhausted.1 h
    | user r =>
      simp only [P32] at h
      split at h
      · cases h
      · rename_i hr
        exact not_in Δ (fun e => hr (Or.inl e)) (fun e => hr (Or.inr e)) vs
  collects := by
    intro Γ Γ₁ zs q ū S _ _ _ _ _ h w
    cases q with
    | builtin b => exact Program.collectsIn_exhausted h w
    | user r =>
      simp only [P32] at h
      split at h
      · cases h
      · rename_i hr
        rw [Program.collectsIn_exhausted h w]
        exact and_congr_right fun _ =>
          (atomIn_other Δ (fun r' e => by cases e; exact ⟨fun e => hr (Or.inl e),
            fun e => hr (Or.inr e)⟩) _).symm

end R32

end V12

end StreamLog
