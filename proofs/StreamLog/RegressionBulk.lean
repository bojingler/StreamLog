/-
StreamLog v0.11, §4.5: the regression cases that speak of the least model
`M_{Cls,Δ}` and of `ext(p)`, on the definitions of `LeastModel.lean`, before the proofs
of `Bulk.lean` in the import order.

* **R25**, its model half: no `p25(v)` is in `M_{Cls,Δ}`, because no tuple `(1, 0, v)`
  is in `⟦int::div⟧`. Its search half (the branch is dropped by S-BUILTIN with `k = 0`)
  is in `RegressionDyn.lean`. Soundness and completeness agree on it, and `p25` is not
  GPU-eligible, since `int::div` has an output (§3.6).
* **R12**, its model half: the ground clause instance `p12(0) :- item(1)` puts `p12(0)`
  into the model, with the witness `1` for the local `m`.
* The fixture's `p21` (`p21(x) :- (x = 1) . 0`, then `p21(y) :- p21(y) . 0`, the
  program of R21) is GPU-eligible, and `p21(1)` is in `lfp(T_p21)`, while its
  depth-first search diverges after the first answer (Theorem 4(c)). So `Eligible` is not
  vacuous.

The clauses as written are those of the fixture `Pd` of `RegressionDyn.lean`, whose
variants it takes.
-/
import StreamLog.LeastModel
import StreamLog.RegressionDyn

namespace StreamLog

namespace FxB

open Fx FxD

/-- The clauses as written of the fixture `Pd` (`RegressionDyn.lean`). -/
def clsD (p : Sym) : List (List Var × Goal) :=
  if p = "one" then [row 0 1]
  else if p = "item" then [row 0 1]
  else if p = "p12" then [([0], .ex 1 int (.call (.user (.plain "item")) [.var 1] .nil))]
  else if p = "p13" then [([0], .ex 1 int (.unify (.var 1) (lit 1)
      (.ex 2 int (.unify (.var 2) (lit 2) .nil))))]
  else if p = "pick" then [([0, 1], .call .member [.var 1, .var 0] .nil)]
  else if p = "loop" then [([0], .call (.user (.plain "loop")) [.var 0] .nil)]
  else if p = "p21" then [([0], .unify (.var 0) (lit 1) .nil),
      ([0], .call (.user (.plain "p21")) [.var 0] .nil)]
  else if p = "p25" then [([0], .call (.builtin "int::div") [lit 1, lit 0, .var 0] .nil)]
  else []

/-- A literal is a value of type `int` in every world. -/
theorem wval_lit (Δ : NCtx) (n : Int) : WVal Pd Δ int (lit n) :=
  ⟨fun z hz => by simp [lit, Term.vars] at hz, .const .int⟩

/-! ### R25, the model half -/

namespace R25

/-- No `p25(v)` is in `M_{Cls,Δ}`, in any world. -/
theorem not_model (Δ : NCtx) (v : Term) : ¬ Model Pd clsD Δ "p25" [v] := by
  rintro ⟨s, _, h⟩
  cases h with
  | call σ' hc _ _ hb _ =>
    simp [clsD] at hc
    subst hc
    simp only [Goal.tsubst, PredSym.tsubst] at hb
    cases hb with
    | builtin hsig hcomp _ =>
      rw [bsig_div] at hsig
      cases hsig
      obtain ⟨tup, hi, _, hin, _⟩ := hcomp
      rw [interp_div] at hi
      obtain ⟨m, n, hn, rfl⟩ := hi
      simp [pick, Schema.modes, divSchema, Term.substL, Term.subst, lit] at hin
      exact hn hin.2

/-- `p25` is not GPU-eligible: `int::div` is not a test. -/
theorem not_eligible : ¬ Eligible Pd clsD "p25" := by
  intro he
  obtain ⟨sch, hsch, hinp⟩ :=
    he.tests "p25" .refl ([0], .call (.builtin "int::div") [lit 1, lit 0, .var 0] .nil)
      (by simp [clsD]) "int::div" (Or.inl rfl)
  rw [bsig_div] at hsch
  cases hsch
  exact absurd (hinp (.out, .base .int) (by simp [divSchema])) (by simp)

end R25

/-! ### R12, the model half -/

namespace R12

/-- `p12(0)` is in the model, by the ground clause instance `p12(0) :- item(1)`. -/
theorem model (Δ : NCtx) : Model Pd clsD Δ "p12" [lit 0] := by
  refine ⟨Inst.id, InstSubst.id _, ?_⟩
  refine .call (c := ([0], .ex 1 int (.call (.user (.plain "item")) [.var 1] .nil)))
    (Subst.zip [0] [lit 0]) (by simp [clsD]) rfl
    (fun y _ => (Term.subst_empty _).symm) ?_ .nil
  rw [Goal.tsubst_id]
  refine .ex (lit 1) (wval_lit Δ 1) ?_
  refine .call (c := row 0 1) (Subst.empty.upd 0 (lit 1)) (by simp [clsD, Ref.plain]) rfl ?_ ?_
    .nil
  · intro y hy
    by_cases e : y = 0
    · subst e
      simp [row, Subst.zip, Subst.upd, Subst.app, Term.subst]
    · exact absurd (by simp [row, Subst.zip, Subst.upd, Subst.empty, e]) hy
  · rw [Ref.plain, Goal.tsubst_id]
    exact .unify (by simp [Term.subst, Subst.app, Subst.upd, lit]) .nil

end R12

/-! ### `p21`: GPU-eligible, with `p21(1)` in `lfp(T_p21)` -/

namespace R21

theorem reach {q : Sym} (h : PReach clsD "p21" q) : q = "p21" := by
  induction h with
  | refl => rfl
  | step _ hc hcall ih =>
    subst ih
    simp [clsD] at hc
    rcases hc with rfl | rfl
    · exact absurd hcall (by simp [Goal.Calls])
    · simp [Goal.Calls, Ref.plain] at hcall
      exact hcall.symm

theorem eligible : Eligible Pd clsD "p21" where
  outs q hq := by
    rw [reach hq]
    exact ⟨[(.out, int)], by simp [Pd, Dd], by simp [Ty.Closed, Ty.params, int]⟩
  terms q hq c hc t ht := by
    rw [reach hq] at hc
    simp [clsD] at hc
    rcases hc with rfl | rfl
    · simp [Goal.Terms] at ht
      rcases ht with rfl | rfl
      · exact Or.inl ⟨0, rfl⟩
      · exact Or.inr trivial
    · simp [Goal.Terms] at ht
      subst ht
      exact Or.inl ⟨0, rfl⟩
  tests q hq c hc b hb := by
    rw [reach hq] at hc
    simp [clsD] at hc
    rcases hc with rfl | rfl <;> simp [Goal.Builtins] at hb
  positive q hq c hc := by
    rw [reach hq] at hc
    simp [clsD] at hc
    rcases hc with rfl | rfl <;> trivial

/-- `p21(1)` is in `lfp(T_p21)`, by the first clause. -/
theorem inExt (Δ : NCtx) : InExt Pd clsD "p21" Δ "p21" [lit 1] :=
  ⟨Inst.id, InstSubst.id _, .call (c := ([0], .unify (.var 0) (lit 1) .nil))
    (Subst.zip [0] [lit 1]) (by simp [clsD]) rfl (fun y _ => (Term.subst_empty _).symm)
    (by rw [Goal.tsubst_id]
        exact .unify (by simp [Subst.zip, Term.subst, Subst.app, Subst.upd, lit]) .nil) .nil⟩

end R21

end FxB

end StreamLog
