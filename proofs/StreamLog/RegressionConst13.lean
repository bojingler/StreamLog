/-
StreamLog v0.13.12, §3.6: **the rows of an extension are tuples of constants, on concrete
programs**.

* `RExt.reach_const`: `extOf_constants` applied to the program of `RegressionExt`.
* `RMin`: **`Program.AggPicks` does not follow from the other fields of `Program.Standing13`, and
  the statement needs it.** In

  ```
  pred r(-std::outcome)         r(x) :- x = std::done . 0
  pred m(-std::outcome)         m(x) :- (x = min{y:std::outcome | r(y)}) . 0
  ```

  both predicates are flat. If `min({std::done})` were `std::failed(std::fail)`, which is a value
  of the result type, all the other fields would hold (`RMin.core`, `RMin.eligible`, `RMin.aggSet`),
  and `ext(m)` would have a row that is not a constant (`RMin.not_const`).
-/
import StreamLog.Constants13
import StreamLog.RegressionExt

namespace StreamLog

namespace RExt

open Fx FxT

/-- The rows of `reach` have a constant in their second column. -/
theorem reach_const {ā : List Term} (h : W.ExtOf cls lev "reach" ā) :
    ∀ v, v ∈ pick .out [.inp, .out] ā → v.ConstLike :=
  extOf_constants standing (sig := reachSig) rfl h

end RExt

namespace RMin

open Fx FxT

def out : Ty := .data "std::outcome" []
def done : Term := .con "std::done" []
def failed : Term := .con "std::failed" [.con "std::fail" []]
def pSig : List (IO × Ty) := [(.out, out)]

def D : Decls :=
  { RWF.D with
    predSig := fun q => if q = "r" then some pSig else if q = "m" then some pSig else none
    builtinSig := fun _ => none
    gpuEligible := fun q => q = "r" ∨ q = "m" }

def rBody : Goal := .unify (.var 0) done .nil
def mBody : Goal := .agg .min (.var 0) [(1, out)] (.user (.plain "r")) [.var 1] .nil

def cls (q : Sym) : List (List Var × Goal) :=
  if q = "r" then [([0], rBody)] else if q = "m" then [([0], mBody)] else []

def lev (q : Sym) : Nat := if q = "m" then 1 else 0

open Classical in
/-- `min` with a value of the right type that is not in the set. -/
noncomputable def agg : AggKind → List (List Term) → Option Term
  | .min, S => if ∀ w, w ∈ S ↔ w = [done] then some failed else none
  | _, _ => none

noncomputable def P : Program where
  D := D
  predVariants := clauseVariants D cls
  procVariant := procVariants D
  lt := Term.Prec RWF.rank
  bulkExt := fun _ _ => False
  interp := fun _ _ => False
  completions := fun _ _ => []
  aggregate := agg

theorem cls_mem {q : Sym} {c : List Var × Goal} (h : c ∈ cls q) :
    (q = "r" ∧ c = ([0], rBody)) ∨ (q = "m" ∧ c = ([0], mBody)) := by
  unfold cls at h
  split at h
  · rename_i e; exact .inl ⟨e, List.mem_singleton.1 h⟩
  · split at h
    · rename_i e; exact .inr ⟨e, List.mem_singleton.1 h⟩
    · cases h

theorem predSig_some {q : Sym} {sig : List (IO × Ty)} (h : D.predSig q = some sig) :
    (q = "r" ∨ q = "m") ∧ sig = pSig := by
  have h' : (if q = "r" then some pSig else if q = "m" then some pSig else none) = some sig := h
  split at h'
  · rename_i e; exact ⟨.inl e, (Option.some.inj h').symm⟩
  · split at h'
    · rename_i e; exact ⟨.inr e, (Option.some.inj h').symm⟩
    · cases h'

theorem prelude : D.HasOutcome := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem done_ty (Δ : NCtx) (Γ : Ctx) : HasTy D Δ Γ done out :=
  .con (τs := []) ⟨[], [], prelude.done, prelude.outcome, rfl, instSubst_nil, rfl⟩ rfl
    (fun _ h => by cases h)

theorem fail_ty (Δ : NCtx) (Γ : Ctx) : HasTy D Δ Γ (.con "std::fail" []) (.data "std::error" []) :=
  .con (τs := []) ⟨[], [], prelude.fail, prelude.error, rfl, instSubst_nil, rfl⟩ rfl
    (fun _ h => by cases h)

theorem failed_ty (Δ : NCtx) (Γ : Ctx) : HasTy D Δ Γ failed out := by
  refine .con (τs := [.data "std::error" []])
    ⟨[.data "std::error" []], [], prelude.failed, prelude.outcome, rfl, instSubst_nil, rfl⟩ rfl
    (fun p hp => ?_)
  cases List.mem_singleton.1 hp
  exact fail_ty Δ Γ

/-- A type of `std::done` is `std::outcome`. -/
theorem done_inv {Δ : NCtx} {Γ : Ctx} {τ : Ty} (h : HasTy D Δ Γ done τ) : τ = out := by
  cases h with
  | con h _ _ =>
    obtain ⟨τs, πs, hc, hp, hl, _, _⟩ := h
    have hc' : some (([] : List Ty), "std::outcome") = some (τs, _) := prelude.done.symm.trans hc
    cases hc'
    have hp' : some ([] : List TParam) = some πs := prelude.outcome.symm.trans hp
    cases hp'
    rw [List.eq_nil_of_length_eq_zero hl]
    rfl

theorem vars_done : ∀ z, z ∉ done.vars := by simp [done, Term.vars, Term.varsL]
theorem vars_failed : ∀ z, z ∉ failed.vars := by simp [failed, Term.vars, Term.varsL]

theorem aggregates : P.AggValues := by
  intro Δ k τs τ S v hr hS h
  have h' : agg k S = some v := h
  cases k <;> simp only [agg, reduceCtorEq] at h'
  split at h'
  · rename_i hw
    cases h'
    cases hr with
    | min =>
      obtain ⟨_, hty⟩ := hS [done] ((hw _).2 rfl)
      have e : τ = out := done_inv (hty (done, τ) List.mem_cons_self).2
      subst e
      exact ⟨vars_failed, failed_ty Δ _⟩
  · cases h'

theorem agg_pos {S : List (List Term)} (h : ∀ w, w ∈ S ↔ w = [done]) :
    agg .min S = some failed := by
  simp only [agg]
  split
  · rfl
  · rename_i g; exact absurd h g

theorem agg_neg {S : List (List Term)} (h : ¬ ∀ w, w ∈ S ↔ w = [done]) : agg .min S = none := by
  simp only [agg]
  split
  · rename_i g; exact absurd g h
  · rfl

theorem aggSet : P.AggSet := by
  intro k S S' h
  show agg k S = agg k S'
  have e : (∀ w, w ∈ S ↔ w = [done]) ↔ ∀ w, w ∈ S' ↔ w = [done] :=
    ⟨fun g w => (h w).symm.trans (g w), fun g w => (h w).trans (g w)⟩
  cases k with
  | min =>
    by_cases hc : ∀ w, w ∈ S ↔ w = [done]
    · rw [agg_pos hc, agg_pos (e.1 hc)]
    · rw [agg_neg hc, agg_neg fun g => hc (e.2 g)]
  | _ => rfl

theorem hps : HasPredSig D (.user (.plain "r")) pSig :=
  ⟨pSig, rfl, instSubst_id, (Schema.inst_id pSig).symm⟩

/-- The types `std::outcome` and `std::error` are name-free. -/
theorem prelude_nameFree {τ : Ty} (h : τ.HasNames D) :
    τ ≠ out ∧ τ ≠ .data "std::error" [] := by
  induction h with
  | @arg δ targs τ hm _ _ =>
    refine ⟨fun e => ?_, fun e => ?_⟩ <;>
    · simp only [out, Ty.data.injEq] at e
      rw [e.2] at hm; cases hm
  | @data δ g τs πs targs τ hc _ _ hm _ ih =>
    have key : δ = "std::outcome" ∨ δ = "std::error" → τ = .data "std::error" [] := by
      intro hδ
      have h' : (if g = "std::done" then some (([] : List Ty), "std::outcome")
        else if g = "std::failed" then some ([.data "std::error" []], "std::outcome")
        else if g = "std::poisoned" then some ([.data "std::error" []], "std::error")
        else if g = "std::fail" ∨ g = "std::closed" ∨ g = "std::dropped" ∨ g = "std::aborted" then
          some ([], "std::error")
        else none) = some (τs, δ) := hc
      repeat' split at h'
      all_goals cases h'
      all_goals first | exact List.mem_singleton.1 hm | cases hm
    refine ⟨fun e => ?_, fun e => ?_⟩
    · simp only [out, Ty.data.injEq] at e
      exact ih.2 (by rw [key (.inl e.1)]; rfl)
    · simp only [Ty.data.injEq] at e
      exact ih.2 (by rw [key (.inr e.1)]; rfl)
  | _ => exact ⟨fun e => (by cases e), fun e => (by cases e)⟩

theorem out_nameFree : out.NameFree D := fun h => (prelude_nameFree h).1 rfl

theorem clauses : P.ClausesOk cls where
  pred := fun q sig₀ hq c hc => by
    obtain ⟨_, rfl⟩ := predSig_some hq
    rcases cls_mem hc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · refine ⟨rfl, by decide, .unify (τ := out) (.var (m := .u) rfl) (done_ty _ _)
        (.nil fun z hz => ?_)⟩
      rcases hz with rfl | hz
      · rfl
      · exact hz.elim
    · refine ⟨rfl, by decide, .agg (τ := out) (fun z hz => ?_) (by decide)
        ⟨pSig, hps, .cons (.var (m := .u) rfl) (fun e => by cases e) .nil, rfl⟩
        (fun x hx hn => ?_) (fun z hz => ?_) (.min out_nameFree) (.var (m := .u) rfl)
        (.nil fun z hz => ?_)⟩
      · cases List.mem_singleton.1 hz; rfl
      · exact absurd (by simpa [Term.varsL, Term.vars] using hx) hn
      · cases List.mem_singleton.1 hz; rfl
      · rcases hz with rfl | hz
        · rfl
        · exact hz.elim
  proc := fun q ys B h => by
    obtain ⟨rfl, rfl, rfl⟩ := RWF.procClause_some h
    refine ⟨[.val .inp int], rfl, ⟨rfl, List.nodup_cons.mpr ⟨List.not_mem_nil, List.nodup_nil⟩,
      trivial, ?_⟩⟩
    refine .newc (show D.ext 1 = none by decide) ?_
    refine .send (τ := int) (.chan rfl) ?_ (.var (m := .g) rfl) ?_ ?_
    · intro x hx; cases hx
    · intro x hx
      cases List.mem_singleton.mp hx
      rfl
    · exact .nil (fun x hx => hx.elim) (fun _ => rfl)

theorem calls_mem {q q' : Sym} {c : List Var × Goal} (h : c ∈ cls q) (hq : c.2.Calls q') :
    q = "m" ∧ q' = "r" := by
  rcases cls_mem h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact hq.elim
  · rcases hq with rfl | hq
    · exact ⟨rfl, rfl⟩
    · exact hq.elim

theorem reachable {root q : Sym} (hroot : D.gpuEligible root) (h : PReach cls root q) :
    q = "r" ∨ q = "m" := by
  induction h with
  | refl => exact hroot
  | step _ hc hq _ => exact .inl (calls_mem hc hq).2

theorem flat36 {root : Sym} (hroot : D.gpuEligible root) : Flat36 D cls lev root where
  sig := fun q hq => by
    have h : ∀ e, e ∈ pSig → e.2.Closed ∧ (e.1 = .inp → ∃ τ, e.2 = .set τ ∧ τ.IsRow D) := by
      intro e he
      cases List.mem_singleton.1 he
      exact ⟨rfl, fun h => by cases h⟩
    rcases reachable hroot hq with rfl | rfl <;> exact ⟨pSig, rfl, h⟩
  plain := fun q _ c hc => by rcases cls_mem hc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> trivial
  forms := fun q sig _ hs c hc => by
    obtain ⟨_, rfl⟩ := predSig_some hs
    rcases cls_mem hc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨.inl ⟨0, rfl, List.not_mem_nil⟩, .inr trivial, trivial⟩
    · refine ⟨⟨pSig, rfl, fun u hu => absurd hu List.not_mem_nil, fun u hu => ?_⟩,
        .inl ⟨0, rfl, List.not_mem_nil⟩, trivial⟩
      cases List.mem_singleton.1 hu
      exact .inl ⟨1, rfl, List.not_mem_nil⟩
  rank := fun q _ c hc q' hq' => by obtain ⟨rfl, rfl⟩ := calls_mem hc hq'; decide
  values := fun q _ => .inl fun c hc q' hq' => by
    obtain ⟨rfl, rfl⟩ := calls_mem hc hq'; decide

/-- **The core of the standing hypotheses holds**, and with `eligible` and `aggSet` every field of
`Program.Standing13` but `aggPicks`. -/
theorem core : P.Core13 cls lev where
  extCh := RWF.okC.extCh
  extFin := RWF.okC.extFin
  extClosed := RWF.okC.extClosed
  external := fun c τ h => ⟨by
    cases (RWF.ext_some h).2
    exact Ty.NameFree.base D .int, by
    cases (RWF.ext_some h).2
    exact .base .int⟩
  dataWF := RWF.okC.dataWF
  prelude := prelude
  defined := RWF.wf.defined
  finite := ⟨["r", "m"], fun q hq => by
    obtain ⟨c, hc⟩ := List.exists_mem_of_ne_nil _ hq
    rcases cls_mem hc with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> simp⟩
  clauses := clauses
  instances := RWF.wf.instances
  strat := fun q c hc => by
    rcases cls_mem hc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · trivial
    · exact ⟨show lev "r" < lev "m" by decide, trivial⟩
  flat := fun _ h => ⟨lev, (flat36 h).flatFor⟩
  preds := fun _ _ => Iff.rfl
  procs := fun _ _ _ => Iff.rfl
  order := orderOk_of_prec (rank := RWF.rank)
    ⟨RWF.rankOk.consts, RWF.rankOk.cons, RWF.rankOk.mixed⟩ (fun _ _ => Iff.rfl)
  builtins := fun _ _ h => by cases h
  interp := fun _ _ h => h.elim
  aggregates := aggregates

/-- What is declared eligible is flat (§3.6). -/
theorem eligible : ∀ p, P.D.gpuEligible p → ∃ ρ, Flat36 P.D cls ρ p := fun _ h => ⟨lev, flat36 h⟩

/-- `r` has the one row `std::done`. -/
theorem r_iff {v : Term} : PerfectModel P cls NCtx.empty lev (.plain "r") [v] ↔ v = done := by
  rw [PerfectModel.fixpoint core.strat]
  constructor
  · intro h
    cases h with
    | @call _ _ _ _ c σ' hc _ hpar hb _ =>
      cases List.mem_singleton.1 (hc : c ∈ [([0], rBody)])
      cases hb with
      | unify he _ =>
        have h₁ := hpar 0 (by simp [Subst.zip, Subst.upd])
        have h₂ : σ'.app 0 = done := he
        have h₃ : σ'.app 0 = v.subst Subst.empty := h₁
        rw [Term.subst_empty] at h₃
        exact h₃.symm.trans h₂
  · rintro rfl
    refine .call (c := ([0], rBody)) (Subst.empty.upd 0 done) List.mem_cons_self rfl
      (fun y hy => ?_) (.unify rfl .nil) .nil
    cases List.mem_singleton.1 (Subst.zip_dom [0] _ _ hy)
    rfl

/-- The row `std::failed(std::fail)` of `m`. -/
theorem m_failed : P.ExtOf cls lev "m" [failed] := by
  refine ⟨.inr rfl, pSig, rfl, rfl, fun e v hev hio => ?_, ?_⟩
  · cases List.mem_singleton.1 (hev : (e, v) ∈ [((IO.out, out), failed)])
    cases hio
  refine (PerfectModel.fixpoint core.strat _ _).2 ?_
  refine .call (c := ([0], mBody)) (Subst.empty.upd 0 failed) List.mem_cons_self rfl
    (fun y hy => ?_) (.agg ⟨fun x hx hn => ?_, ?_⟩ .nil) .nil
  · cases List.mem_singleton.1 (Subst.zip_dom [0] _ _ hy)
    rfl
  · exact absurd (by simpa [Term.varsL, Term.vars] using hx) hn
  -- the set of the aggregate is `{std::done}`
  have hS : ∀ w, w ∈ [[done]] ↔ P.TupleIn (PerfectModel P cls NCtx.empty lev)
      (.user (.plain "r")) (canonAtom [1] [.var 1]) 1 w := by
    intro w
    rw [List.mem_singleton]
    constructor
    · rintro rfl
      exact ⟨rfl, r_iff.2 rfl⟩
    · rintro ⟨hl, hm⟩
      match w, hl with
      | [v], _ => rw [(r_iff (v := v)).1 hm]
  have hex : ∃ S : List (List Term), ∀ w, w ∈ S ↔ P.TupleIn (PerfectModel P cls NCtx.empty lev)
      (.user (.plain "r")) (canonAtom [1] [.var 1]) 1 w := ⟨_, hS⟩
  refine ⟨Classical.choose hex, ?_, ?_⟩
  · show P.collectsIn _ (.user (.plain "r")) (canonAtom [1] [.var 1]) 1 = _
    unfold Program.collectsIn
    simp only [hex, dite_true]
  · have hc : ∀ w, w ∈ Classical.choose hex ↔ w = [done] := fun w =>
      (Classical.choose_spec hex w).trans ((hS w).symm.trans List.mem_singleton)
    exact agg_pos hc

/-- **Without `Program.AggPicks` a row need not be a tuple of constants.** -/
theorem not_const : ¬ ∀ ā, P.ExtOf cls lev "m" ā → ∀ v, v ∈ pick .out [.out] ā → v.ConstLike :=
  fun h => h _ m_failed failed List.mem_cons_self

/-- **`Program.AggPicks` does not follow from the other fields of `Program.Standing13`**, which hold
here (`core`, `eligible`, `aggSet`). -/
theorem not_aggPicks : ¬ P.AggPicks := fun h =>
  have hP : P.Standing13 cls lev :=
    { toCore13 := core, eligible := eligible, aggSet := aggSet, aggPicks := h }
  not_const fun _ hā => extOf_constants hP (sig := pSig) rfl hā

end RMin

end StreamLog
