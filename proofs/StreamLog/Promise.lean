/-
StreamLog v0.10.1, §4.2: Lemma 2(i), promise substitution.

A capability substitution `ρ` renames the promise variables of a linear
context `Π`; the concrete capabilities `φ!` are fixed (`Cap.csubst`). The
image `Πρ` is given as a relation (`PCtx.IsImage`), so that the lemma does
not depend on a choice of representation for it.

What the proof uses is that `ρ` is injective on the **whole** of `dom Π`
(R22: injectivity on the promise variables alone is not enough). The other
half of "capability substitution for `Π`", compatibility with `Γ`, is not
needed for the typing rules; it is what keeps the judgment well-formed
(`lemma2_i_wf`).

`Pi` stands for the linear context `Π` of the specification.
-/
import StreamLog.Compose

namespace StreamLog

/-- `ρ` is injective on the whole of `dom Π`. -/
def CapSubst.InjOn (ρ : CapSubst) (Pi : PCtx) : Prop :=
  ∀ w₁ w₂, Pi w₁ ≠ none → Pi w₂ ≠ none → w₁.csubst ρ = w₂.csubst ρ → w₁ = w₂

theorem CapSubst.InjOn.anti {ρ : CapSubst} {Pi Pi₁ : PCtx} (hρ : ρ.InjOn Pi)
    (hsub : ∀ w, Pi₁ w ≠ none → Pi w ≠ none) : ρ.InjOn Pi₁ :=
  fun w₁ w₂ h₁ h₂ e => hρ w₁ w₂ (hsub w₁ h₁) (hsub w₂ h₂) e

/-! ### Lists -/

theorem nodup_map_of_inj {α β : Type} {f : α → β} :
    ∀ {l : List α}, (∀ a b, a ∈ l → b ∈ l → f a = f b → a = b) → l.Nodup → (l.map f).Nodup
  | [], _, _ => List.Pairwise.nil
  | a :: l, hinj, hnd => by
    have h' := List.nodup_cons.mp hnd
    show (f a :: l.map f).Nodup
    refine List.nodup_cons.mpr ⟨?_, ?_⟩
    · intro hmem
      obtain ⟨b, hb, hfb⟩ := List.mem_map.mp hmem
      have hba : b = a :=
        hinj b a (List.mem_cons.mpr (Or.inr hb)) (List.mem_cons.mpr (Or.inl rfl)) hfb
      rw [hba] at hb
      exact h'.1 hb
    · exact nodup_map_of_inj
        (fun x y hx hy e =>
          hinj x y (List.mem_cons.mpr (Or.inr hx)) (List.mem_cons.mpr (Or.inr hy)) e)
        h'.2

/-! ### Linear contexts -/

namespace PCtx

theorem erase_eq_none {Pi : PCtx} {w v : Cap} (h : Pi v = none) : Pi.erase w v = none := by
  by_cases hvw : v = w
  · rw [hvw]; exact PCtx.erase_same _ _
  · rw [PCtx.erase_other hvw]; exact h

theorem erase_ne_none {Pi : PCtx} {w v : Cap} (h : Pi.erase w v ≠ none) : Pi v ≠ none :=
  fun e => h (erase_eq_none e)

theorem eraseL_eq_none {Pi : PCtx} {ws : List Cap} {v : Cap} (h : Pi v = none) :
    Pi.eraseL ws v = none := by
  by_cases hv : v ∈ ws
  · exact PCtx.eraseL_of_mem hv
  · rw [PCtx.eraseL_of_not_mem hv]; exact h

theorem eraseL_ne_none {Pi : PCtx} {ws : List Cap} {v : Cap} (h : Pi.eraseL ws v ≠ none) :
    Pi v ≠ none :=
  fun e => h (eraseL_eq_none e)

theorem Split.symm {Pi Pi₁ Pi₂ : PCtx} (h : Pi.Split Pi₁ Pi₂) : Pi.Split Pi₂ Pi₁ :=
  fun w => (h w).symm

theorem Split.left_ne_none {Pi Pi₁ Pi₂ : PCtx} (h : Pi.Split Pi₁ Pi₂) {w : Cap}
    (h₁ : Pi₁ w ≠ none) : Pi w ≠ none := by
  rcases h w with ⟨e, _⟩ | ⟨_, e⟩
  · exact absurd e h₁
  · rw [← e]; exact h₁

end PCtx

/-! ### The image of a linear context -/

namespace PCtx.IsImage

variable {ρ : CapSubst} {Pi Pi' : PCtx}

theorem ne_none (himg : IsImage ρ Pi Pi') {w : Cap} (hw : Pi w ≠ none) :
    Pi' (w.csubst ρ) ≠ none := by
  cases h : Pi w with
  | none => exact absurd h hw
  | some τ =>
    rw [himg.fwd w τ h]
    exact Option.some_ne_none _

/-- (bind): `(Π ∖ w)ρ = Πρ ∖ ρ(w)`, by injectivity. -/
theorem erase (himg : IsImage ρ Pi Pi') (hρ : ρ.InjOn Pi) {w : Cap} (hw : Pi w ≠ none) :
    IsImage ρ (Pi.erase w) (Pi'.erase (w.csubst ρ)) where
  fwd := by
    intro v σ hv
    by_cases hvw : v = w
    · rw [hvw, PCtx.erase_same] at hv
      cases hv
    · rw [PCtx.erase_other hvw] at hv
      have hvne : Pi v ≠ none := by rw [hv]; exact Option.some_ne_none _
      have hne : v.csubst ρ ≠ w.csubst ρ := fun e => hvw (hρ v w hvne hw e)
      rw [PCtx.erase_other hne]
      exact himg.fwd v σ hv
  bwd := by
    intro v' σ hv'
    by_cases hvw : v' = w.csubst ρ
    · rw [hvw, PCtx.erase_same] at hv'
      cases hv'
    · rw [PCtx.erase_other hvw] at hv'
      obtain ⟨v, hve, hv⟩ := himg.bwd v' σ hv'
      refine ⟨v, hve, ?_⟩
      have hne : v ≠ w := by
        intro e
        subst e
        exact hvw hve.symm
      rw [PCtx.erase_other hne]
      exact hv

/-- (proc), (spawn): `(Π ∖ w̄)ρ = Πρ ∖ ρ(w̄)`, by injectivity. -/
theorem eraseL (himg : IsImage ρ Pi Pi') (hρ : ρ.InjOn Pi) {ws : List Cap}
    (hws : ∀ w, w ∈ ws → Pi w ≠ none) :
    IsImage ρ (Pi.eraseL ws) (Pi'.eraseL (ws.map (Cap.csubst ρ))) where
  fwd := by
    intro v σ hv
    by_cases hmem : v ∈ ws
    · rw [PCtx.eraseL_of_mem hmem] at hv
      cases hv
    · rw [PCtx.eraseL_of_not_mem hmem] at hv
      have hvne : Pi v ≠ none := by rw [hv]; exact Option.some_ne_none _
      have hnot : v.csubst ρ ∉ ws.map (Cap.csubst ρ) := by
        intro hin
        obtain ⟨u, hu, hue⟩ := List.mem_map.mp hin
        have huv : u = v := hρ u v (hws u hu) hvne hue
        rw [huv] at hu
        exact hmem hu
      rw [PCtx.eraseL_of_not_mem hnot]
      exact himg.fwd v σ hv
  bwd := by
    intro v' σ hv'
    by_cases hmem : v' ∈ ws.map (Cap.csubst ρ)
    · rw [PCtx.eraseL_of_mem hmem] at hv'
      cases hv'
    · rw [PCtx.eraseL_of_not_mem hmem] at hv'
      obtain ⟨v, hve, hv⟩ := himg.bwd v' σ hv'
      refine ⟨v, hve, ?_⟩
      have hnot : v ∉ ws := fun hin => hmem (List.mem_map.mpr ⟨v, hin, hve⟩)
      rw [PCtx.eraseL_of_not_mem hnot]
      exact hv

/-- (newf): a fresh future is its own image. -/
theorem ins_fut (himg : IsImage ρ Pi Pi') {φ : Name} (hφ : Pi' (.fut φ) = none) (τ : Ty) :
    IsImage ρ (Pi.ins (.fut φ) τ) (Pi'.ins (.fut φ) τ) where
  fwd := by
    intro v σ hv
    by_cases hvφ : v = Cap.fut φ
    · subst hvφ
      rw [PCtx.ins_same] at hv
      show (Pi'.ins (.fut φ) τ) (.fut φ) = some σ
      rw [PCtx.ins_same]
      exact hv
    · rw [PCtx.ins_other _ hvφ] at hv
      have h' := himg.fwd v σ hv
      have hne : v.csubst ρ ≠ Cap.fut φ := by
        intro e
        rw [e, hφ] at h'
        cases h'
      rw [PCtx.ins_other _ hne]
      exact h'
  bwd := by
    intro v' σ hv'
    by_cases hvφ : v' = Cap.fut φ
    · subst hvφ
      rw [PCtx.ins_same] at hv'
      refine ⟨.fut φ, rfl, ?_⟩
      rw [PCtx.ins_same]
      exact hv'
    · rw [PCtx.ins_other _ hvφ] at hv'
      obtain ⟨v, hve, hv⟩ := himg.bwd v' σ hv'
      refine ⟨v, hve, ?_⟩
      have hne : v ≠ Cap.fut φ := by
        intro e
        subst e
        exact hvφ hve.symm
      rw [PCtx.ins_other _ hne]
      exact hv

end PCtx.IsImage

theorem CapSubst.InjOn.ins_fut {ρ : CapSubst} {Pi Pi' : PCtx} (hρ : ρ.InjOn Pi)
    (himg : PCtx.IsImage ρ Pi Pi') {φ : Name} (hφ : Pi' (.fut φ) = none) (τ : Ty) :
    ρ.InjOn (Pi.ins (.fut φ) τ) := by
  intro w₁ w₂ h₁ h₂ e
  by_cases e₁ : w₁ = Cap.fut φ
  · by_cases e₂ : w₂ = Cap.fut φ
    · rw [e₁, e₂]
    · rw [PCtx.ins_other _ e₂] at h₂
      have h' := himg.ne_none h₂
      rw [← e, e₁] at h'
      exact absurd hφ h'
  · rw [PCtx.ins_other _ e₁] at h₁
    by_cases e₂ : w₂ = Cap.fut φ
    · have h' := himg.ne_none h₁
      rw [e, e₂] at h'
      exact absurd hφ h'
    · rw [PCtx.ins_other _ e₂] at h₂
      exact hρ w₁ w₂ h₁ h₂ e

/-! ### (par): the image of each half

`Πρ` is split along the split of `Π`: a capability of `Πρ` goes to the half
whose image it is. Injectivity makes the two halves disjoint. -/

open Classical in
/-- The part of `Pi'` that is the image of `Pi₁`. -/
noncomputable def PCtx.imageOf (ρ : CapSubst) (Pi₁ Pi' : PCtx) : PCtx :=
  fun w' => if ∃ w, w.csubst ρ = w' ∧ Pi₁ w ≠ none then Pi' w' else none

namespace PCtx

theorem imageOf_pos {ρ : CapSubst} {Pi₁ Pi' : PCtx} {w' : Cap}
    (h : ∃ w, w.csubst ρ = w' ∧ Pi₁ w ≠ none) : imageOf ρ Pi₁ Pi' w' = Pi' w' := by
  unfold imageOf
  exact ite_eq_left h

theorem imageOf_neg {ρ : CapSubst} {Pi₁ Pi' : PCtx} {w' : Cap}
    (h : ¬ ∃ w, w.csubst ρ = w' ∧ Pi₁ w ≠ none) : imageOf ρ Pi₁ Pi' w' = none := by
  unfold imageOf
  exact ite_eq_right h

theorem imageOf_of_none {ρ : CapSubst} {Pi₁ Pi' : PCtx} {w' : Cap} (h : Pi' w' = none) :
    imageOf ρ Pi₁ Pi' w' = none := by
  by_cases hex : ∃ w, w.csubst ρ = w' ∧ Pi₁ w ≠ none
  · rw [imageOf_pos hex]; exact h
  · exact imageOf_neg hex

theorem IsImage.imageOf_left {ρ : CapSubst} {Pi Pi₁ Pi₂ Pi' : PCtx} (himg : IsImage ρ Pi Pi')
    (hs : Pi.Split Pi₁ Pi₂) : IsImage ρ Pi₁ (imageOf ρ Pi₁ Pi') where
  fwd := by
    intro w τ hw
    have hne : Pi₁ w ≠ none := by rw [hw]; exact Option.some_ne_none _
    rw [imageOf_pos (ρ := ρ) (Pi₁ := Pi₁) (w' := w.csubst ρ) ⟨w, rfl, hne⟩]
    exact himg.fwd w τ (hs.left_some hw).1
  bwd := by
    intro w' τ hw'
    by_cases hex : ∃ w, w.csubst ρ = w' ∧ Pi₁ w ≠ none
    · rw [imageOf_pos hex] at hw'
      obtain ⟨w, hwe, hne⟩ := hex
      refine ⟨w, hwe, ?_⟩
      cases h₁ : Pi₁ w with
      | none => exact absurd h₁ hne
      | some σ =>
        have h₂ := himg.fwd w σ (hs.left_some h₁).1
        rw [hwe, hw'] at h₂
        exact h₂.symm
    · rw [imageOf_neg hex] at hw'
      cases hw'

theorem IsImage.split {ρ : CapSubst} {Pi Pi₁ Pi₂ Pi' : PCtx} (himg : IsImage ρ Pi Pi')
    (hρ : ρ.InjOn Pi) (hs : Pi.Split Pi₁ Pi₂) :
    Pi'.Split (imageOf ρ Pi₁ Pi') (imageOf ρ Pi₂ Pi') := by
  intro w'
  by_cases h₁ : ∃ w, w.csubst ρ = w' ∧ Pi₁ w ≠ none
  · refine Or.inr ⟨imageOf_neg ?_, imageOf_pos h₁⟩
    rintro ⟨v, hve, hv⟩
    obtain ⟨w, hwe, hw⟩ := h₁
    have hvw : v = w :=
      hρ v w (hs.symm.left_ne_none hv) (hs.left_ne_none hw) (hve.trans hwe.symm)
    rw [hvw] at hv
    rcases hs w with ⟨e, _⟩ | ⟨e, _⟩
    · exact hw e
    · exact hv e
  · refine Or.inl ⟨imageOf_neg h₁, ?_⟩
    by_cases h₂ : ∃ w, w.csubst ρ = w' ∧ Pi₂ w ≠ none
    · exact imageOf_pos h₂
    · rw [imageOf_neg h₂]
      cases hp : Pi' w' with
      | none => rfl
      | some τ =>
        obtain ⟨w, hwe, hw⟩ := himg.bwd w' τ hp
        have hne : Pi w ≠ none := by rw [hw]; exact Option.some_ne_none _
        rcases hs w with ⟨_, e⟩ | ⟨_, e⟩
        · exact (h₂ ⟨w, hwe, by rw [e]; exact hne⟩).elim
        · exact (h₁ ⟨w, hwe, by rw [e]; exact hne⟩).elim

end PCtx

/-! ### Argument lists -/

section Args

variable {D : Decls} {Δ : NCtx} {Γ : Ctx}

/-- A capability substitution does not touch the value actuals. -/
theorem PArgs.csubst {sig : List ParamTy} {es : List Actual} (ρ : CapSubst)
    (h : PArgs D Δ Γ sig es) : PArgs D Δ Γ sig (es.map (Actual.csubst ρ)) := by
  induction h with
  | nil => exact .nil
  | val ht hg _ ih => exact .val ht hg ih
  | prom _ ih => exact .prom ih

theorem pOuts_map_csubst (ρ : CapSubst) : ∀ (sig : List ParamTy) (es : List Actual),
    pOuts sig (es.map (Actual.csubst ρ)) = pOuts sig es
  | [], [] => rfl
  | [], _ :: _ => rfl
  | .val .inp _ :: _, [] => rfl
  | .val .out _ :: _, [] => rfl
  | .prom _ :: _, [] => rfl
  | .val .out _ :: sig, .tm t :: es => by
    show t :: pOuts sig (es.map (Actual.csubst ρ)) = t :: pOuts sig es
    rw [pOuts_map_csubst ρ sig es]
  | .val .out _ :: sig, .cap _ :: es => pOuts_map_csubst ρ sig es
  | .val .inp _ :: sig, .tm _ :: es => pOuts_map_csubst ρ sig es
  | .val .inp _ :: sig, .cap _ :: es => pOuts_map_csubst ρ sig es
  | .prom _ :: sig, .tm _ :: es => pOuts_map_csubst ρ sig es
  | .prom _ :: sig, .cap _ :: es => pOuts_map_csubst ρ sig es

/-- `Π_args` of the substituted actuals is the image of `Π_args`. -/
theorem pCaps_map_csubst (ρ : CapSubst) : ∀ (sig : List ParamTy) (es : List Actual),
    pCaps sig (es.map (Actual.csubst ρ)) = (pCaps sig es).map (fun p => (p.1.csubst ρ, p.2))
  | [], [] => rfl
  | [], _ :: _ => rfl
  | .val _ _ :: _, [] => rfl
  | .prom _ :: _, [] => rfl
  | .val _ _ :: sig, .tm _ :: es => pCaps_map_csubst ρ sig es
  | .val _ _ :: sig, .cap _ :: es => pCaps_map_csubst ρ sig es
  | .prom _ :: sig, .tm _ :: es => pCaps_map_csubst ρ sig es
  | .prom τ :: sig, .cap w :: es => by
    show (w.csubst ρ, τ) :: pCaps sig (es.map (Actual.csubst ρ)) =
      (w.csubst ρ, τ) :: (pCaps sig es).map (fun p => (p.1.csubst ρ, p.2))
    rw [pCaps_map_csubst ρ sig es]

theorem map_fst_map_csubst (ρ : CapSubst) : ∀ cs : List (Cap × Ty),
    (cs.map (fun p => (p.1.csubst ρ, p.2))).map Prod.fst = (cs.map Prod.fst).map (Cap.csubst ρ)
  | [] => rfl
  | p :: cs => by
    show p.1.csubst ρ :: (cs.map (fun p => (p.1.csubst ρ, p.2))).map Prod.fst =
      p.1.csubst ρ :: (cs.map Prod.fst).map (Cap.csubst ρ)
    rw [map_fst_map_csubst ρ cs]

theorem pCaps_fst_csubst (ρ : CapSubst) (sig : List ParamTy) (es : List Actual) :
    (pCaps sig (es.map (Actual.csubst ρ))).map Prod.fst =
      ((pCaps sig es).map Prod.fst).map (Cap.csubst ρ) := by
  rw [pCaps_map_csubst]
  exact map_fst_map_csubst ρ _

variable {ρ : CapSubst} {Pi Pi' : PCtx} {sig : List ParamTy} {es : List Actual}

/-- The capabilities handed to a call are in `dom Π`. -/
theorem caps_dom (hcaps : ∀ w τ, (w, τ) ∈ pCaps sig es → Pi w = some τ) :
    ∀ w, w ∈ (pCaps sig es).map Prod.fst → Pi w ≠ none := by
  intro w hw
  obtain ⟨p, hp, hpw⟩ := List.mem_map.mp hw
  have hp' : Pi p.1 = some p.2 := hcaps p.1 p.2 hp
  rw [← hpw, hp']
  exact Option.some_ne_none _

/-- Linearity of the substituted actuals: this is where injectivity on the
whole of `dom Π` is used (R22). -/
theorem caps_nodup_csubst (hρ : ρ.InjOn Pi)
    (hcaps : ∀ w τ, (w, τ) ∈ pCaps sig es → Pi w = some τ)
    (hnd : ((pCaps sig es).map Prod.fst).Nodup) :
    ((pCaps sig (es.map (Actual.csubst ρ))).map Prod.fst).Nodup := by
  rw [pCaps_fst_csubst]
  exact nodup_map_of_inj
    (fun a b ha hb e => hρ a b (caps_dom hcaps a ha) (caps_dom hcaps b hb) e) hnd

/-- The substituted actuals are in `Πρ`, with the same types. -/
theorem caps_image (himg : PCtx.IsImage ρ Pi Pi')
    (hcaps : ∀ w τ, (w, τ) ∈ pCaps sig es → Pi w = some τ) :
    ∀ w σ, (w, σ) ∈ pCaps sig (es.map (Actual.csubst ρ)) → Pi' w = some σ := by
  intro w' σ hw'
  rw [pCaps_map_csubst] at hw'
  obtain ⟨p, hp, hpe⟩ := List.mem_map.mp hw'
  have hpe' : (p.1.csubst ρ, p.2) = (w', σ) := hpe
  obtain ⟨h₁, h₂⟩ := Prod.mk.inj hpe'
  have hp' : Pi p.1 = some p.2 := hcaps p.1 p.2 hp
  have h' := himg.fwd p.1 p.2 hp'
  rw [h₁, h₂] at h'
  exact h'

end Args

/-! ### v0.13: the promise variables a receive binds -/

theorem Cap.csubst_eraseL_mem {ρ : CapSubst} {ys : List Var} {y : Var} (h : y ∈ ys) :
    (Cap.pvar y).csubst (ρ.eraseL ys) = .pvar y := by
  simp [Cap.csubst, CapSubst.eraseL, h]

theorem Cap.csubst_eraseL_not {ρ : CapSubst} {ys : List Var} {w : Cap}
    (h : ∀ y, y ∈ ys → w ≠ .pvar y) : w.csubst (ρ.eraseL ys) = w.csubst ρ := by
  cases w with
  | fut φ => rfl
  | pvar z =>
    have hz : z ∉ ys := fun hm => h z hm rfl
    simp [Cap.csubst, CapSubst.eraseL, hz]

/-- A key of the capabilities a receive binds is one of its promise variables. -/
theorem mem_zip_pvar {ys : List Var} {σs : List Ty} {v : Cap}
    (h : v ∈ ((ys.map Cap.pvar).zip σs).map Prod.fst) : ∃ y, y ∈ ys ∧ v = .pvar y := by
  obtain ⟨p, hp, e⟩ := List.mem_map.mp h
  obtain ⟨y, hy, e'⟩ := List.mem_map.mp (List.of_mem_zip hp).1
  exact ⟨y, hy, by rw [← e, ← e']⟩

/-- `Π` extended by keys it lacks: the value at a key does not depend on `Π`. -/
theorem PCtx.insL_congr_mem {A B : PCtx} {v : Cap} :
    ∀ {L : List (Cap × Ty)}, v ∈ L.map Prod.fst → A.insL L v = B.insL L v
  | [], h => absurd h List.not_mem_nil
  | (w, τ) :: L, hv => by
    show (A.insL L).ins w τ v = (B.insL L).ins w τ v
    by_cases hvw : v = w
    · rw [hvw, PCtx.ins_same, PCtx.ins_same]
    · rw [PCtx.ins_other τ hvw, PCtx.ins_other τ hvw]
      exact PCtx.insL_congr_mem (List.mem_of_ne_of_mem hvw hv)

theorem PCtx.insL_not_mem {A : PCtx} {v : Cap} :
    ∀ {L : List (Cap × Ty)}, v ∉ L.map Prod.fst → A.insL L v = A v
  | [], _ => rfl
  | (w, τ) :: L, hv => by
    have hvw : v ≠ w := fun e => hv (by rw [e]; exact List.mem_cons_self)
    show (A.insL L).ins w τ v = A v
    rw [PCtx.ins_other τ hvw]
    exact PCtx.insL_not_mem (fun h => hv (List.mem_cons_of_mem _ h))

/-- (recv), (on): the received capabilities are their own image under `ρ` without
the binders, which are fresh for `Π` and for `Πρ`. -/
theorem PCtx.IsImage.insL_recv {ρ : CapSubst} {Pi Pi' : PCtx} (himg : PCtx.IsImage ρ Pi Pi')
    {ys : List Var} {σs : List Ty} (hy : ∀ y, y ∈ ys → Pi (.pvar y) = none)
    (hy' : ∀ y, y ∈ ys → Pi' (.pvar y) = none) :
    PCtx.IsImage (ρ.eraseL ys) (Pi.insL ((ys.map Cap.pvar).zip σs))
      (Pi'.insL ((ys.map Cap.pvar).zip σs)) where
  fwd := by
    intro v σ hv
    by_cases hm : v ∈ ((ys.map Cap.pvar).zip σs).map Prod.fst
    · obtain ⟨y, hyy, rfl⟩ := mem_zip_pvar hm
      rw [Cap.csubst_eraseL_mem hyy, PCtx.insL_congr_mem hm]
      exact hv
    · rw [PCtx.insL_not_mem hm] at hv
      have hnot : ∀ y, y ∈ ys → v ≠ .pvar y := fun y hyy e => by
        rw [e, hy y hyy] at hv; cases hv
      rw [Cap.csubst_eraseL_not hnot]
      have h' := himg.fwd v σ hv
      have hm' : v.csubst ρ ∉ ((ys.map Cap.pvar).zip σs).map Prod.fst := by
        intro hm'
        obtain ⟨y, hyy, e⟩ := mem_zip_pvar hm'
        rw [e, hy' y hyy] at h'
        cases h'
      rw [PCtx.insL_not_mem hm']
      exact h'
  bwd := by
    intro v' σ hv'
    by_cases hm : v' ∈ ((ys.map Cap.pvar).zip σs).map Prod.fst
    · obtain ⟨y, hyy, rfl⟩ := mem_zip_pvar hm
      refine ⟨.pvar y, Cap.csubst_eraseL_mem hyy, ?_⟩
      rw [PCtx.insL_congr_mem hm]
      exact hv'
    · rw [PCtx.insL_not_mem hm] at hv'
      obtain ⟨v, hve, hv⟩ := himg.bwd v' σ hv'
      have hnot : ∀ y, y ∈ ys → v ≠ .pvar y := fun y hyy e => by
        rw [e, hy y hyy] at hv; cases hv
      have hmv : v ∉ ((ys.map Cap.pvar).zip σs).map Prod.fst := by
        intro hmv
        obtain ⟨y, hyy, e⟩ := mem_zip_pvar hmv
        exact hnot y hyy e
      refine ⟨v, by rw [Cap.csubst_eraseL_not hnot]; exact hve, ?_⟩
      rw [PCtx.insL_not_mem hmv]
      exact hv

theorem CapSubst.InjOn.insL_recv {ρ : CapSubst} {Pi Pi' : PCtx} (hρ : ρ.InjOn Pi)
    (himg : PCtx.IsImage ρ Pi Pi') {ys : List Var} {σs : List Ty}
    (hy : ∀ y, y ∈ ys → Pi (.pvar y) = none) (hy' : ∀ y, y ∈ ys → Pi' (.pvar y) = none) :
    (ρ.eraseL ys).InjOn (Pi.insL ((ys.map Cap.pvar).zip σs)) := by
  have key : ∀ w, (Pi.insL ((ys.map Cap.pvar).zip σs)) w ≠ none →
      w ∉ ((ys.map Cap.pvar).zip σs).map Prod.fst →
      Pi w ≠ none ∧ (∀ y, y ∈ ys → w ≠ .pvar y) := by
    intro w hw hm
    rw [PCtx.insL_not_mem hm] at hw
    exact ⟨hw, fun y hyy e => hw (by rw [e]; exact hy y hyy)⟩
  intro w₁ w₂ h₁ h₂ e
  by_cases hm₁ : w₁ ∈ ((ys.map Cap.pvar).zip σs).map Prod.fst
  · obtain ⟨y₁, hy₁, rfl⟩ := mem_zip_pvar hm₁
    rw [Cap.csubst_eraseL_mem hy₁] at e
    by_cases hm₂ : w₂ ∈ ((ys.map Cap.pvar).zip σs).map Prod.fst
    · obtain ⟨y₂, hy₂, rfl⟩ := mem_zip_pvar hm₂
      rw [Cap.csubst_eraseL_mem hy₂] at e
      exact e
    · obtain ⟨hw₂, hn₂⟩ := key w₂ h₂ hm₂
      rw [Cap.csubst_eraseL_not hn₂] at e
      have h' := himg.ne_none hw₂
      rw [← e, hy' y₁ hy₁] at h'
      exact absurd rfl h'
  · obtain ⟨hw₁, hn₁⟩ := key w₁ h₁ hm₁
    rw [Cap.csubst_eraseL_not hn₁] at e
    by_cases hm₂ : w₂ ∈ ((ys.map Cap.pvar).zip σs).map Prod.fst
    · obtain ⟨y₂, hy₂, rfl⟩ := mem_zip_pvar hm₂
      rw [Cap.csubst_eraseL_mem hy₂] at e
      have h' := himg.ne_none hw₁
      rw [e, hy' y₂ hy₂] at h'
      exact absurd rfl h'
    · obtain ⟨hw₂, hn₂⟩ := key w₂ h₂ hm₂
      rw [Cap.csubst_eraseL_not hn₂] at e
      exact hρ w₁ w₂ hw₁ hw₂ e

/-! ### Lemma 2(i) -/

section PromiseSubst

variable {D : Decls} {O : VSet} {Γ : Ctx} {Δ : NCtx} {Pi : PCtx} {B : Proc} {ρ : CapSubst}

/-- At a binder `x`: if `ρ` sends no promise variable of `Π` to `x`, then `x` is free in
the image `Πρ` exactly when it is free in `Π`. -/
theorem PCtx.IsImage.pvar_none {ρ : CapSubst} {Pi Pi' : PCtx} (himg : PCtx.IsImage ρ Pi Pi')
    {x : Var} (hx : Pi (.pvar x) = none)
    (hr : ∀ u, Pi (.pvar u) ≠ none → ρ u ≠ some (.pvar x)) : Pi' (.pvar x) = none := by
  cases h : Pi' (.pvar x) with
  | none => rfl
  | some σ =>
    obtain ⟨w, hwe, hw⟩ := himg.bwd _ σ h
    cases w with
    | fut φ => cases hwe
    | pvar u =>
      have hne : Pi (.pvar u) ≠ none := by rw [hw]; exact Option.some_ne_none _
      cases hu : ρ u with
      | none =>
        have e : (Cap.pvar u).csubst ρ = .pvar u := by simp [Cap.csubst, hu]
        rw [e] at hwe
        have hux : u = x := Cap.pvar.inj hwe
        subst hux
        rw [hx] at hw
        cases hw
      | some c =>
        have e : (Cap.pvar u).csubst ρ = c := by simp [Cap.csubst, hu]
        rw [e] at hwe
        exact absurd (by rw [hu, hwe]) (hr u hne)

/-- Lemma 2(i) from injectivity alone, in the form the induction needs: `ρ` and `Πρ`
vary under the binders, and for every value or promise binder `x` of `B`, `ρ` sends no
promise variable of `Π` to `x` (so `x` stays free in `Πρ` where it is free in `Π`,
`IsImage.pvar_none`); the `ν`-bound futures of `B` are apart from `Πρ`. -/
theorem Typed.csubst_gen' (h : Typed D O Γ Δ Pi B) :
    ∀ {ρ : CapSubst} {Pi' : PCtx}, ρ.InjOn Pi → PCtx.IsImage ρ Pi Pi' →
      (∀ x, x ∈ B.bv → ∀ u, Pi (.pvar u) ≠ none → ρ u ≠ some (.pvar x)) →
      (∀ φ, φ ∈ B.bn → Pi' (.fut φ) = none) →
      Typed D O Γ Δ Pi' (B.csubst ρ) := by
  induction h with
  | nil ho hpi =>
    intro ρ Pi' _ himg _ _
    refine .nil ho (fun w => ?_)
    cases hw : Pi' w with
    | none => rfl
    | some τ =>
      obtain ⟨v, _, hv⟩ := himg.bwd w τ hw
      rw [hpi v] at hv
      cases hv
  | send hk gk ht gt _ ih =>
    intro ρ Pi' hρ himg hr hbn
    exact .send hk gk ht gt
      (ih hρ himg (fun x hx => hr x (Proc.mem_bv_act hx))
        (fun c hc => hbn c (Proc.mem_bn_act hc)))
  | @recv Γ Δ Pi k x τ B hk gk hx hpi hτm _ ih =>
    intro ρ Pi' hρ himg hr hbn
    exact .recv hk gk hx (himg.pvar_none hpi (hr x Proc.mem_bv_recv)) hτm
      (ih hρ himg (fun y hy => hr y (Proc.mem_bv_act hy))
        (fun c hc => hbn c (Proc.mem_bn_act hc)))
  | unify h₁ h₂ _ ih =>
    intro ρ Pi' hρ himg hr hbn
    exact .unify h₁ h₂
      (ih hρ himg (fun x hx => hr x (Proc.mem_bv_act hx))
        (fun c hc => hbn c (Proc.mem_bn_act hc)))
  | @bind Γ Δ Pi w t τ B hw ht gt _ ih =>
    intro ρ Pi' hρ himg hr hbn
    have hwne : Pi w ≠ none := by rw [hw]; exact Option.some_ne_none _
    have hρ₁ : ρ.InjOn (Pi.erase w) := hρ.anti (fun _ hv => PCtx.erase_ne_none hv)
    exact .bind (himg.fwd w τ hw) ht gt
      (ih hρ₁ (himg.erase hρ hwne)
        (fun x hx u hu => hr x (Proc.mem_bv_act hx) u (PCtx.erase_ne_none hu))
        (fun c hc => PCtx.erase_eq_none (hbn c (Proc.mem_bn_act hc))))
  | @wait Γ Δ Pi k x τ B hk gk hx hpi _ ih =>
    intro ρ Pi' hρ himg hr hbn
    exact .wait hk gk hx (himg.pvar_none hpi (hr x Proc.mem_bv_wait))
      (ih hρ himg (fun y hy => hr y (Proc.mem_bv_act hy))
        (fun c hc => hbn c (Proc.mem_bn_act hc)))
  | @call Γ Δ Pi q sig es B hs ha hnd hcaps _ ih =>
    intro ρ Pi' hρ himg hr hbn
    have hρ₁ : ρ.InjOn (Pi.eraseL ((pCaps sig es).map Prod.fst)) :=
      hρ.anti (fun _ hv => PCtx.eraseL_ne_none hv)
    have hP' : Typed D O (Γ.mark (Term.varsL (pOuts sig es))) Δ
        (Pi'.eraseL (((pCaps sig es).map Prod.fst).map (Cap.csubst ρ))) (B.csubst ρ) :=
      ih hρ₁ (himg.eraseL hρ (caps_dom hcaps))
        (fun x hx u hu => hr x (Proc.mem_bv_act hx) u (PCtx.eraseL_ne_none hu))
        (fun c hc => PCtx.eraseL_eq_none (hbn c (Proc.mem_bn_act hc)))
    show Typed D O Γ Δ Pi' (.act (.call q (es.map (Actual.csubst ρ))) (B.csubst ρ))
    refine .call hs (ha.csubst ρ) (caps_nodup_csubst hρ hcaps hnd) (caps_image himg hcaps) ?_
    rw [pCaps_fst_csubst, pOuts_map_csubst]
    exact hP'
  | @spawn Γ Δ Pi q sig es B hs hai ha hnd hcaps _ ih =>
    intro ρ Pi' hρ himg hr hbn
    have hρ₁ : ρ.InjOn (Pi.eraseL ((pCaps sig es).map Prod.fst)) :=
      hρ.anti (fun _ hv => PCtx.eraseL_ne_none hv)
    have hP' : Typed D O Γ Δ
        (Pi'.eraseL (((pCaps sig es).map Prod.fst).map (Cap.csubst ρ))) (B.csubst ρ) :=
      ih hρ₁ (himg.eraseL hρ (caps_dom hcaps))
        (fun x hx u hu => hr x (Proc.mem_bv_act hx) u (PCtx.eraseL_ne_none hu))
        (fun c hc => PCtx.eraseL_eq_none (hbn c (Proc.mem_bn_act hc)))
    show Typed D O Γ Δ Pi' (.act (.spawn q (es.map (Actual.csubst ρ))) (B.csubst ρ))
    refine .spawn hs hai (ha.csubst ρ) (caps_nodup_csubst hρ hcaps hnd)
      (caps_image himg hcaps) ?_
    rw [pCaps_fst_csubst]
    exact hP'
  | once hq _ ih =>
    intro ρ Pi' hρ himg hr hbn
    exact .once hq
      (ih hρ himg (fun x hx => hr x (Proc.mem_bv_act hx))
        (fun c hc => hbn c (Proc.mem_bn_act hc)))
  | ite hq _ _ ih₁ ih₂ =>
    intro ρ Pi' hρ himg hr hbn
    exact .ite hq
      (ih₁ hρ himg (fun x hx => hr x (Proc.mem_bv_ite_left hx))
        (fun c hc => hbn c (Proc.mem_bn_ite_left hc)))
      (ih₂ hρ himg (fun x hx => hr x (Proc.mem_bv_ite_right hx))
        (fun c hc => hbn c (Proc.mem_bn_ite_right hc)))
  | all hq ht gt hd hnf hgpu _ ih =>
    intro ρ Pi' hρ himg hr hbn
    exact .all hq ht gt hd hnf hgpu
      (ih hρ himg (fun x hx => hr x (Proc.mem_bv_act hx))
        (fun c hc => hbn c (Proc.mem_bn_act hc)))
  | @par Γ Δ Pi Pi₁ Pi₂ P Q hs _ _ ih₁ ih₂ =>
    intro ρ Pi' hρ himg hr hbn
    have hρ₁ : ρ.InjOn Pi₁ := hρ.anti (fun _ hv => hs.left_ne_none hv)
    have hρ₂ : ρ.InjOn Pi₂ := hρ.anti (fun _ hv => hs.symm.left_ne_none hv)
    exact .par (himg.split hρ hs)
      (ih₁ hρ₁ (himg.imageOf_left hs)
        (fun x hx u hu => hr x (Proc.mem_bv_par_left hx) u (hs.left_ne_none hu))
        (fun c hc => PCtx.imageOf_of_none (hbn c (Proc.mem_bn_par_left hc))))
      (ih₂ hρ₂ (himg.imageOf_left hs.symm)
        (fun x hx u hu => hr x (Proc.mem_bv_par_right hx) u (hs.symm.left_ne_none hu))
        (fun c hc => PCtx.imageOf_of_none (hbn c (Proc.mem_bn_par_right hc))))
  | newc hc _ ih =>
    intro ρ Pi' hρ himg hr hbn
    exact .newc hc
      (ih hρ himg (fun x hx => hr x (Proc.mem_bv_newc hx))
        (fun c' hc' => hbn c' (Proc.mem_bn_newc hc')))
  | @newf Γ Δ Pi φ τ B hφ hpi hB ih =>
    intro ρ Pi' hρ himg hr hbn
    have hφ' : Pi' (.fut φ) = none := hbn φ Proc.mem_bn_newf_self
    refine .newf hφ hφ'
      (ih (hρ.ins_fut himg hφ' τ) (himg.ins_fut hφ' τ) (fun x hx u hu => ?_) (fun c hc => ?_))
    · have hne : Cap.pvar u ≠ Cap.fut φ := by
        intro e
        cases e
      rw [PCtx.ins_other _ hne] at hu
      exact hr x (Proc.mem_bv_newf hx) u hu
    · have hcφ : c ≠ φ := (NCtx.ext_eq_none (hB.bn_fresh c hc)).2
      have hne : Cap.fut c ≠ Cap.fut φ := fun e => hcφ (Cap.fut.inj e)
      rw [PCtx.ins_other _ hne]
      exact hbn c (Proc.mem_bn_newf hc)
  | @ex Γ Δ Pi x τ B hx hpi _ ih =>
    intro ρ Pi' hρ himg hr hbn
    exact .ex hx (himg.pvar_none hpi (hr x Proc.mem_bv_ex_self))
      (ih hρ himg (fun y hy => hr y (Proc.mem_bv_ex hy))
        (fun c hc => hbn c (Proc.mem_bn_ex hc)))
  | @sendc Γ Δ Pi k t τ σs ws B hk gk ht gt hnd hlen hcaps _ ih =>
    intro ρ Pi' hρ himg hr hbn
    have hdom : ∀ w, w ∈ ws → Pi w ≠ none := by
      intro w hw
      obtain ⟨σ, hσ⟩ := List.exists_mem_zip_left hw hlen
      rw [hcaps w σ hσ]; exact Option.some_ne_none _
    have hρ₁ : ρ.InjOn (Pi.eraseL ws) := hρ.anti (fun _ hv => PCtx.eraseL_ne_none hv)
    have hP' := ih hρ₁ (himg.eraseL hρ hdom)
      (fun x hx u hu => hr x (Proc.mem_bv_act hx) u (PCtx.eraseL_ne_none hu))
      (fun c hc => PCtx.eraseL_eq_none (hbn c (Proc.mem_bn_act hc)))
    show Typed D O Γ Δ Pi' (.act (.sendc k t (ws.map (Cap.csubst ρ))) (B.csubst ρ))
    refine .sendc hk gk ht gt
      (nodup_map_of_inj (fun a b ha hb e => hρ a b (hdom a ha) (hdom b hb) e) hnd)
      (by rw [List.length_map]; exact hlen) ?_ hP'
    intro w' σ hw'
    rw [List.zip_map_left] at hw'
    obtain ⟨⟨w, σ₀⟩, hm, e⟩ := List.mem_map.mp hw'
    simp only [Prod.map, Prod.mk.injEq, id] at e
    obtain ⟨rfl, rfl⟩ := e
    exact himg.fwd w σ₀ (hcaps w σ₀ hm)
  | @recvc Γ Δ Pi k x ys τ σs B hk gk hx hpi hys hnd hlen hτm _ ih =>
    intro ρ Pi' hρ himg hr hbn
    have hy : ∀ y, y ∈ ys → Pi (.pvar y) = none := fun y hy => (hys y hy).2
    have hy' : ∀ y, y ∈ ys → Pi' (.pvar y) = none := fun y hyy =>
      himg.pvar_none (hy y hyy) (hr y (List.mem_cons_of_mem _ (List.mem_append_left _ hyy)))
    have hP' := ih (hρ.insL_recv himg hy hy') (himg.insL_recv hy hy')
      (fun z hz u hu => by
        by_cases hu' : u ∈ ys
        · simp [CapSubst.eraseL, hu']
        · have hm : Cap.pvar u ∉ ((ys.map Cap.pvar).zip σs).map Prod.fst := by
            intro hm
            obtain ⟨y, hyy, e⟩ := mem_zip_pvar hm
            exact hu' (Cap.pvar.inj e ▸ hyy)
          rw [PCtx.insL_not_mem hm] at hu
          simp only [CapSubst.eraseL, hu', ite_false]
          exact hr z (List.mem_cons_of_mem _ (List.mem_append_right _ hz)) u hu)
      (fun c hc => by
        have hm : Cap.fut c ∉ ((ys.map Cap.pvar).zip σs).map Prod.fst := by
          intro hm
          obtain ⟨y, _, e⟩ := mem_zip_pvar hm
          cases e
        rw [PCtx.insL_not_mem hm]
        exact hbn c hc)
    exact .recvc hk gk hx (himg.pvar_none hpi (hr x List.mem_cons_self))
      (fun y hyy => ⟨(hys y hyy).1, hy' y hyy⟩) hnd hlen hτm hP'
  | @on Γ Δ Pi k x ys τ σs B Q hk gk hx hpi hys hnd hlen hτm _ _ ih₁ ih₂ =>
    intro ρ Pi' hρ himg hr hbn
    have hy : ∀ y, y ∈ ys → Pi (.pvar y) = none := fun y hy => (hys y hy).2
    have hy' : ∀ y, y ∈ ys → Pi' (.pvar y) = none := fun y hyy =>
      himg.pvar_none (hy y hyy) (hr y (List.mem_cons_of_mem _ (List.mem_append_left _ hyy)))
    have hP' := ih₁ (hρ.insL_recv himg hy hy') (himg.insL_recv hy hy')
      (fun z hz u hu => by
        by_cases hu' : u ∈ ys
        · simp [CapSubst.eraseL, hu']
        · have hm : Cap.pvar u ∉ ((ys.map Cap.pvar).zip σs).map Prod.fst := by
            intro hm
            obtain ⟨y, hyy, e⟩ := mem_zip_pvar hm
            exact hu' (Cap.pvar.inj e ▸ hyy)
          rw [PCtx.insL_not_mem hm] at hu
          simp only [CapSubst.eraseL, hu', ite_false]
          exact hr z (List.mem_cons_of_mem _ (List.mem_append_right _
            (List.mem_append_left _ hz))) u hu)
      (fun c hc => by
        have hm : Cap.fut c ∉ ((ys.map Cap.pvar).zip σs).map Prod.fst := by
          intro hm
          obtain ⟨y, _, e⟩ := mem_zip_pvar hm
          cases e
        rw [PCtx.insL_not_mem hm]
        exact hbn c (List.mem_append_left _ hc))
    have hQ' := ih₂ hρ himg
      (fun z hz => hr z (List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_append_right _ hz))))
      (fun c hc => hbn c (List.mem_append_right _ hc))
    exact .on hk gk hx (himg.pvar_none hpi (hr x List.mem_cons_self))
      (fun y hyy => ⟨(hys y hyy).1, hy' y hyy⟩) hnd hlen hτm hP' hQ'
  | @group Γ Δ Pi w q sig es B hs hai ha hnd hcaps hw hpw _ ih =>
    intro ρ Pi' hρ himg hr hbn
    have hcs : ∀ w' τ, (w', τ) ∈ (w, Ty.outcome) :: pCaps sig es → Pi w' = some τ := by
      intro w' τ hm
      rcases List.mem_cons.mp hm with e | hm
      · cases e; exact hpw
      · exact hcaps w' τ hm
    have hdom : ∀ w', w' ∈ w :: (pCaps sig es).map Prod.fst → Pi w' ≠ none := by
      intro w' hw'
      rcases List.mem_cons.mp hw' with e | hw'
      · rw [e, hpw]; exact Option.some_ne_none _
      · exact caps_dom hcaps w' hw'
    have hρ₁ : ρ.InjOn (Pi.eraseL (w :: (pCaps sig es).map Prod.fst)) :=
      hρ.anti (fun _ hv => PCtx.eraseL_ne_none hv)
    have hP' := ih hρ₁ (himg.eraseL hρ hdom)
      (fun x hx u hu => hr x (Proc.mem_bv_act hx) u (PCtx.eraseL_ne_none hu))
      (fun c hc => PCtx.eraseL_eq_none (hbn c (Proc.mem_bn_act hc)))
    show Typed D O Γ Δ Pi' (.act (.group (w.csubst ρ) q (es.map (Actual.csubst ρ))) (B.csubst ρ))
    refine .group hs hai (ha.csubst ρ) (caps_nodup_csubst hρ hcaps hnd)
      (caps_image himg hcaps) ?_ (himg.fwd w _ hpw) ?_
    · rw [pCaps_fst_csubst]
      intro hm
      obtain ⟨w₀, hw₀, e⟩ := List.mem_map.mp hm
      have := hρ w₀ w (caps_dom hcaps w₀ hw₀) (by rw [hpw]; exact Option.some_ne_none _) e
      rw [this] at hw₀
      exact hw hw₀
    · rw [pCaps_fst_csubst]
      exact hP'
  | newce hc hcp hcm h₁ h₂ h₃ _ ih =>
    intro ρ Pi' hρ himg hr hbn
    exact .newce hc hcp hcm h₁ h₂ h₃
      (ih hρ himg (fun x hx => hr x hx)
        (fun c' hc' => hbn c' (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
          (List.mem_cons_of_mem _ hc')))))

/-- Lemma 2(i) from injectivity alone. `Pi'` is `Πρ`. The value binders and
the `ν`-bound futures of `B` are apart from `Πρ`: `Proc.csubst` does not
rename binders, and the rules (recv), (wait), (exists), (newf) ask for a
binder outside the linear context. -/
theorem Typed.csubst_gen (h : Typed D O Γ Δ Pi B) :
    ∀ {Pi' : PCtx}, ρ.InjOn Pi → PCtx.IsImage ρ Pi Pi' →
      (∀ x, x ∈ B.bv → Pi' (.pvar x) = none) → (∀ φ, φ ∈ B.bn → Pi' (.fut φ) = none) →
      Typed D O Γ Δ Pi' (B.csubst ρ) := by
  intro Pi' hρ himg hbv hbn
  refine h.csubst_gen' hρ himg (fun x hx u hu e => ?_) hbn
  have h' := himg.ne_none hu
  have e' : (Cap.pvar u).csubst ρ = .pvar x := by simp [Cap.csubst, e]
  rw [e', hbv x hx] at h'
  exact h' rfl

/-- **Lemma 2(i) (Promise substitution).** Let `O;Γ;Δ;Π ⊢ B` and let `ρ` be a
capability substitution for `Π`, injective on the whole of `dom Π` and
compatible with `Γ`. Then `O;Γ;Δ;Πρ ⊢ Bρ`, for a representative of `B` whose
value binders and `ν`-bound futures are apart from `Πρ`. -/
theorem lemma2_i {Pi' : PCtx} (h : Typed D O Γ Δ Pi B) (hρ : CapSubstFor ρ Pi Γ)
    (himg : PCtx.IsImage ρ Pi Pi')
    (hbv : ∀ x, x ∈ B.bv → Pi' (.pvar x) = none)
    (hbn : ∀ φ, φ ∈ B.bn → Pi' (.fut φ) = none) :
    Typed D O Γ Δ Pi' (B.csubst ρ) :=
  h.csubst_gen hρ.inj himg hbv hbn

/-- Lemma 2(i), the result is a well-formed judgment over the mixed context
`Γ`, `Πρ`: this is what compatibility with `Γ` is for. -/
theorem lemma2_i_wf {Pi' : PCtx} (hwf : WF O Γ Pi) (hρ : CapSubstFor ρ Pi Γ)
    (himg : PCtx.IsImage ρ Pi Pi') : WF O Γ Pi' where
  obl := hwf.obl
  mixed := by
    intro x hx
    cases hp : Pi' (.pvar x) with
    | none => rfl
    | some τ =>
      obtain ⟨w, hwe, hw⟩ := himg.bwd (.pvar x) τ hp
      have hne : Pi w ≠ none := by rw [hw]; exact Option.some_ne_none _
      exact absurd (hρ.compat w x hne hwe) hx

end PromiseSubst

end StreamLog
