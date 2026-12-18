/-
StreamLog v0.10.1, §4.2: substitution.

One general statement, `Typed.subst_gen`, about a substitution that is typed
from a context `Γ` into a context `Γ'`, and its three uses:

* Lemma 1, for an admissible substitution, with `Γ' = Γθ`;
* Lemma 4(i), for a realization `ρ : Γ ⇒ Γ'`;
* Lemma 3, for one parameter, `[y ↦ t]`.

The specification proves Lemma 4(i) from Lemma 1 by renaming the source
context apart and weakening into the union (three steps), because a
realization is not admissible for its source context (R5). The general
statement makes the detour unnecessary: it never asks the substitution to be
idempotent, only to be typed from `Γ` into `Γ'`.

`Pi` stands for the linear context `Π` of the specification.
-/
import StreamLog.Weaken

namespace StreamLog

/-- `θ` is typed from `Γ` into `Γ'` (under `Δ`): its domain is in `Γ`, the
image of a variable has the type of the variable, and the image of a ground
variable is ground. Admissible substitutions (with `Γ' = Γθ`), realizations
and parameter instantiations are all of this kind. -/
structure SubstTyped (D : Decls) (Δ : NCtx) (Γ : Ctx) (θ : Subst) (Γ' : Ctx) : Prop where
  dom : ∀ x, θ x ≠ none → Γ x ≠ none
  ty : ∀ x τ m, Γ x = some (τ, m) → HasTy D Δ Γ' (θ.app x) τ
  gr : ∀ x τ, Γ x = some (τ, Mode.g) → Γ'.gr (θ.app x)

namespace SubstTyped

variable {D : Decls} {Δ : NCtx} {Γ Γ' : Ctx} {θ : Subst}

/-- A variable outside `Γ` is outside `dom θ`. -/
theorem fresh (hθ : SubstTyped D Δ Γ θ Γ') {x : Var} (hx : Γ x = none) : θ x = none := by
  cases h : θ x with
  | none => rfl
  | some t => exact absurd hx (hθ.dom x (by simp [h]))

/-- Term premises carry over (the general form of (F1)). -/
theorem hasTy (hθ : SubstTyped D Δ Γ θ Γ') {t : Term} {τ : Ty} (h : HasTy D Δ Γ t τ) :
    HasTy D Δ Γ' (t.subst θ) τ := by
  induction h with
  | @var Γ x τ m h =>
    simp only [Term.subst]
    exact hθ.ty x τ m h
  | const h => exact .const h
  | @con Γ g args τs δ targs hs hl _ ih =>
    simp only [Term.subst]
    refine .con hs (by simpa using hl) (fun p hp => ?_)
    rw [Term.substL_eq_map, List.zip_map_left] at hp
    obtain ⟨p₀, hp₀, rfl⟩ := List.mem_map.mp hp
    exact ih p₀ hp₀ hθ
  | chan h => exact .chan h
  | fut h => exact .fut h
  | sndEnd h => exact .sndEnd h
  | rcvEnd h => exact .rcvEnd h
  | @set Γ vs τ h hnf _ =>
    simp only [Term.subst]
    have : Term.substL θ vs = vs := Term.substL_eq_self (fun x hx => by
      obtain ⟨v, hv, hxv⟩ := Term.mem_varsL.mp hx
      exact absurd rfl ((h v hv).vars_dom x hxv))
    rw [this]
    exact .set h hnf

/-- Groundness premises carry over (the general form of (F2)). -/
theorem gr_subst (hθ : SubstTyped D Δ Γ θ Γ') {t : Term} (h : Γ.gr t) :
    Γ'.gr (t.subst θ) := by
  intro z hz
  obtain ⟨x, hx, hzx⟩ := (Term.mem_vars_subst t).mp hz
  obtain ⟨τ, hτ⟩ := Ctx.isG_iff.mp (h x hx)
  exact hθ.gr x τ hτ z hzx

/-- The premise of (end) carries over (the general form of (F6)). -/
theorem act_obl (hθ : SubstTyped D Δ Γ θ Γ') {O : VSet} (ho : ∀ x, O x → Γ.isG x = true) :
    ∀ z, O.act θ z → Γ'.isG z = true := by
  rintro z ⟨x, hx, hz⟩
  obtain ⟨τ, hτ⟩ := Ctx.isG_iff.mp (ho x hx)
  exact hθ.gr x τ hτ z hz

theorem weaken (hθ : SubstTyped D Δ Γ θ Γ') {Γ'' : Ctx} (hle : Γ'.Le Γ'') :
    SubstTyped D Δ Γ θ Γ'' where
  dom := hθ.dom
  ty := fun x τ m h => (hθ.ty x τ m h).weaken hle
  gr := fun x τ h => hle.gr (hθ.gr x τ h)

theorem weaken_names (hθ : SubstTyped D Δ Γ θ Γ') {Δp : NCtx} (hΔ : Δ.Le Δp) :
    SubstTyped D Δp Γ θ Γ' where
  dom := hθ.dom
  ty := fun x τ m h => (hθ.ty x τ m h).weaken_names hΔ
  gr := hθ.gr

/-- Marking (the general form of (F3)): if the target marks the images of the
variables that the source marks, `θ` stays typed. -/
theorem mark (hθ : SubstTyped D Δ Γ θ Γ') (xs zs : List Var)
    (himg : ∀ x, x ∈ xs → ∀ z, z ∈ (θ.app x).vars → z ∈ zs) :
    SubstTyped D Δ (Γ.mark xs) θ (Γ'.mark zs) where
  dom := fun x hx h => hθ.dom x hx (Ctx.mark_eq_none.mp h)
  ty := fun x τ m h => by
    obtain ⟨m₀, h₀, _⟩ := Ctx.mark_eq_some.mp h
    exact (hθ.ty x τ m₀ h₀).weaken (Ctx.le_mark _ _)
  gr := fun x τ h => by
    obtain ⟨m₀, h₀, hm⟩ := Ctx.mark_eq_some.mp h
    by_cases hx : x ∈ xs
    · intro z hz
      have hne : Γ' z ≠ none := (hθ.ty x τ m₀ h₀).vars_dom z hz
      exact Ctx.isG_mark.mpr (Or.inr ⟨himg x hx z hz, hne⟩)
    · rw [ite_eq_right hx] at hm
      rw [← hm] at h₀
      exact (Ctx.le_mark _ _).gr (hθ.gr x τ h₀)

/-- Unification marking (the general form of (F4)). The target context is the
one that (unify) asks for after the substitution, `Γ' ⊕ [t₁θ = t₂θ]`; it may
mark more than the image of `Γ ⊕ [t₁ = t₂]`, which is harmless here. -/
theorem markEq (hθ : SubstTyped D Δ Γ θ Γ') (t₁ t₂ : Term) :
    SubstTyped D Δ (Γ.markEq t₁ t₂) θ (Γ'.markEq (t₁.subst θ) (t₂.subst θ)) := by
  by_cases h : Γ.gr t₁ ∨ Γ.gr t₂
  · rw [Ctx.markEq_of_ground h, Ctx.markEq_of_ground (h.imp hθ.gr_subst hθ.gr_subst)]
    refine hθ.mark _ _ (fun x hx z hz => ?_)
    rcases List.mem_append.mp hx with hx | hx
    · exact List.mem_append.mpr (Or.inl ((Term.mem_vars_subst t₁).mpr ⟨x, hx, hz⟩))
    · exact List.mem_append.mpr (Or.inr ((Term.mem_vars_subst t₂).mpr ⟨x, hx, hz⟩))
  · have h₁ : ¬ Γ.gr t₁ := fun h' => h (Or.inl h')
    have h₂ : ¬ Γ.gr t₂ := fun h' => h (Or.inr h')
    rw [Ctx.markEq_of_not_ground h₁ h₂]
    exact hθ.weaken (Ctx.le_markEq _ _ _)

/-- Binders (the general form of (F5)): a variable that is fresh for `Γ` and
for `Γ'` may be added to both. -/
theorem ext (hθ : SubstTyped D Δ Γ θ Γ') {x : Var} (hx : Γ x = none) (hx' : Γ' x = none)
    (τ : Ty) (m : Mode) : SubstTyped D Δ (Γ.ext x τ m) θ (Γ'.ext x τ m) where
  dom := fun y hy => by
    have hne : y ≠ x := fun e => hθ.dom y hy (e ▸ hx)
    rw [Ctx.ext_other _ _ hne]
    exact hθ.dom y hy
  ty := fun y σ m' hy => by
    by_cases hyx : y = x
    · rw [hyx] at hy
      rw [Ctx.ext_same] at hy
      cases hy
      rw [hyx, Subst.app_of_none (hθ.fresh hx)]
      exact .var (Ctx.ext_same _ _ _ _)
    · rw [Ctx.ext_other _ _ hyx] at hy
      exact (hθ.ty y σ m' hy).weaken (Ctx.le_ext hx' τ m)
  gr := fun y σ hy => by
    by_cases hyx : y = x
    · rw [hyx] at hy
      rw [Ctx.ext_same] at hy
      cases hy
      rw [hyx, Subst.app_of_none (hθ.fresh hx)]
      intro z hz
      simp [Term.vars] at hz
      rw [hz]
      exact Ctx.isG_of (Ctx.ext_same _ _ _ _)
    · rw [Ctx.ext_other _ _ hyx] at hy
      exact (Ctx.le_ext hx' τ m).gr (hθ.gr y σ hy)

/-- The tuple of an aggregate (§1.4: pairwise distinct, fresh for `Γ` and for `Γ'`) may
be added to both. -/
theorem extL : ∀ {Γ₀ Γ₀' : Ctx} {zs : List (Var × Ty)}, SubstTyped D Δ Γ₀ θ Γ₀' →
    (∀ z, z ∈ zs → Γ₀ z.1 = none) → (∀ z, z ∈ zs → Γ₀' z.1 = none) → (zs.map Prod.fst).Nodup →
      SubstTyped D Δ (Γ₀.extL zs) θ (Γ₀'.extL zs)
  | _, _, [], hθ, _, _, _ => hθ
  | _, _, z :: zs, hθ, hz, hz', hnd => by
    have hnd' : z.1 ∉ zs.map Prod.fst ∧ (zs.map Prod.fst).Nodup := List.nodup_cons.mp hnd
    have hne : ∀ z', z' ∈ zs → z'.1 ≠ z.1 := fun z' hz₀ e =>
      hnd'.1 (List.mem_map.mpr ⟨z', hz₀, e⟩)
    exact extL (zs := zs) (hθ.ext (hz z List.mem_cons_self) (hz' z List.mem_cons_self) z.2 .u)
      (fun z' hz₀ => by
        rw [Ctx.ext_other _ _ (hne z' hz₀)]; exact hz z' (List.mem_cons_of_mem _ hz₀))
      (fun z' hz₀ => by
        rw [Ctx.ext_other _ _ (hne z' hz₀)]; exact hz' z' (List.mem_cons_of_mem _ hz₀))
      hnd'.2

end SubstTyped

theorem Subst.eraseL_of_none {θ : Subst} : ∀ (xs : List Var), (∀ x, x ∈ xs → θ x = none) →
    θ.eraseL xs = θ
  | [], _ => rfl
  | x :: xs, h => by
    show (θ.erase x).eraseL xs = θ
    rw [Subst.erase_of_none (h x List.mem_cons_self)]
    exact Subst.eraseL_of_none xs (fun y hy => h y (List.mem_cons_of_mem _ hy))

/-! ### Argument lists and queries -/

section Args

variable {D : Decls} {Δ : NCtx} {Γ Γ' Γ₁ : Ctx} {θ : Subst}

theorem QArgs.subst {sig : List (IO × Ty)} {ū : List Term} (h : QArgs D Δ Γ sig ū)
    (hθ : SubstTyped D Δ Γ θ Γ') : QArgs D Δ Γ' sig (Term.substL θ ū) := by
  induction h with
  | nil => exact .nil
  | cons ht hg _ ih => exact .cons (hθ.hasTy ht) (fun hm => hθ.gr_subst (hg hm)) ih

/-- `out(ūθ) = out(ū)θ`. -/
theorem qOuts_substL (θ : Subst) : ∀ (sig : List (IO × Ty)) (ū : List Term),
    qOuts sig (Term.substL θ ū) = Term.substL θ (qOuts sig ū)
  | [], [] => rfl
  | [], _ :: _ => rfl
  | (.out, _) :: _, [] => rfl
  | (.inp, _) :: _, [] => rfl
  | (.out, _) :: sig, u :: ū => by
    show u.subst θ :: qOuts sig (Term.substL θ ū) = u.subst θ :: Term.substL θ (qOuts sig ū)
    rw [qOuts_substL θ sig ū]
  | (.inp, _) :: sig, _ :: ū => qOuts_substL θ sig ū

/-- (query) under a typed substitution: `Γ';Δ ⊢q p(ūθ) ⇒ Γ' ⊕ g(out(ūθ))`,
and `θ` is typed from the continuation context into that one. -/
theorem Query.subst {p : PredSym} {ū : List Term} (h : Query D Δ Γ p ū Γ₁)
    (hθ : SubstTyped D Δ Γ θ Γ') :
    ∃ Γ₁', Query D Δ Γ' p (Term.substL θ ū) Γ₁' ∧ SubstTyped D Δ Γ₁ θ Γ₁' := by
  obtain ⟨sig, hs, ha, e⟩ := h
  rw [e]
  refine ⟨Γ'.mark (Term.varsL (qOuts sig (Term.substL θ ū))),
    ⟨sig, hs, ha.subst hθ, rfl⟩, ?_⟩
  refine hθ.mark _ _ (fun x hx z hz => ?_)
  rw [qOuts_substL]
  exact (Term.mem_varsL_substL _).mpr ⟨x, hx, hz⟩

theorem PArgs.subst {sig : List ParamTy} {es : List Actual} (h : PArgs D Δ Γ sig es)
    (hθ : SubstTyped D Δ Γ θ Γ') : PArgs D Δ Γ' sig (es.map (Actual.subst θ)) := by
  induction h with
  | nil => exact .nil
  | val ht hg _ ih => exact .val (hθ.hasTy ht) (fun hm => hθ.gr_subst (hg hm)) ih
  | prom _ ih => exact .prom ih

/-- `out(ēθ) = out(ē)θ`. -/
theorem pOuts_map_subst (θ : Subst) : ∀ (sig : List ParamTy) (es : List Actual),
    pOuts sig (es.map (Actual.subst θ)) = Term.substL θ (pOuts sig es)
  | [], [] => rfl
  | [], _ :: _ => rfl
  | .val .inp _ :: _, [] => rfl
  | .val .out _ :: _, [] => rfl
  | .prom _ :: _, [] => rfl
  | .val .out _ :: sig, .tm t :: es => by
    show t.subst θ :: pOuts sig (es.map (Actual.subst θ)) =
      t.subst θ :: Term.substL θ (pOuts sig es)
    rw [pOuts_map_subst θ sig es]
  | .val .out _ :: sig, .cap _ :: es => pOuts_map_subst θ sig es
  | .val .inp _ :: sig, .tm _ :: es => pOuts_map_subst θ sig es
  | .val .inp _ :: sig, .cap _ :: es => pOuts_map_subst θ sig es
  | .prom _ :: sig, .tm _ :: es => pOuts_map_subst θ sig es
  | .prom _ :: sig, .cap _ :: es => pOuts_map_subst θ sig es

/-- A value substitution does not touch the promise actuals. -/
theorem pCaps_map_subst (θ : Subst) : ∀ (sig : List ParamTy) (es : List Actual),
    pCaps sig (es.map (Actual.subst θ)) = pCaps sig es
  | [], [] => rfl
  | [], _ :: _ => rfl
  | .val _ _ :: _, [] => rfl
  | .prom _ :: _, [] => rfl
  | .val _ _ :: sig, .tm _ :: es => pCaps_map_subst θ sig es
  | .val _ _ :: sig, .cap _ :: es => pCaps_map_subst θ sig es
  | .prom _ :: sig, .tm _ :: es => pCaps_map_subst θ sig es
  | .prom τ :: sig, .cap w :: es => by
    show (w, τ) :: pCaps sig (es.map (Actual.subst θ)) = (w, τ) :: pCaps sig es
    rw [pCaps_map_subst θ sig es]

end Args

/-! ### The general substitution lemma -/

section General

variable {D : Decls} {O : VSet} {Γ : Ctx} {Δ : NCtx} {Pi : PCtx} {P : Proc}

/-- If `O;Γ;Δ;Π ⊢ P`, `θ` is typed from `Γ` into `Γ'`, and the binders of `P`
are fresh for `Γ'`, then `Oθ;Γ';Δ;Π ⊢ Pθ`.

Every case is a commutation: term premises by `SubstTyped.hasTy`, groundness
premises by `SubstTyped.gr_subst`, the continuation contexts by
`SubstTyped.mark`, `.markEq` and `.ext`. `ν`-bound names are automatically
apart from the names in the image of `θ`, because the image is typed under
`Δ` and (newc), (newf) take a name outside `Δ`. -/
theorem Typed.subst_gen (h : Typed D O Γ Δ Pi P) :
    ∀ {θ : Subst} {Γ' : Ctx}, SubstTyped D Δ Γ θ Γ' → (∀ x, x ∈ P.bv → Γ' x = none) →
      Typed D (O.act θ) Γ' Δ Pi (P.subst θ) := by
  induction h with
  | nil ho hpi =>
    intro θ Γ' hθ _
    exact .nil (hθ.act_obl ho) hpi
  | send hk gk ht gt _ ih =>
    intro θ Γ' hθ hbv
    exact .send (hθ.hasTy hk) (hθ.gr_subst gk) (hθ.hasTy ht) (hθ.gr_subst gt)
      (ih hθ (fun x hx => hbv x (Proc.mem_bv_act hx)))
  | @recv Γ Δ Pi k x τ P hk gk hx hpi hτm hP ih =>
    intro θ Γ' hθ hbv
    have hx' : Γ' x = none := hbv x Proc.mem_bv_recv
    have hθx : θ.erase x = θ := Subst.erase_of_none (hθ.fresh hx)
    have hP' : Typed D (O.act θ) (Γ'.ext x τ .g) Δ Pi (P.subst θ) :=
      ih (hθ.ext hx hx' τ .g) (fun y hy => by
        rw [Ctx.ext_other _ _ (Ctx.ext_eq_none (hP.bv_fresh y hy)).2]
        exact hbv y (Proc.mem_bv_act hy))
    show Typed D (O.act θ) Γ' Δ Pi (.act (.recv (k.subst θ) x) (P.subst (θ.erase x)))
    rw [hθx]
    exact .recv (hθ.hasTy hk) (hθ.gr_subst gk) hx' hpi hτm hP'
  | unify h₁ h₂ _ ih =>
    intro θ Γ' hθ hbv
    exact .unify (hθ.hasTy h₁) (hθ.hasTy h₂)
      (ih (hθ.markEq _ _)
        (fun x hx => Ctx.markEq_eq_none.mpr (hbv x (Proc.mem_bv_act hx))))
  | bind hw ht gt _ ih =>
    intro θ Γ' hθ hbv
    exact .bind hw (hθ.hasTy ht) (hθ.gr_subst gt)
      (ih hθ (fun x hx => hbv x (Proc.mem_bv_act hx)))
  | @wait Γ Δ Pi k x τ P hk gk hx hpi hP ih =>
    intro θ Γ' hθ hbv
    have hx' : Γ' x = none := hbv x Proc.mem_bv_wait
    have hθx : θ.erase x = θ := Subst.erase_of_none (hθ.fresh hx)
    have hP' : Typed D (O.act θ) (Γ'.ext x τ .g) Δ Pi (P.subst θ) :=
      ih (hθ.ext hx hx' τ .g) (fun y hy => by
        rw [Ctx.ext_other _ _ (Ctx.ext_eq_none (hP.bv_fresh y hy)).2]
        exact hbv y (Proc.mem_bv_act hy))
    show Typed D (O.act θ) Γ' Δ Pi (.act (.wait (k.subst θ) x) (P.subst (θ.erase x)))
    rw [hθx]
    exact .wait (hθ.hasTy hk) (hθ.gr_subst gk) hx' hpi hP'
  | @call Γ Δ Pi q sig es P hs ha hnd hcaps _ ih =>
    intro θ Γ' hθ hbv
    have ha' : PArgs D Δ Γ' sig (es.map (Actual.subst θ)) := ha.subst hθ
    have hP' : Typed D (O.act θ)
        (Γ'.mark (Term.varsL (pOuts sig (es.map (Actual.subst θ))))) Δ
        (Pi.eraseL ((pCaps sig es).map Prod.fst)) (P.subst θ) :=
      ih (hθ.mark _ _ (fun x hx z hz => by
          rw [pOuts_map_subst]
          exact (Term.mem_varsL_substL _).mpr ⟨x, hx, hz⟩))
        (fun x hx => Ctx.mark_eq_none.mpr (hbv x (Proc.mem_bv_act hx)))
    show Typed D (O.act θ) Γ' Δ Pi (.act (.call q (es.map (Actual.subst θ))) (P.subst θ))
    refine .call hs ha' ?_ ?_ ?_
    · rw [pCaps_map_subst]; exact hnd
    · intro w τ hw
      rw [pCaps_map_subst] at hw
      exact hcaps w τ hw
    · rw [pCaps_map_subst]; exact hP'
  | @spawn Γ Δ Pi q sig es P hs hai ha hnd hcaps _ ih =>
    intro θ Γ' hθ hbv
    have ha' : PArgs D Δ Γ' sig (es.map (Actual.subst θ)) := ha.subst hθ
    have hP' : Typed D (O.act θ) Γ' Δ (Pi.eraseL ((pCaps sig es).map Prod.fst))
        (P.subst θ) :=
      ih hθ (fun x hx => hbv x (Proc.mem_bv_act hx))
    show Typed D (O.act θ) Γ' Δ Pi (.act (.spawn q (es.map (Actual.subst θ))) (P.subst θ))
    refine .spawn hs hai ha' ?_ ?_ ?_
    · rw [pCaps_map_subst]; exact hnd
    · intro w τ hw
      rw [pCaps_map_subst] at hw
      exact hcaps w τ hw
    · rw [pCaps_map_subst]; exact hP'
  | once hq _ ih =>
    intro θ Γ' hθ hbv
    obtain ⟨Γ₁', hq', hθ₁⟩ := hq.subst hθ
    exact .once hq'
      (ih hθ₁ (fun x hx => hq'.eq_none.mpr (hbv x (Proc.mem_bv_act hx))))
  | ite hq _ _ ih₁ ih₂ =>
    intro θ Γ' hθ hbv
    obtain ⟨Γ₁', hq', hθ₁⟩ := hq.subst hθ
    exact .ite hq'
      (ih₁ hθ₁ (fun x hx => hq'.eq_none.mpr (hbv x (Proc.mem_bv_ite_left hx))))
      (ih₂ hθ (fun x hx => hbv x (Proc.mem_bv_ite_right hx)))
  | @all Γ Γ₁ Δ Pi kd d t τ p ū P hq ht gt hd hnf hgpu _ ih =>
    intro θ Γ' hθ hbv
    obtain ⟨Γ₁', hq', hθ₁⟩ := hq.subst hθ
    have hP' : Typed D (O.act θ) (Γ'.mark (d.subst θ).vars) Δ Pi (P.subst θ) :=
      ih (hθ.mark _ _ (fun x hx z hz => (Term.mem_vars_subst d).mpr ⟨x, hx, hz⟩))
        (fun x hx => Ctx.mark_eq_none.mpr (hbv x (Proc.mem_bv_act hx)))
    exact .all hq' (hθ₁.hasTy ht) (hθ₁.gr_subst gt) (hθ.hasTy hd) hnf hgpu hP'
  | par hs _ _ ih₁ ih₂ =>
    intro θ Γ' hθ hbv
    exact .par hs (ih₁ hθ (fun x hx => hbv x (Proc.mem_bv_par_left hx)))
      (ih₂ hθ (fun x hx => hbv x (Proc.mem_bv_par_right hx)))
  | @newc Γ Δ Pi c τ κ P hc _ ih =>
    intro θ Γ' hθ hbv
    exact .newc hc
      (ih (hθ.weaken_names (NCtx.le_ext hc _)) (fun x hx => hbv x (Proc.mem_bv_newc hx)))
  | @newf Γ Δ Pi φ τ P hφ hpi _ ih =>
    intro θ Γ' hθ hbv
    exact .newf hφ hpi
      (ih (hθ.weaken_names (NCtx.le_ext hφ _)) (fun x hx => hbv x (Proc.mem_bv_newf hx)))
  | @ex Γ Δ Pi x τ P hx hpi hP ih =>
    intro θ Γ' hθ hbv
    have hx' : Γ' x = none := hbv x Proc.mem_bv_ex_self
    have hθx : θ.erase x = θ := Subst.erase_of_none (hθ.fresh hx)
    have hP' : Typed D (O.act θ) (Γ'.ext x τ .u) Δ Pi (P.subst θ) :=
      ih (hθ.ext hx hx' τ .u) (fun y hy => by
        rw [Ctx.ext_other _ _ (Ctx.ext_eq_none (hP.bv_fresh y hy)).2]
        exact hbv y (Proc.mem_bv_ex hy))
    show Typed D (O.act θ) Γ' Δ Pi (.ex x τ (P.subst (θ.erase x)))
    rw [hθx]
    exact .ex hx' hpi hP'
  | sendc hk gk ht gt hnd hlen hcaps _ ih =>
    intro θ Γ' hθ hbv
    exact .sendc (hk.imp hθ.hasTy hθ.hasTy) (hθ.gr_subst gk) (hθ.hasTy ht) (hθ.gr_subst gt)
      hnd hlen hcaps (ih hθ (fun x hx => hbv x (Proc.mem_bv_act hx)))
  | @recvc Γ Δ Pi k x ys τ σs P hk gk hx hpi hys hnd hlen hτm hP ih =>
    intro θ Γ' hθ hbv
    have hx' : Γ' x = none := hbv x List.mem_cons_self
    have hθx : θ.erase x = θ := Subst.erase_of_none (hθ.fresh hx)
    have hP' : Typed D (O.act θ) (Γ'.ext x τ .g) Δ (Pi.insL ((ys.map Cap.pvar).zip σs))
        (P.subst θ) :=
      ih (hθ.ext hx hx' τ .g) (fun y hy => by
        rw [Ctx.ext_other _ _ (Ctx.ext_eq_none (hP.bv_fresh y hy)).2]
        exact hbv y (List.mem_cons_of_mem _ (List.mem_append_right _ hy)))
    show Typed D (O.act θ) Γ' Δ Pi (.recvc (k.subst θ) x ys (P.subst (θ.erase x)))
    rw [hθx]
    exact .recvc (hk.imp hθ.hasTy hθ.hasTy) (hθ.gr_subst gk) hx' hpi
      (fun y hy => ⟨hbv y (List.mem_cons_of_mem _ (List.mem_append_left _ hy)), (hys y hy).2⟩)
      hnd hlen hτm hP'
  | @on Γ Δ Pi k x ys τ σs P Q hk gk hx hpi hys hnd hlen hτm hP _ ih₁ ih₂ =>
    intro θ Γ' hθ hbv
    have hx' : Γ' x = none := hbv x List.mem_cons_self
    have hθx : θ.erase x = θ := Subst.erase_of_none (hθ.fresh hx)
    have hP' : Typed D (O.act θ) (Γ'.ext x τ .g) Δ (Pi.insL ((ys.map Cap.pvar).zip σs))
        (P.subst θ) :=
      ih₁ (hθ.ext hx hx' τ .g) (fun y hy => by
        rw [Ctx.ext_other _ _ (Ctx.ext_eq_none (hP.bv_fresh y hy)).2]
        exact hbv y (List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_append_left _ hy))))
    have hQ' := ih₂ hθ (fun y hy =>
      hbv y (List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_append_right _ hy))))
    show Typed D (O.act θ) Γ' Δ Pi (.on (k.subst θ) x ys (P.subst (θ.erase x)) (Q.subst θ))
    rw [hθx]
    exact .on (hk.imp hθ.hasTy hθ.hasTy) (hθ.gr_subst gk) hx' hpi
      (fun y hy => ⟨hbv y (List.mem_cons_of_mem _ (List.mem_append_left _ hy)), (hys y hy).2⟩)
      hnd hlen hτm hP' hQ'
  | @group Γ Δ Pi w q sig es P hs hai ha hnd hcaps hw hpw _ ih =>
    intro θ Γ' hθ hbv
    have ha' : PArgs D Δ Γ' sig (es.map (Actual.subst θ)) := ha.subst hθ
    have hP' := ih hθ (fun x hx => hbv x (Proc.mem_bv_act hx))
    show Typed D (O.act θ) Γ' Δ Pi (.act (.group w q (es.map (Actual.subst θ))) (P.subst θ))
    refine .group hs hai ha' ?_ ?_ ?_ hpw ?_
    · rw [pCaps_map_subst]; exact hnd
    · intro w' τ hw'
      rw [pCaps_map_subst] at hw'
      exact hcaps w' τ hw'
    · rw [pCaps_map_subst]; exact hw
    · rw [pCaps_map_subst]; exact hP'
  | @newce Γ Δ Pi c cp cm μ κ P hc hcp hcm h₁ h₂ h₃ _ ih =>
    intro θ Γ' hθ hbv
    exact .newce hc hcp hcm h₁ h₂ h₃
      (ih (hθ.weaken_names (NCtx.le_ext3 hc hcp hcm _ _ _)) (fun x hx => hbv x hx))

/-- The general substitution lemma for the pure judgment. (p-exists) adds the
bound variable to the obligation, and `(O ∪ {x})θ = Oθ ∪ {x}` by (F6). -/
theorem PTyped.subst_gen {G : Goal} (h : PTyped D Δ O Γ G) :
    ∀ {θ : Subst} {Γ' : Ctx}, SubstTyped D Δ Γ θ Γ' → (∀ x, x ∈ G.bv → Γ' x = none) →
      PTyped D Δ (O.act θ) Γ' (G.subst θ) := by
  induction h with
  | nil ho =>
    intro θ Γ' hθ _
    exact .nil (hθ.act_obl ho)
  | unify h₁ h₂ _ ih =>
    intro θ Γ' hθ hbv
    exact .unify (hθ.hasTy h₁) (hθ.hasTy h₂)
      (ih (hθ.markEq _ _)
        (fun x hx => Ctx.markEq_eq_none.mpr (hbv x (Goal.mem_bv_unify hx))))
  | call hq _ ih =>
    intro θ Γ' hθ hbv
    obtain ⟨Γ₁', hq', hθ₁⟩ := hq.subst hθ
    exact .call hq'
      (ih hθ₁ (fun x hx => hq'.eq_none.mpr (hbv x (Goal.mem_bv_call hx))))
  | @ex O Γ x τ G hx hG ih =>
    intro θ Γ' hθ hbv
    have hx' : Γ' x = none := hbv x Goal.mem_bv_ex_self
    have hθx : θ.erase x = θ := Subst.erase_of_none (hθ.fresh hx)
    have hG' : PTyped D Δ (VSet.act (fun y => O y ∨ y = x) θ) (Γ'.ext x τ .u) (G.subst θ) :=
      ih (hθ.ext hx hx' τ .u) (fun y hy => by
        rw [Ctx.ext_other _ _ (Ctx.ext_eq_none (hG.bv_fresh y hy)).2]
        exact hbv y (Goal.mem_bv_ex hy))
    rw [F6_union (O := O) (x := x) (hθ.fresh hx)] at hG'
    show PTyped D Δ (O.act θ) Γ' (.ex x τ (G.subst (θ.erase x)))
    rw [hθx]
    exact .ex hx' hG'
  | neg hq hgr _ ih =>
    intro θ Γ' hθ hbv
    obtain ⟨Γ₁', hq', _⟩ := hq.subst hθ
    refine .neg hq' (fun u hu => ?_) (ih hθ (fun x hx => hbv x hx))
    rw [Term.substL_eq_map] at hu
    obtain ⟨u₀, hu₀, rfl⟩ := List.mem_map.mp hu
    exact hθ.gr_subst (hgr u₀ hu₀)
  | @agg O Γ Γ₁ k d zs p ū G τ hz hnd hq hgr hgz hres hd _ ih =>
    intro θ Γ' hθ hbv
    have hbv' : ∀ x, x ∈ zs.map Prod.fst ++ G.bv → Γ' x = none := hbv
    have hz' : ∀ z, z ∈ zs → Γ' z.1 = none := fun z hz₀ =>
      hbv' z.1 (List.mem_append_left _ (List.mem_map.mpr ⟨z, hz₀, rfl⟩))
    have hθz : ∀ z, z ∈ zs → θ z.1 = none := fun z hz₀ => hθ.fresh (hz z hz₀)
    have hθe : θ.eraseL (zs.map Prod.fst) = θ := Subst.eraseL_of_none _ (fun x hx => by
      obtain ⟨z, hz₀, rfl⟩ := List.mem_map.mp hx
      exact hθz z hz₀)
    obtain ⟨Γ₁', hq', hθ₁⟩ := hq.subst (hθ.extL hz hz' hnd)
    show PTyped D Δ (O.act θ) Γ'
      (.agg k (d.subst θ) zs p (Term.substL (θ.eraseL (zs.map Prod.fst)) ū) (G.subst θ))
    rw [hθe]
    refine .agg hz' hnd hq' (fun x hx hn => ?_) (fun z hz₀ => ?_) hres (hθ.hasTy hd)
      (ih (hθ.mark _ _ (fun x hx y hy => (Term.mem_vars_subst d).mpr ⟨x, hx, hy⟩))
        (fun x hx => Ctx.mark_eq_none.mpr (hbv' x (List.mem_append_right _ hx))))
    · obtain ⟨y, hy, hxy⟩ := (Term.mem_varsL_substL _).mp hx
      by_cases hyz : y ∈ zs.map Prod.fst
      · obtain ⟨z, hz₀, rfl⟩ := List.mem_map.mp hyz
        rw [Subst.app_of_none (hθz z hz₀)] at hxy
        simp only [Term.vars, List.mem_singleton] at hxy
        subst hxy
        exact absurd hyz hn
      · obtain ⟨τ', hτ'⟩ := Ctx.isG_iff.mp (hgr y hy hyz)
        exact hθ.gr y τ' hτ' x hxy
    · obtain ⟨τ', hτ'⟩ := Ctx.isG_iff.mp (hgz z hz₀)
      have h₁ := hθ₁.gr z.1 τ' hτ'
      rw [Subst.app_of_none (hθz z hz₀)] at h₁
      exact h₁ z.1 (by simp [Term.vars])

end General

/-! ### Lemma 1 (Substitution) -/

section Lemma1

variable {D : Decls} {O : VSet} {Γ : Ctx} {Δ : NCtx} {Pi : PCtx} {P : Proc} {θ : Subst}

/-- An admissible substitution is typed from `Γ` into `Γθ`: (A1), (F1) for a
variable, and the *Mode* clause of `Γθ`. -/
theorem Admissible.substTyped (hθ : Admissible D Δ Γ θ) : SubstTyped D Δ Γ θ (Γ.act θ) where
  dom := hθ.a1
  ty := fun x τ m h => by
    have h₁ : HasTy D Δ (Γ.act θ) ((Term.var x).subst θ) τ := F1 hθ (.var h)
    exact h₁
  gr := fun x τ h z hz => hθ.isG_img (Ctx.isG_of h) hz

/-- **Lemma 1 (Substitution).** If `θ` is admissible for `Γ`, then
`O;Γ;Δ;Π ⊢ P` implies `Oθ;Γθ;Δ;Π ⊢ Pθ`.

The specification adds "the binders of `P` being chosen apart from `dom θ`
and from the image of `θ`". For an admissible `θ` that holds for every
representative: binders are fresh for `Γ` by the typing rules
(`Typed.bv_fresh`), and `dom θ` and the image of `θ` are inside `dom Γ` by
(A1) and (A2). -/
theorem lemma1 (hθ : Admissible D Δ Γ θ) (h : Typed D O Γ Δ Pi P) :
    Typed D (O.act θ) (Γ.act θ) Δ Pi (P.subst θ) :=
  h.subst_gen hθ.substTyped
    (fun x hx => Ctx.act_eq_none.mpr (Or.inr (h.bv_fresh x hx)))

/-- Lemma 1, "the same holds for the pure judgment". -/
theorem lemma1_pure {G : Goal} (hθ : Admissible D Δ Γ θ) (h : PTyped D Δ O Γ G) :
    PTyped D Δ (O.act θ) (Γ.act θ) (G.subst θ) :=
  h.subst_gen hθ.substTyped
    (fun x hx => Ctx.act_eq_none.mpr (Or.inr (h.bv_fresh x hx)))

/-- Lemma 1, last paragraph of the proof: the result is a well-formed
judgment over the mixed context `Γθ`, `Π`, by (F7) and the remark after the
*Obligation* clause. -/
theorem lemma1_wf (hθ : Admissible D Δ Γ θ) (hwf : WF O Γ Pi) : WF (O.act θ) (Γ.act θ) Pi where
  obl := act_obl_in_scope hθ hwf.obl
  mixed := F7_mixed hwf.mixed

end Lemma1

/-! ### One variable: Lemma 1 (first statement) and Lemma 3 -/

section Single

variable {D : Decls} {O : VSet} {Δ : NCtx} {Pi : PCtx}

/-- `[y ↦ t]` is typed from `Γ₀, y:τᵐ` into any `Γ` that refines `Γ₀` and
types `t`, provided `t` is ground under `Γ` when `y` is. -/
theorem SubstTyped.single {Γ₀ Γ : Ctx} {y : Var} {τ : Ty} {m : Mode} {t : Term}
    (hle : Γ₀.Le Γ) (ht : HasTy D Δ Γ t τ) (hg : m = Mode.g → Γ.gr t) :
    SubstTyped D Δ (Γ₀.ext y τ m) (Subst.single y t) Γ where
  dom := fun x hx => by
    have hxy : x = y := by
      by_cases hxy : x = y
      · exact hxy
      · exact absurd (Subst.single_other t hxy) hx
    rw [hxy, Ctx.ext_same]
    exact Option.some_ne_none _
  ty := fun x σ m' hx => by
    by_cases hxy : x = y
    · rw [hxy] at hx
      rw [Ctx.ext_same] at hx
      cases hx
      rw [hxy, Subst.app_of_some (Subst.single_same _ _)]
      exact ht
    · rw [Ctx.ext_other _ _ hxy] at hx
      rw [Subst.app_of_none (Subst.single_other t hxy)]
      obtain ⟨m'', h'', _⟩ := hle x σ m' hx
      exact .var h''
  gr := fun x σ hx => by
    by_cases hxy : x = y
    · rw [hxy] at hx
      rw [Ctx.ext_same] at hx
      cases hx
      rw [hxy, Subst.app_of_some (Subst.single_same _ _)]
      exact hg rfl
    · rw [Ctx.ext_other _ _ hxy] at hx
      rw [Subst.app_of_none (Subst.single_other t hxy)]
      obtain ⟨m'', h'', hgg⟩ := hle x σ Mode.g hx
      have e : m'' = Mode.g := hgg rfl
      rw [e] at h''
      intro z hz
      simp [Term.vars] at hz
      rw [hz]
      exact Ctx.isG_of h''

/-- `O[y := vars(t)]`: the obligation `Oθ` for `θ = [y ↦ t]` replaces `y` in
`O` by the variables of `t`. -/
theorem VSet.act_single {O : VSet} {y : Var} {t : Term} {z : Var} :
    O.act (Subst.single y t) z ↔ (O z ∧ z ≠ y) ∨ (O y ∧ z ∈ t.vars) := by
  constructor
  · rintro ⟨x, hx, hz⟩
    by_cases hxy : x = y
    · rw [hxy] at hx hz
      rw [Subst.app_of_some (Subst.single_same _ _)] at hz
      exact Or.inr ⟨hx, hz⟩
    · rw [Subst.app_of_none (Subst.single_other t hxy)] at hz
      simp [Term.vars] at hz
      rw [hz]
      exact Or.inl ⟨hx, hxy⟩
  · rintro (⟨hz, hzy⟩ | ⟨hy, hz⟩)
    · refine ⟨z, hz, ?_⟩
      rw [Subst.app_of_none (Subst.single_other t hzy)]
      simp [Term.vars]
    · refine ⟨y, hy, ?_⟩
      rw [Subst.app_of_some (Subst.single_same _ _)]
      exact hz

/-- **Lemma 1, first statement.** If `O;Γ, x:τᵐ;Δ;Π ⊢ P` and `·;Δ ⊢ v : τ`,
then `O∖{x};Γ;Δ;Π ⊢ P[x ↦ v]`. -/
theorem lemma1_value {Γ : Ctx} {P : Proc} {x : Var} {τ : Ty} {m : Mode} {v : Term}
    (h : Typed D O (Γ.ext x τ m) Δ Pi P) (hv : HasTy D Δ Ctx.empty v τ) :
    Typed D (fun z => O z ∧ z ≠ x) Γ Δ Pi (P.subst (Subst.single x v)) := by
  have hcl : v.vars = [] := hv.closed
  have h₁ : Typed D (O.act (Subst.single x v)) Γ Δ Pi (P.subst (Subst.single x v)) :=
    h.subst_gen
      (SubstTyped.single (Ctx.Le.refl Γ) (hv.of_closed Γ)
        (fun _ z hz => by rw [hcl] at hz; cases hz))
      (fun y hy => (Ctx.ext_eq_none (h.bv_fresh y hy)).1)
  refine h₁.congr_obl (fun z => ?_)
  rw [VSet.act_single]
  constructor
  · rintro (hl | ⟨_, hz⟩)
    · exact hl
    · rw [hcl] at hz; cases hz
  · intro hl
    exact Or.inl hl

/-- **Lemma 3 (Parameter instantiation).** Let `O;Γ_B, y:τᵐ;Δ;Π ⊢ B` and let
`t` be a term with `Γ;Δ ⊢ t : τ`, where `Γ` extends `Γ_B`, and, if `m = g`,
`gr_Γ(t)`. Then `O[y := vars(t)];Γ;Δ;Π ⊢ B[y ↦ t]`.

`ΓB.Le Γ` is "`Γ` extends `Γ_B`" (it also allows `Γ` to mark more variables
ground). The binders of `B` are fresh for `Γ`: at a call this is the
freshness of the clause variant. `O[y := vars(t)]` is `VSet.act_single`. -/
theorem lemma3 {ΓB Γ : Ctx} {B : Proc} {y : Var} {τ : Ty} {m : Mode} {t : Term}
    (hB : Typed D O (ΓB.ext y τ m) Δ Pi B) (hle : ΓB.Le Γ) (ht : HasTy D Δ Γ t τ)
    (hg : m = Mode.g → Γ.gr t) (hbv : ∀ x, x ∈ B.bv → Γ x = none) :
    Typed D (O.act (Subst.single y t)) Γ Δ Pi (B.subst (Subst.single y t)) :=
  hB.subst_gen (SubstTyped.single hle ht hg) hbv

/-- Lemma 3 keeps the judgment well-formed: `dom Γ ∩ pv(Π) = ∅` is a
hypothesis of the lemma, and the new obligation is in scope because `t` is
typed under `Γ`. -/
theorem lemma3_wf {ΓB Γ : Ctx} {y : Var} {τ : Ty} {m : Mode} {t : Term}
    (hwf : WF O (ΓB.ext y τ m) Pi) (hle : ΓB.Le Γ) (ht : HasTy D Δ Γ t τ)
    (hmixed : ∀ x, Γ x ≠ none → Pi (.pvar x) = none) :
    WF (O.act (Subst.single y t)) Γ Pi where
  obl := by
    intro z hz
    rcases VSet.act_single.mp hz with ⟨hO, hzy⟩ | ⟨_, hzt⟩
    · have hne := hwf.obl z hO
      rw [Ctx.ext_other _ _ hzy] at hne
      obtain ⟨σ, m', hm'⟩ := Ctx.hasType_of_ne_none hne
      obtain ⟨m'', hm'', _⟩ := hle z σ m' hm'
      rw [hm'']
      exact Option.some_ne_none _
    · exact ht.vars_dom z hzt
  mixed := hmixed

end Single

/-! ### Lemma 4(i): instantiation at a program point -/

section Lemma4i

variable {D : Decls} {O : VSet} {Γ Γ' : Ctx} {Δ : NCtx} {Pi : PCtx} {P : Proc} {ρ : Subst}

/-- A realization `ρ : Γ ⇒ Γ'` is typed from `Γ` into `Γ'`: a ground variable
is mapped to a value, which is typed and ground in every context. -/
theorem Realizes.substTyped (hρ : Realizes D Δ Pi ρ Γ Γ') : SubstTyped D Δ Γ ρ Γ' where
  dom := fun x hx => (hρ.dom_eq x).mp hx
  ty := fun x τ m h => by
    cases m with
    | g => exact (hρ.ground x τ h).of_closed Γ'
    | u => exact hρ.unbound x τ h
  gr := fun x τ h z hz => by
    rw [(hρ.ground x τ h).closed] at hz
    cases hz

/-- **Lemma 4(i).** If `O;Γ;Δ;Π ⊢ P` and `ρ : Γ ⇒ Γ'` for `Π`, then
`Oρ;Γ';Δ;Π ⊢ Pρ`, for a representative of `P` whose value binders are apart
from `dom Γ'` (the capture-avoiding convention in the definition of a
realization; R11 shows that typing does not provide it). -/
theorem lemma4_i (h : Typed D O Γ Δ Pi P) (hρ : Realizes D Δ Pi ρ Γ Γ')
    (hb : P.BindersApart Γ') : Typed D (O.act ρ) Γ' Δ Pi (P.subst ρ) :=
  h.subst_gen hρ.substTyped hb

/-- Lemma 4(i), the result is a judgment over the mixed context `Γ'`, `Π`. -/
theorem lemma4_i_wf (hwf : WF O Γ Pi) (hρ : Realizes D Δ Pi ρ Γ Γ') :
    WF (O.act ρ) Γ' Pi where
  obl := by
    rintro z ⟨x, hx, hz⟩
    obtain ⟨τ, m, hm⟩ := Ctx.hasType_of_ne_none (hwf.obl x hx)
    exact (hρ.substTyped.ty x τ m hm).vars_dom z hz
  mixed := hρ.mixed

/-- Lemma 4(i), the head conditions: a side condition `gr_Γ(t)` of the last
rule becomes "`tρ` is a value". -/
theorem lemma4_i_head (hρ : Realizes D Δ Pi ρ Γ Γ') {t : Term} (hg : Γ.gr t) :
    (t.subst ρ).vars = [] :=
  hρ.allU.gr_closed (hρ.substTyped.gr_subst hg)

/-- Lemma 4(i) for the pure judgment. -/
theorem lemma4_i_pure {G : Goal} (h : PTyped D Δ O Γ G) (hρ : Realizes D Δ Pi ρ Γ Γ')
    (hb : G.BindersApart Γ') : PTyped D Δ (O.act ρ) Γ' (G.subst ρ) :=
  h.subst_gen hρ.substTyped hb

end Lemma4i

end StreamLog
