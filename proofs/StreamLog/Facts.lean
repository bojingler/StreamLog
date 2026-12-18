/-
StreamLog v0.10.1, §4.2: the facts (F1)–(F7) and (U1)–(U3) about the action of
an admissible substitution on a context.

`Pi` stands for the linear context `Π` of the specification.
-/
import StreamLog.Basic

namespace StreamLog

/-! ### Auxiliary: contexts are determined by types and groundness -/

namespace Ctx

/-- `Γ` assigns `x` the type `τ` (in some mode). -/
def HasType (Γ : Ctx) (x : Var) (τ : Ty) : Prop := ∃ m, Γ x = some (τ, m)

theorem eq_of_type_isG {Γ₁ Γ₂ : Ctx}
    (hty : ∀ z τ, Γ₁.HasType z τ ↔ Γ₂.HasType z τ)
    (hg : ∀ z, Γ₁.isG z = true ↔ Γ₂.isG z = true) : Γ₁ = Γ₂ := by
  funext z
  cases h₁ : Γ₁ z with
  | none =>
    cases h₂ : Γ₂ z with
    | none => rfl
    | some p =>
      obtain ⟨τ, m⟩ := p
      obtain ⟨m', hm'⟩ := (hty z τ).mpr ⟨m, h₂⟩
      rw [h₁] at hm'; cases hm'
  | some p =>
    obtain ⟨τ, m⟩ := p
    obtain ⟨m', hm'⟩ := (hty z τ).mp ⟨m, h₁⟩
    rw [hm']
    have := hg z
    rw [isG_iff, isG_iff] at this
    cases m with
    | g =>
      obtain ⟨τ', h'⟩ := this.mp ⟨τ, h₁⟩
      rw [hm'] at h'
      cases h'; rfl
    | u =>
      cases m' with
      | u => rfl
      | g =>
        obtain ⟨τ', h'⟩ := this.mpr ⟨τ, hm'⟩
        rw [h₁] at h'
        cases h'

theorem hasType_act {Γ : Ctx} {θ : Subst} {z : Var} {τ : Ty} :
    (Γ.act θ).HasType z τ ↔ θ z = none ∧ Γ.HasType z τ := by
  constructor
  · rintro ⟨m, h⟩
    obtain ⟨h₁, h₂, _⟩ := act_eq_some.mp h
    exact ⟨h₁, h₂⟩
  · rintro ⟨h₁, m₀, h₂⟩
    by_cases hg : Γ.imgGround θ z
    · exact ⟨Mode.g, act_eq_some.mpr ⟨h₁, ⟨m₀, h₂⟩, by simp [hg]⟩⟩
    · exact ⟨Mode.u, act_eq_some.mpr ⟨h₁, ⟨m₀, h₂⟩, by simp [hg]⟩⟩

theorem hasType_mark {Γ : Ctx} {xs : List Var} {z : Var} {τ : Ty} :
    (Γ.mark xs).HasType z τ ↔ Γ.HasType z τ := by
  constructor
  · rintro ⟨m, h⟩
    obtain ⟨m₀, h₀, _⟩ := mark_eq_some.mp h
    exact ⟨m₀, h₀⟩
  · rintro ⟨m₀, h₀⟩
    exact ⟨_, mark_eq_some.mpr ⟨m₀, h₀, rfl⟩⟩

theorem hasType_ext {Γ : Ctx} {x z : Var} {τ σ : Ty} {m : Mode} :
    (Γ.ext x τ m).HasType z σ ↔ (z = x ∧ σ = τ) ∨ (z ≠ x ∧ Γ.HasType z σ) := by
  unfold HasType
  by_cases h : z = x
  · subst h
    constructor
    · rintro ⟨m', hm'⟩
      rw [ext_same] at hm'
      cases hm'
      exact Or.inl ⟨rfl, rfl⟩
    · rintro (⟨_, rfl⟩ | ⟨h, _⟩)
      · exact ⟨m, ext_same _ _ _ _⟩
      · exact absurd rfl h
  · rw [ext_other _ _ h]
    constructor
    · intro h'; exact Or.inr ⟨h, h'⟩
    · rintro (⟨h', _⟩ | ⟨_, h'⟩)
      · exact absurd h' h
      · exact h'

theorem isG_ext {Γ : Ctx} {x z : Var} {τ : Ty} {m : Mode} :
    (Γ.ext x τ m).isG z = true ↔ (z = x ∧ m = Mode.g) ∨ (z ≠ x ∧ Γ.isG z = true) := by
  by_cases h : z = x
  · subst h
    rw [isG_iff]
    constructor
    · rintro ⟨τ', hτ'⟩
      rw [ext_same] at hτ'
      cases hτ'
      exact Or.inl ⟨rfl, rfl⟩
    · rintro (⟨_, rfl⟩ | ⟨h, _⟩)
      · exact ⟨τ, ext_same _ _ _ _⟩
      · exact absurd rfl h
  · unfold isG
    rw [ext_other _ _ h]
    constructor
    · intro h'; exact Or.inr ⟨h, h'⟩
    · rintro (⟨h', _⟩ | ⟨_, h'⟩)
      · exact absurd h' h
      · exact h'

theorem ne_none_of_hasType {Γ : Ctx} {x : Var} {τ : Ty} (h : Γ.HasType x τ) : Γ x ≠ none := by
  obtain ⟨m, h⟩ := h; simp [h]

theorem hasType_of_ne_none {Γ : Ctx} {x : Var} (h : Γ x ≠ none) : ∃ τ, Γ.HasType x τ := by
  cases h' : Γ x with
  | none => exact absurd h' h
  | some p => exact ⟨p.1, p.2, h'⟩

/-- `Γ⁺` is `Γ` with some `ᵘ` entries changed to `ᵍ`, possibly extended. -/
def Le (Γ Γp : Ctx) : Prop :=
  ∀ x τ m, Γ x = some (τ, m) → ∃ m', Γp x = some (τ, m') ∧ (m = Mode.g → m' = Mode.g)

theorem Le.refl (Γ : Ctx) : Γ.Le Γ := fun _ _ m h => ⟨m, h, id⟩

theorem Le.isG {Γ Γp : Ctx} (h : Γ.Le Γp) {x : Var} (hx : Γ.isG x = true) : Γp.isG x = true := by
  obtain ⟨τ, hτ⟩ := isG_iff.mp hx
  obtain ⟨m', hm', hg⟩ := h x τ Mode.g hτ
  rw [hg rfl] at hm'
  exact isG_of hm'

theorem Le.gr {Γ Γp : Ctx} (h : Γ.Le Γp) {t : Term} (ht : Γ.gr t) : Γp.gr t :=
  fun x hx => h.isG (ht x hx)

theorem le_mark (Γ : Ctx) (xs : List Var) : Γ.Le (Γ.mark xs) := by
  intro x τ m h
  refine ⟨_, mark_eq_some.mpr ⟨m, h, rfl⟩, ?_⟩
  intro hm; subst hm; simp

end Ctx

/-! ### Auxiliary: term typing -/

theorem mem_zip_of_mem_left {α β : Type} :
    ∀ {l₁ : List α} {l₂ : List β} {a : α}, l₁.length = l₂.length → a ∈ l₁ →
      ∃ b, (a, b) ∈ l₁.zip l₂
  | [], _, _, _, h => by cases h
  | a' :: l₁, [], _, hl, _ => by cases hl
  | a' :: l₁, b' :: l₂, a, hl, h => by
    rcases List.mem_cons.mp h with rfl | h
    · exact ⟨b', by simp⟩
    · obtain ⟨b, hb⟩ := mem_zip_of_mem_left (by simpa using hl) h
      exact ⟨b, by simp [hb]⟩

/-- A typed term mentions only variables of its context. -/
theorem HasTy.vars_dom {D : Decls} {Δ : NCtx} {Γ : Ctx} {t : Term} {τ : Ty}
    (h : HasTy D Δ Γ t τ) : ∀ x, x ∈ t.vars → Γ x ≠ none := by
  induction h with
  | var h => intro x hx; simp [Term.vars] at hx; subst hx; simp [h]
  | const _ => intro x hx; simp [Term.vars] at hx
  | con _ hl _ ih =>
    intro x hx
    simp only [Term.vars] at hx
    obtain ⟨t, ht, hxt⟩ := Term.mem_varsL.mp hx
    obtain ⟨τ, hτ⟩ := mem_zip_of_mem_left hl ht
    exact ih _ hτ x hxt
  | chan _ => intro x hx; simp [Term.vars] at hx
  | fut _ => intro x hx; simp [Term.vars] at hx
  | sndEnd _ => intro x hx; simp [Term.vars] at hx
  | rcvEnd _ => intro x hx; simp [Term.vars] at hx
  | set _ _ ih =>
    intro x hx
    simp only [Term.vars] at hx
    obtain ⟨t, ht, hxt⟩ := Term.mem_varsL.mp hx
    exact absurd rfl (ih t ht x hxt)

/-- A term typed in the empty context is variable-free. -/
theorem HasTy.closed {D : Decls} {Δ : NCtx} {t : Term} {τ : Ty}
    (h : HasTy D Δ Ctx.empty t τ) : t.vars = [] := by
  cases hv : t.vars with
  | nil => rfl
  | cons x xs => exact absurd rfl (h.vars_dom x (by simp [hv]))

/-- Term typing depends only on the types of the variables of the term. -/
theorem HasTy.congr_ctx {D : Decls} {Δ : NCtx} {Γ : Ctx} {t : Term} {τ : Ty}
    (h : HasTy D Δ Γ t τ) {Γ' : Ctx}
    (hΓ : ∀ x, x ∈ t.vars → ∀ σ, Γ.HasType x σ → Γ'.HasType x σ) : HasTy D Δ Γ' t τ := by
  induction h with
  | var h =>
    obtain ⟨m', h'⟩ := hΓ _ (by simp [Term.vars]) _ ⟨_, h⟩
    exact .var h'
  | const h => exact .const h
  | con hs hl _ ih =>
    refine .con hs hl (fun p hp => ih p hp (fun x hx σ hσ => hΓ x ?_ σ hσ))
    simp only [Term.vars]
    exact Term.mem_varsL.mpr ⟨p.1, (List.of_mem_zip hp).1, hx⟩
  | chan h => exact .chan h
  | fut h => exact .fut h
  | sndEnd h => exact .sndEnd h
  | rcvEnd h => exact .rcvEnd h
  | set h hnf _ => exact .set h hnf

/-- Weakening of the value context for terms. -/
theorem HasTy.weaken {D : Decls} {Δ : NCtx} {Γ Γp : Ctx} {t : Term} {τ : Ty}
    (h : HasTy D Δ Γ t τ) (hle : Γ.Le Γp) : HasTy D Δ Γp t τ :=
  h.congr_ctx (fun x _ σ ⟨m, hm⟩ => by
    obtain ⟨m', hm', _⟩ := hle x σ m hm
    exact ⟨m', hm'⟩)

/-- A closed, typed term is typed in every context. -/
theorem HasTy.of_closed {D : Decls} {Δ : NCtx} {t : Term} {τ : Ty}
    (h : HasTy D Δ Ctx.empty t τ) (Γ : Ctx) : HasTy D Δ Γ t τ :=
  h.congr_ctx (fun x _ σ ⟨m, hm⟩ => by cases hm)

/-- Weakening of the name context for terms. -/
theorem HasTy.weaken_names {D : Decls} {Δ Δp : NCtx} {Γ : Ctx} {t : Term} {τ : Ty}
    (h : HasTy D Δ Γ t τ) (hΔ : ∀ n σ, Δ n = some σ → Δp n = some σ) : HasTy D Δp Γ t τ := by
  induction h with
  | var h => exact .var h
  | const h => exact .const h
  | con hs hl _ ih => exact .con hs hl ih
  | chan h => exact .chan (hΔ _ _ h)
  | fut h => exact .fut (hΔ _ _ h)
  | sndEnd h => exact .sndEnd (hΔ _ _ h)
  | rcvEnd h => exact .rcvEnd (hΔ _ _ h)
  | set _ hnf ih => exact .set ih hnf

/-! ### Admissible substitutions: the image of a context variable -/

namespace Admissible

variable {D : Decls} {Δ : NCtx} {Γ : Ctx} {θ : Subst}

/-- Every variable in the image of a context variable is residual. -/
theorem img (h : Admissible D Δ Γ θ) {x z : Var} (hx : Γ x ≠ none)
    (hz : z ∈ (θ.app x).vars) : θ z = none ∧ Γ z ≠ none := by
  cases hθ : θ x with
  | none =>
    rw [Subst.app_of_none hθ] at hz
    simp [Term.vars] at hz
    subst hz
    exact ⟨hθ, hx⟩
  | some t =>
    rw [Subst.app_of_some hθ] at hz
    obtain ⟨h₁, h₂⟩ := h.a2 x t hθ z hz
    exact ⟨h₂, h₁⟩

/-- Admissibility does not depend on modes. -/
theorem of_same_types {Γ' : Ctx} (h : Admissible D Δ Γ θ)
    (hty : ∀ z τ, Γ'.HasType z τ ↔ Γ.HasType z τ) : Admissible D Δ Γ' θ where
  a1 := fun x hx => by
    obtain ⟨τ, hτ⟩ := Ctx.hasType_of_ne_none (h.a1 x hx)
    exact Ctx.ne_none_of_hasType ((hty x τ).mpr hτ)
  a2 := fun x t hx z hz => by
    obtain ⟨h₁, h₂⟩ := h.a2 x t hx z hz
    obtain ⟨τ, hτ⟩ := Ctx.hasType_of_ne_none h₁
    exact ⟨Ctx.ne_none_of_hasType ((hty z τ).mpr hτ), h₂⟩
  a3 := fun x τ m hx =>
    (h.a3 x τ _ ((hty x τ).mp ⟨m, hx⟩).choose_spec).congr_ctx
      (fun z _ σ hσ => (hty z σ).mpr hσ)

theorem mark (h : Admissible D Δ Γ θ) (xs : List Var) : Admissible D Δ (Γ.mark xs) θ :=
  h.of_same_types (fun _ _ => Ctx.hasType_mark)

theorem markEq (h : Admissible D Δ Γ θ) (t₁ t₂ : Term) : Admissible D Δ (Γ.markEq t₁ t₂) θ := by
  unfold Ctx.markEq
  split
  · exact h.mark _
  · exact h

/-- Admissibility is preserved when the name context grows. -/
theorem weaken_names {Δp : NCtx} (h : Admissible D Δ Γ θ)
    (hΔ : ∀ n σ, Δ n = some σ → Δp n = some σ) : Admissible D Δp Γ θ where
  a1 := h.a1
  a2 := h.a2
  a3 := fun x τ m hx => (h.a3 x τ m hx).weaken_names hΔ

end Admissible

/-! ### (F1)–(F7) -/

section Facts

variable {D : Decls} {Δ : NCtx} {Γ : Ctx} {θ : Subst}

/-- A residual variable keeps its type in `Γθ`. -/
theorem Ctx.hasType_act_of (hz : θ z = none) (h : Γ.HasType z τ) : (Γ.act θ).HasType z τ :=
  Ctx.hasType_act.mpr ⟨hz, h⟩

/-- **(F1) Terms.** If `Γ;Δ ⊢ t : τ` then `Γθ;Δ ⊢ tθ : τ`. -/
theorem F1 (hθ : Admissible D Δ Γ θ) {t : Term} {τ : Ty} (h : HasTy D Δ Γ t τ) :
    HasTy D Δ (Γ.act θ) (t.subst θ) τ := by
  induction h with
  | @var Γ x τ m h =>
    simp only [Term.subst]
    refine (hθ.a3 x τ m h).congr_ctx (fun z hz σ hσ => ?_)
    exact Ctx.hasType_act_of (hθ.img (by simp [h]) hz).1 hσ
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

/-- The *Mode* clause for the image of a ground variable. -/
theorem Admissible.isG_img (hθ : Admissible D Δ Γ θ) {x z : Var} (hx : Γ.isG x = true)
    (hz : z ∈ (θ.app x).vars) : (Γ.act θ).isG z = true := by
  obtain ⟨τ, hτ⟩ := Ctx.isG_iff.mp hx
  obtain ⟨h₁, h₂⟩ := hθ.img (by simp [hτ]) hz
  exact Ctx.isG_act.mpr ⟨h₁, h₂, x, τ, hτ, hz⟩

/-- **(F2) Groundness.** If `gr_Γ(t)` then `gr_Γθ(tθ)`. -/
theorem F2 (hθ : Admissible D Δ Γ θ) {t : Term} (h : Γ.gr t) : (Γ.act θ).gr (t.subst θ) := by
  intro z hz
  obtain ⟨x, hx, hzx⟩ := (Term.mem_vars_subst t).mp hz
  exact hθ.isG_img (h x hx) hzx

/-- (F3) for an arbitrary list of variables and its image under `θ`. -/
theorem F3_vars (hθ : Admissible D Δ Γ θ) {xs zs : List Var}
    (himg : ∀ z, z ∈ zs ↔ ∃ x, x ∈ xs ∧ z ∈ (θ.app x).vars) :
    (Γ.mark xs).act θ = (Γ.act θ).mark zs := by
  apply Ctx.eq_of_type_isG
  · intro z τ
    rw [Ctx.hasType_act, Ctx.hasType_mark, Ctx.hasType_mark, Ctx.hasType_act]
  · intro z
    rw [Ctx.isG_act, Ctx.isG_mark, Ctx.isG_act]
    constructor
    · rintro ⟨h₁, h₂, x, τ, hx, hz⟩
      have h₂' : Γ z ≠ none := fun h => h₂ (Ctx.mark_eq_none.mpr h)
      obtain ⟨m₀, hm₀, hm⟩ := Ctx.mark_eq_some.mp hx
      by_cases hxs : x ∈ xs
      · exact Or.inr ⟨(himg z).mpr ⟨x, hxs, hz⟩,
          fun h => by rcases Ctx.act_eq_none.mp h with h | h
                      · exact h h₁
                      · exact h₂' h⟩
      · simp [hxs] at hm
        subst hm
        exact Or.inl ⟨h₁, h₂', x, τ, hm₀, hz⟩
    · rintro (⟨h₁, h₂, x, τ, hx, hz⟩ | ⟨hzs, hne⟩)
      · exact ⟨h₁, fun h => h₂ (Ctx.mark_eq_none.mp h), x, τ,
          Ctx.mark_eq_some.mpr ⟨Mode.g, hx, by simp⟩, hz⟩
      · have h₁ : θ z = none := by
          cases h : θ z with
          | none => rfl
          | some t => exact absurd (Ctx.act_eq_none.mpr (Or.inl (by simp [h]))) hne
        have h₂ : Γ z ≠ none := fun h => hne (Ctx.act_eq_none.mpr (Or.inr h))
        obtain ⟨x, hxs, hz⟩ := (himg z).mp hzs
        have hx : Γ x ≠ none := by
          intro hx
          have hθx : θ x = none := by
            cases h : θ x with
            | none => rfl
            | some t => exact absurd hx (hθ.a1 x (by simp [h]))
          rw [Subst.app_of_none hθx] at hz
          simp [Term.vars] at hz
          subst hz
          exact h₂ hx
        obtain ⟨τ, m, hm⟩ := Ctx.hasType_of_ne_none hx
        exact ⟨h₁, fun h => h₂ (Ctx.mark_eq_none.mp h), x, τ,
          Ctx.mark_eq_some.mpr ⟨m, hm, by simp [hxs]⟩, hz⟩

/-- **(F3) Marking commutes.** `(Γ ⊕ g(t̄))θ = Γθ ⊕ g(t̄θ)`. -/
theorem F3 (hθ : Admissible D Δ Γ θ) (ts : List Term) :
    (Γ.mark (Term.varsL ts)).act θ = (Γ.act θ).mark (Term.varsL (Term.substL θ ts)) :=
  F3_vars hθ (fun _ => Term.mem_varsL_substL ts)

/-- (F3) for a single term, as used for the destination of the `all` forms. -/
theorem F3_term (hθ : Admissible D Δ Γ θ) (t : Term) :
    (Γ.mark t.vars).act θ = (Γ.act θ).mark (t.subst θ).vars :=
  F3_vars hθ (fun _ => Term.mem_vars_subst t)

/-- (F3) for the two sides of an equation. -/
theorem F3_pair (hθ : Admissible D Δ Γ θ) (t₁ t₂ : Term) :
    (Γ.mark (t₁.vars ++ t₂.vars)).act θ =
      (Γ.act θ).mark ((t₁.subst θ).vars ++ (t₂.subst θ).vars) :=
  F3_vars hθ (fun z => by
    simp only [List.mem_append, Term.mem_vars_subst]
    constructor
    · rintro (⟨x, hx, hz⟩ | ⟨x, hx, hz⟩)
      · exact ⟨x, Or.inl hx, hz⟩
      · exact ⟨x, Or.inr hx, hz⟩
    · rintro ⟨x, (hx | hx), hz⟩
      · exact Or.inl ⟨x, hx, hz⟩
      · exact Or.inr ⟨x, hx, hz⟩)

/-- **(F4), first half.** If one side is ground under `Γ`, the two contexts
are equal. -/
theorem F4_eq (hθ : Admissible D Δ Γ θ) {t₁ t₂ : Term} (h : Γ.gr t₁ ∨ Γ.gr t₂) :
    (Γ.markEq t₁ t₂).act θ = (Γ.act θ).markEq (t₁.subst θ) (t₂.subst θ) := by
  rw [Ctx.markEq_of_ground h,
      Ctx.markEq_of_ground (h.imp (F2 hθ) (F2 hθ)), F3_pair hθ]

/-- **(F4) Unification marking is monotone, not equal.**
`Γθ ⊕ [t₁θ = t₂θ]` marks at least the variables that `(Γ ⊕ [t₁ = t₂])θ`
marks. -/
theorem F4 (hθ : Admissible D Δ Γ θ) (t₁ t₂ : Term) :
    ((Γ.markEq t₁ t₂).act θ).Le ((Γ.act θ).markEq (t₁.subst θ) (t₂.subst θ)) := by
  by_cases h : Γ.gr t₁ ∨ Γ.gr t₂
  · rw [F4_eq hθ h]; exact Ctx.Le.refl _
  · have h₁ : ¬ Γ.gr t₁ := fun h' => h (Or.inl h')
    have h₂ : ¬ Γ.gr t₂ := fun h' => h (Or.inr h')
    rw [Ctx.markEq_of_not_ground h₁ h₂]
    unfold Ctx.markEq
    split
    · exact Ctx.le_mark _ _
    · exact Ctx.Le.refl _

/-- (F4) leaves the domain alone: the two contexts have the same variables. -/
theorem F4_dom (t₁ t₂ : Term) (z : Var) :
    (Γ.markEq t₁ t₂).act θ z = none ↔ (Γ.act θ).markEq (t₁.subst θ) (t₂.subst θ) z = none := by
  have hl : ∀ (Γ₀ : Ctx) (s₁ s₂ : Term), Γ₀.markEq s₁ s₂ z = none ↔ Γ₀ z = none := by
    intro Γ₀ s₁ s₂
    unfold Ctx.markEq
    split
    · exact Ctx.mark_eq_none
    · exact Iff.rfl
  rw [hl, Ctx.act_eq_none, Ctx.act_eq_none, hl]

/-- **(F5) Binders.** If `x ∉ dom Γ` is not in `dom θ` and not in the image
of `θ`, then `θ` is admissible for `Γ, x:τᵐ` and
`(Γ, x:τᵐ)θ = Γθ, x:τᵐ`. -/
theorem F5 (hθ : Admissible D Δ Γ θ) {x : Var} (τ : Ty) (m : Mode)
    (hx : Γ x = none) (hdom : θ x = none) (himg : ∀ y t, θ y = some t → x ∉ t.vars) :
    Admissible D Δ (Γ.ext x τ m) θ ∧ (Γ.ext x τ m).act θ = (Γ.act θ).ext x τ m := by
  have hne : ∀ y, Γ y ≠ none → y ≠ x := fun y hy hyx => hy (hyx ▸ hx)
  constructor
  · refine ⟨fun y hy => ?_, fun y t hy z hz => ?_, fun y σ m' hy => ?_⟩
    · rw [Ctx.ext_other _ _ (hne y (hθ.a1 y hy))]; exact hθ.a1 y hy
    · obtain ⟨h₁, h₂⟩ := hθ.a2 y t hy z hz
      rw [Ctx.ext_other _ _ (hne z h₁)]; exact ⟨h₁, h₂⟩
    · by_cases hyx : y = x
      · subst hyx
        rw [Ctx.ext_same] at hy
        cases hy
        rw [Subst.app_of_none hdom]
        exact .var (Ctx.ext_same _ _ _ _)
      · rw [Ctx.ext_other _ _ hyx] at hy
        refine (hθ.a3 y σ m' hy).congr_ctx (fun z hz σ' hσ' => ?_)
        exact Ctx.hasType_ext.mpr (Or.inr ⟨hne z (Ctx.ne_none_of_hasType hσ'), hσ'⟩)
  · -- image facts for the new variable
    have happx : θ.app x = .var x := Subst.app_of_none hdom
    have hnotimg : ∀ y, y ≠ x → x ∉ (θ.app y).vars := by
      intro y hyx hmem
      cases hy : θ y with
      | none => rw [Subst.app_of_none hy] at hmem; simp [Term.vars] at hmem; exact hyx hmem.symm
      | some t => rw [Subst.app_of_some hy] at hmem; exact himg y t hy hmem
    apply Ctx.eq_of_type_isG
    · intro z σ
      rw [Ctx.hasType_act, Ctx.hasType_ext, Ctx.hasType_ext, Ctx.hasType_act]
      constructor
      · rintro ⟨h₁, (⟨rfl, rfl⟩ | ⟨hzx, h₂⟩)⟩
        · exact Or.inl ⟨rfl, rfl⟩
        · exact Or.inr ⟨hzx, h₁, h₂⟩
      · rintro (⟨rfl, rfl⟩ | ⟨hzx, h₁, h₂⟩)
        · exact ⟨hdom, Or.inl ⟨rfl, rfl⟩⟩
        · exact ⟨h₁, Or.inr ⟨hzx, h₂⟩⟩
    · intro z
      rw [Ctx.isG_act, Ctx.isG_ext, Ctx.isG_act]
      constructor
      · rintro ⟨h₁, h₂, y, σ, hy, hz⟩
        by_cases hzx : z = x
        · subst hzx
          by_cases hyx : y = z
          · subst hyx
            rw [Ctx.ext_same] at hy
            cases hy
            exact Or.inl ⟨rfl, rfl⟩
          · exact absurd hz (hnotimg y hyx)
        · refine Or.inr ⟨hzx, h₁, ?_, ?_⟩
          · rwa [Ctx.ext_other _ _ hzx] at h₂
          · by_cases hyx : y = x
            · subst hyx
              rw [happx] at hz
              simp [Term.vars] at hz
              exact absurd hz hzx
            · rw [Ctx.ext_other _ _ hyx] at hy
              exact ⟨y, σ, hy, hz⟩
      · rintro (⟨rfl, rfl⟩ | ⟨hzx, h₁, h₂, y, σ, hy, hz⟩)
        · exact ⟨hdom, by simp, z, τ, Ctx.ext_same _ _ _ _, by rw [happx]; simp [Term.vars]⟩
        · refine ⟨h₁, by rwa [Ctx.ext_other _ _ hzx], y, σ, ?_, hz⟩
          rw [Ctx.ext_other _ _ (hne y (by simp [hy]))]
          exact hy

/-- The hypotheses of (F5) follow from admissibility and `x ∉ dom Γ`: by (A1)
`x ∉ dom θ`, and by (A2) `x` is not in the image of `θ`. So a binder that is
fresh for `Γ`, as the typing rules demand, is automatically apart from `θ`. -/
theorem Admissible.fresh (hθ : Admissible D Δ Γ θ) {x : Var} (hx : Γ x = none) :
    θ x = none ∧ ∀ y t, θ y = some t → x ∉ t.vars := by
  constructor
  · cases h : θ x with
    | none => rfl
    | some t => exact absurd hx (hθ.a1 x (by simp [h]))
  · intro y t hy hmem
    exact (hθ.a2 y t hy x hmem).1 hx

/-- (F5) with its side conditions discharged from admissibility. -/
theorem F5' (hθ : Admissible D Δ Γ θ) {x : Var} (τ : Ty) (m : Mode) (hx : Γ x = none) :
    Admissible D Δ (Γ.ext x τ m) θ ∧ (Γ.ext x τ m).act θ = (Γ.act θ).ext x τ m :=
  F5 hθ τ m hx (hθ.fresh hx).1 (hθ.fresh hx).2

/-- **(F6) Obligations, first half.** If `O ⊆ {x | Γ(x) = τᵍ}` then
`Oθ ⊆ {z | Γθ(z) = τᵍ}`. -/
theorem F6 (hθ : Admissible D Δ Γ θ) {O : VSet} (h : ∀ x, O x → Γ.isG x = true) :
    ∀ z, O.act θ z → (Γ.act θ).isG z = true := by
  rintro z ⟨x, hx, hz⟩
  exact hθ.isG_img (h x hx) hz

/-- **(F6) Obligations, second half.** `(O ∪ {x})θ = Oθ ∪ {x}` for `x` as in
(F5). -/
theorem F6_union {O : VSet} {x : Var} (hdom : θ x = none) :
    VSet.act (fun y => O y ∨ y = x) θ = fun z => O.act θ z ∨ z = x := by
  funext z
  apply propext
  constructor
  · rintro ⟨y, (hy | rfl), hz⟩
    · exact Or.inl ⟨y, hy, hz⟩
    · rw [Subst.app_of_none hdom] at hz
      simp [Term.vars] at hz
      exact Or.inr hz
  · rintro (⟨y, hy, hz⟩ | rfl)
    · exact ⟨y, Or.inl hy, hz⟩
    · exact ⟨z, Or.inr rfl, by rw [Subst.app_of_none hdom]; simp [Term.vars]⟩

/-- `Oθ ⊆ dom Γθ` (the remark after the *Obligation* clause). -/
theorem act_obl_in_scope (hθ : Admissible D Δ Γ θ) {O : VSet} (h : ∀ x, O x → Γ x ≠ none) :
    ∀ z, O.act θ z → Γ.act θ z ≠ none := by
  rintro z ⟨x, hx, hz⟩ hnone
  obtain ⟨h₁, h₂⟩ := hθ.img (h x hx) hz
  rcases Ctx.act_eq_none.mp hnone with h' | h'
  · exact h' h₁
  · exact h₂ h'

/-- **(F7) Mixed contexts.** `dom Γθ ⊆ dom Γ`. -/
theorem F7 {z : Var} (h : Γ.act θ z ≠ none) : Γ z ≠ none :=
  fun hz => h (Ctx.act_eq_none.mpr (Or.inr hz))

/-- (F7), the consequence: `dom Γθ ∩ pv(Π) = ∅` whenever `dom Γ ∩ pv(Π) = ∅`. -/
theorem F7_mixed {Pi : PCtx} (h : ∀ x, Γ x ≠ none → Pi (.pvar x) = none) :
    ∀ x, Γ.act θ x ≠ none → Pi (.pvar x) = none :=
  fun x hx => h x (F7 hx)

end Facts

/-! ### (U1)–(U3): all-`ᵘ` contexts -/

section AllU

variable {D : Decls} {Δ : NCtx} {Γ : Ctx} {θ : Subst}

/-- (U1), the direction that needs no admissibility. -/
theorem U1_of_closed (h : ∀ x τ, Γ x = some (τ, Mode.g) → (θ.app x).vars = []) :
    (Γ.act θ).AllU := by
  intro z τ m hz
  obtain ⟨_, _, hm⟩ := Ctx.act_eq_some.mp hz
  cases m with
  | u => rfl
  | g =>
    obtain ⟨x, σ, hx, hzx⟩ := hm.mp rfl
    rw [h x σ hx] at hzx
    cases hzx

/-- **(U1)** `Γθ` is all-`ᵘ` iff `θ` maps every `ᵍ` variable of `Γ` to a
variable-free term. -/
theorem U1 (hθ : Admissible D Δ Γ θ) :
    (Γ.act θ).AllU ↔ ∀ x τ, Γ x = some (τ, Mode.g) → (θ.app x).vars = [] := by
  constructor
  · intro hU x τ hx
    cases hv : (θ.app x).vars with
    | nil => rfl
    | cons z zs =>
      have hz : z ∈ (θ.app x).vars := by simp [hv]
      have hg := hθ.isG_img (Ctx.isG_of hx) hz
      obtain ⟨σ, hσ⟩ := Ctx.isG_iff.mp hg
      have := hU z σ Mode.g hσ
      cases this
  · exact U1_of_closed

/-- (U1), "in particular": if `Γ` is all-`ᵘ`, so is `Γθ`. -/
theorem U1_allU (hΓ : Γ.AllU) : (Γ.act θ).AllU :=
  U1_of_closed (fun x τ hx => by have := hΓ x τ Mode.g hx; cases this)

/-- Under an all-`ᵘ` context, "ground" means variable-free. -/
theorem Ctx.AllU.gr_closed (hΓ : Γ.AllU) {t : Term} (h : Γ.gr t) : t.vars = [] := by
  cases hv : t.vars with
  | nil => rfl
  | cons x xs =>
    have hx := h x (by simp [hv])
    obtain ⟨τ, hτ⟩ := Ctx.isG_iff.mp hx
    have := hΓ x τ Mode.g hτ
    cases this

/-- **(U3)** A continuation context `Γ ⊕ g(…)` whose marked variables are all
mapped to variable-free terms stays all-`ᵘ` under `θ`. -/
theorem U3_vars (hΓ : Γ.AllU) {xs : List Var}
    (h : ∀ x, x ∈ xs → (θ.app x).vars = []) : ((Γ.mark xs).act θ).AllU := by
  apply U1_of_closed
  intro x τ hx
  obtain ⟨m₀, hm₀, hm⟩ := Ctx.mark_eq_some.mp hx
  by_cases hxs : x ∈ xs
  · exact h x hxs
  · simp [hxs] at hm
    subst hm
    have := hΓ x τ Mode.g hm₀
    cases this

/-- (U3) for `Γ ⊕ g(t̄)` when `t̄θ` is variable-free. -/
theorem U3 (hΓ : Γ.AllU) {ts : List Term} (h : Term.varsL (Term.substL θ ts) = []) :
    ((Γ.mark (Term.varsL ts)).act θ).AllU :=
  U3_vars hΓ (fun x hx => by
    cases hv : (θ.app x).vars with
    | nil => rfl
    | cons z zs =>
      have : z ∈ Term.varsL (Term.substL θ ts) :=
        (Term.mem_varsL_substL ts).mpr ⟨x, hx, by simp [hv]⟩
      rw [h] at this
      cases this)

/-- **(U2)** If `Γ` is all-`ᵘ` and `θ` unifies `t₁` and `t₂`, then
`(Γ ⊕ [t₁ = t₂])θ` is all-`ᵘ`. The statement is for any substitution that
unifies the two terms; `mgu(t₁, t₂)` is one. -/
theorem U2 (hΓ : Γ.AllU) {t₁ t₂ : Term} (hu : t₁.subst θ = t₂.subst θ) :
    ((Γ.markEq t₁ t₂).act θ).AllU := by
  by_cases h : Γ.gr t₁ ∨ Γ.gr t₂
  · rw [Ctx.markEq_of_ground h]
    -- the ground side is variable-free, so the common instance is
    have hclosed : (t₁.subst θ).vars = [] ∧ (t₂.subst θ).vars = [] := by
      rcases h with h | h
      · have hv := hΓ.gr_closed h
        have : t₁.subst θ = t₁ := Term.subst_eq_self (fun x hx => by rw [hv] at hx; cases hx)
        rw [← hu, this, hv]; exact ⟨rfl, rfl⟩
      · have hv := hΓ.gr_closed h
        have : t₂.subst θ = t₂ := Term.subst_eq_self (fun x hx => by rw [hv] at hx; cases hx)
        rw [hu, this, hv]; exact ⟨rfl, rfl⟩
    apply U3_vars hΓ
    intro x hx
    cases hv : (θ.app x).vars with
    | nil => rfl
    | cons z zs =>
      have hz : z ∈ (θ.app x).vars := by simp [hv]
      rcases List.mem_append.mp hx with hx | hx
      · have : z ∈ (t₁.subst θ).vars := (Term.mem_vars_subst t₁).mpr ⟨x, hx, hz⟩
        rw [hclosed.1] at this; cases this
      · have : z ∈ (t₂.subst θ).vars := (Term.mem_vars_subst t₂).mpr ⟨x, hx, hz⟩
        rw [hclosed.2] at this; cases this
  · have h₁ : ¬ Γ.gr t₁ := fun h' => h (Or.inl h')
    have h₂ : ¬ Γ.gr t₂ := fun h' => h (Or.inr h')
    rw [Ctx.markEq_of_not_ground h₁ h₂]
    exact U1_allU hΓ

end AllU

end StreamLog
