/-
Unfolding lemmas for the definitions of `Syntax`, `Typing` and `Subst`.
Nothing here is a statement of the specification; these are the computation
rules that the regression cases and the proofs both use.
-/
import StreamLog.Subst

namespace StreamLog

/-! ### Substitutions -/

namespace Subst

theorem app_of_none {θ : Subst} {x : Var} (h : θ x = none) : θ.app x = .var x := by
  simp [app, h]

theorem app_of_some {θ : Subst} {x : Var} {t : Term} (h : θ x = some t) : θ.app x = t := by
  simp [app, h]

@[simp] theorem empty_app (x : Var) : Subst.empty.app x = .var x := rfl

theorem erase_of_none {θ : Subst} {x : Var} (h : θ x = none) : θ.erase x = θ := by
  funext y
  by_cases hy : y = x
  · subst hy; simp [erase, h]
  · simp [erase, hy]

@[simp] theorem single_same (x : Var) (t : Term) : (single x t) x = some t := by simp [single]

theorem single_other {x y : Var} (t : Term) (h : y ≠ x) : (single x t) y = none := by
  simp [single, h]

@[simp] theorem upd_same (θ : Subst) (x : Var) (t : Term) : (θ.upd x t) x = some t := by
  simp [upd]

theorem upd_other {θ : Subst} {x y : Var} (t : Term) (h : y ≠ x) : (θ.upd x t) y = θ y := by
  simp [upd, h]

end Subst

/-! ### Terms -/

namespace Term

theorem mem_varsL {x : Var} : ∀ {ts : List Term}, x ∈ varsL ts ↔ ∃ t, t ∈ ts ∧ x ∈ t.vars
  | [] => by simp [varsL]
  | t :: ts => by
    simp only [varsL, List.mem_append, List.mem_cons, mem_varsL (ts := ts)]
    constructor
    · rintro (h | ⟨t', ht', hx⟩)
      · exact ⟨t, Or.inl rfl, h⟩
      · exact ⟨t', Or.inr ht', hx⟩
    · rintro ⟨t', (rfl | ht'), hx⟩
      · exact Or.inl hx
      · exact Or.inr ⟨t', ht', hx⟩

theorem mem_namesL {n : Name} : ∀ {ts : List Term}, n ∈ namesL ts ↔ ∃ t, t ∈ ts ∧ n ∈ t.names
  | [] => by simp [namesL]
  | t :: ts => by
    simp only [namesL, List.mem_append, List.mem_cons, mem_namesL (ts := ts)]
    constructor
    · rintro (h | ⟨t', ht', hx⟩)
      · exact ⟨t, Or.inl rfl, h⟩
      · exact ⟨t', Or.inr ht', hx⟩
    · rintro ⟨t', (rfl | ht'), hx⟩
      · exact Or.inl hx
      · exact Or.inr ⟨t', ht', hx⟩

theorem substL_eq_map (θ : Subst) : ∀ ts : List Term, substL θ ts = ts.map (subst θ)
  | [] => rfl
  | t :: ts => by simp [substL, substL_eq_map θ ts]

@[simp] theorem length_substL (θ : Subst) (ts : List Term) : (substL θ ts).length = ts.length := by
  simp [substL_eq_map]

mutual
/-- `vars(tθ) = ⋃ { vars(xθ) | x ∈ vars(t) }`. -/
theorem mem_vars_subst {θ : Subst} {z : Var} :
    ∀ t : Term, z ∈ (t.subst θ).vars ↔ ∃ x, x ∈ t.vars ∧ z ∈ (θ.app x).vars
  | .var x => by simp [subst, vars]
  | .const _ => by simp [subst, vars]
  | .con _ args => by simpa [subst, vars] using mem_varsL_substL args
  | .name _ => by simp [subst, vars]
  | .setv vs => by simpa [subst, vars] using mem_varsL_substL vs
theorem mem_varsL_substL {θ : Subst} {z : Var} :
    ∀ ts : List Term, z ∈ varsL (substL θ ts) ↔ ∃ x, x ∈ varsL ts ∧ z ∈ (θ.app x).vars
  | [] => by simp [substL, varsL]
  | t :: ts => by
    simp only [substL, varsL, List.mem_append, mem_vars_subst t, mem_varsL_substL ts]
    constructor
    · rintro (⟨x, hx, hz⟩ | ⟨x, hx, hz⟩)
      · exact ⟨x, Or.inl hx, hz⟩
      · exact ⟨x, Or.inr hx, hz⟩
    · rintro ⟨x, (hx | hx), hz⟩
      · exact Or.inl ⟨x, hx, hz⟩
      · exact Or.inr ⟨x, hx, hz⟩
end

mutual
/-- A substitution is determined by its values on the variables of the term. -/
theorem subst_congr {θ θ' : Subst} :
    ∀ t : Term, (∀ x, x ∈ t.vars → θ.app x = θ'.app x) → t.subst θ = t.subst θ'
  | .var x, h => by simpa [subst] using h x (by simp [vars])
  | .const _, _ => rfl
  | .con g args, h => by
    simp only [subst]; rw [substL_congr args (by simpa [vars] using h)]
  | .name _, _ => rfl
  | .setv vs, h => by
    simp only [subst]; rw [substL_congr vs (by simpa [vars] using h)]
theorem substL_congr {θ θ' : Subst} :
    ∀ ts : List Term, (∀ x, x ∈ varsL ts → θ.app x = θ'.app x) → substL θ ts = substL θ' ts
  | [], _ => rfl
  | t :: ts, h => by
    simp only [substL]
    rw [subst_congr t (fun x hx => h x (by simp [varsL, hx])),
        substL_congr ts (fun x hx => h x (by simp [varsL, hx]))]
end

mutual
theorem subst_empty : ∀ t : Term, t.subst Subst.empty = t
  | .var x => rfl
  | .const _ => rfl
  | .con g args => by simp [subst, substL_empty args]
  | .name _ => rfl
  | .setv vs => by simp [subst, substL_empty vs]
theorem substL_empty : ∀ ts : List Term, substL Subst.empty ts = ts
  | [] => rfl
  | t :: ts => by simp [substL, subst_empty t, substL_empty ts]
end

/-- A substitution that is undefined on the variables of `t` leaves `t` alone. -/
theorem subst_eq_self {θ : Subst} {t : Term} (h : ∀ x, x ∈ t.vars → θ x = none) :
    t.subst θ = t := by
  have := subst_congr (θ := θ) (θ' := Subst.empty) t
    (fun x hx => by simp [Subst.app_of_none (h x hx)])
  rw [this, subst_empty]

theorem substL_eq_self {θ : Subst} {ts : List Term} (h : ∀ x, x ∈ varsL ts → θ x = none) :
    substL θ ts = ts := by
  have := substL_congr (θ := θ) (θ' := Subst.empty) ts
    (fun x hx => by simp [Subst.app_of_none (h x hx)])
  rw [this, substL_empty]

end Term

/-! ### Contexts -/

namespace Ctx

@[simp] theorem empty_apply (x : Var) : Ctx.empty x = none := rfl

@[simp] theorem ext_same (Γ : Ctx) (x : Var) (τ : Ty) (m : Mode) : Γ.ext x τ m x = some (τ, m) := by
  simp [ext]

theorem ext_other {Γ : Ctx} {x y : Var} (τ : Ty) (m : Mode) (h : y ≠ x) :
    Γ.ext x τ m y = Γ y := by
  simp [ext, h]

theorem isG_iff {Γ : Ctx} {x : Var} : Γ.isG x = true ↔ ∃ τ, Γ x = some (τ, Mode.g) := by
  unfold isG
  cases h : Γ x with
  | none => simp
  | some p =>
    obtain ⟨τ, m⟩ := p
    cases m <;> simp

theorem isG_of {Γ : Ctx} {x : Var} {τ : Ty} (h : Γ x = some (τ, Mode.g)) : Γ.isG x = true :=
  isG_iff.mpr ⟨τ, h⟩

theorem grB_iff {Γ : Ctx} {t : Term} : Γ.grB t = true ↔ Γ.gr t := by
  simp [grB, gr, List.all_eq_true]

theorem mark_eq_some {Γ : Ctx} {xs : List Var} {x : Var} {τ : Ty} {m : Mode} :
    Γ.mark xs x = some (τ, m) ↔
      ∃ m₀, Γ x = some (τ, m₀) ∧ m = (if x ∈ xs then Mode.g else m₀) := by
  unfold mark
  cases h : Γ x with
  | none => simp
  | some p =>
    obtain ⟨τ', m'⟩ := p
    simp only [Option.some.injEq, Prod.mk.injEq]
    constructor
    · rintro ⟨rfl, rfl⟩; exact ⟨m', ⟨rfl, rfl⟩, rfl⟩
    · rintro ⟨m₀, ⟨rfl, rfl⟩, rfl⟩; exact ⟨rfl, rfl⟩

theorem mark_eq_none {Γ : Ctx} {xs : List Var} {x : Var} : Γ.mark xs x = none ↔ Γ x = none := by
  unfold mark
  cases h : Γ x with
  | none => simp
  | some p => obtain ⟨τ', m'⟩ := p; simp

/-- Marking keeps types and only ever turns `ᵘ` into `ᵍ`. -/
theorem isG_mark {Γ : Ctx} {xs : List Var} {x : Var} :
    (Γ.mark xs).isG x = true ↔ Γ.isG x = true ∨ (x ∈ xs ∧ Γ x ≠ none) := by
  rw [isG_iff, isG_iff]
  constructor
  · rintro ⟨τ, h⟩
    obtain ⟨m₀, h₀, hm⟩ := mark_eq_some.mp h
    by_cases hx : x ∈ xs
    · exact Or.inr ⟨hx, by simp [h₀]⟩
    · simp [hx] at hm; subst hm; exact Or.inl ⟨τ, h₀⟩
  · rintro (⟨τ, h⟩ | ⟨hx, hne⟩)
    · exact ⟨τ, mark_eq_some.mpr ⟨Mode.g, h, by simp⟩⟩
    · cases h : Γ x with
      | none => exact absurd h hne
      | some p =>
        obtain ⟨τ, m⟩ := p
        exact ⟨τ, mark_eq_some.mpr ⟨m, h, by simp [hx]⟩⟩

theorem markEq_of_ground {Γ : Ctx} {t₁ t₂ : Term} (h : Γ.gr t₁ ∨ Γ.gr t₂) :
    Γ.markEq t₁ t₂ = Γ.mark (t₁.vars ++ t₂.vars) := by
  unfold markEq
  have : (Γ.grB t₁ || Γ.grB t₂) = true := by
    rcases h with h | h
    · simp [grB_iff.mpr h]
    · simp [grB_iff.mpr h]
  simp [this]

theorem markEq_of_not_ground {Γ : Ctx} {t₁ t₂ : Term} (h₁ : ¬ Γ.gr t₁) (h₂ : ¬ Γ.gr t₂) :
    Γ.markEq t₁ t₂ = Γ := by
  unfold markEq
  have e₁ : Γ.grB t₁ = false := by
    cases h : Γ.grB t₁ with
    | false => rfl
    | true => exact absurd (grB_iff.mp h) h₁
  have e₂ : Γ.grB t₂ = false := by
    cases h : Γ.grB t₂ with
    | false => rfl
    | true => exact absurd (grB_iff.mp h) h₂
  simp [e₁, e₂]

/-! The action `Γθ`, clause by clause (§4.2). -/

theorem act_eq_none {Γ : Ctx} {θ : Subst} {z : Var} :
    Γ.act θ z = none ↔ θ z ≠ none ∨ Γ z = none := by
  unfold act
  cases hθ : θ z with
  | some t => simp
  | none =>
    cases hΓ : Γ z with
    | none => simp
    | some p => obtain ⟨τ, m⟩ := p; simp

theorem act_eq_some {Γ : Ctx} {θ : Subst} {z : Var} {τ : Ty} {m : Mode} :
    Γ.act θ z = some (τ, m) ↔
      θ z = none ∧ (∃ m₀, Γ z = some (τ, m₀)) ∧ (m = Mode.g ↔ Γ.imgGround θ z) := by
  unfold act
  cases hθ : θ z with
  | some t => simp
  | none =>
    cases hΓ : Γ z with
    | none => simp
    | some p =>
      obtain ⟨τ', m'⟩ := p
      by_cases hg : Γ.imgGround θ z
      · simp only [hg, ite_true, Option.some.injEq, Prod.mk.injEq, true_and, iff_true]
        constructor
        · rintro ⟨rfl, rfl⟩; exact ⟨⟨m', rfl, rfl⟩, rfl⟩
        · rintro ⟨⟨m₀, rfl, _⟩, rfl⟩; exact ⟨rfl, rfl⟩
      · simp only [hg, ite_false, Option.some.injEq, Prod.mk.injEq, true_and, iff_false]
        constructor
        · rintro ⟨rfl, rfl⟩; exact ⟨⟨m', rfl, rfl⟩, by simp⟩
        · rintro ⟨⟨m₀, rfl, _⟩, hm⟩
          refine ⟨rfl, ?_⟩
          cases m with
          | g => exact absurd rfl hm
          | u => rfl

theorem isG_act {Γ : Ctx} {θ : Subst} {z : Var} :
    (Γ.act θ).isG z = true ↔ θ z = none ∧ Γ z ≠ none ∧ Γ.imgGround θ z := by
  rw [isG_iff]
  constructor
  · rintro ⟨τ, h⟩
    obtain ⟨h₁, ⟨m₀, h₂⟩, h₃⟩ := act_eq_some.mp h
    exact ⟨h₁, by simp [h₂], h₃.mp rfl⟩
  · rintro ⟨h₁, h₂, h₃⟩
    cases h : Γ z with
    | none => exact absurd h h₂
    | some p =>
      obtain ⟨τ, m⟩ := p
      exact ⟨τ, act_eq_some.mpr ⟨h₁, ⟨m, h⟩, by simp [h₃]⟩⟩

end Ctx

namespace PCtx
@[simp] theorem empty_apply (w : Cap) : PCtx.empty w = none := rfl
@[simp] theorem ins_same (Pi : PCtx) (w : Cap) (τ : Ty) : Pi.ins w τ w = some τ := by simp [ins]
theorem ins_other {Pi : PCtx} {w v : Cap} (τ : Ty) (h : v ≠ w) : Pi.ins w τ v = Pi v := by
  simp [ins, h]
@[simp] theorem erase_same (Pi : PCtx) (w : Cap) : Pi.erase w w = none := by simp [erase]
theorem erase_other {Pi : PCtx} {w v : Cap} (h : v ≠ w) : Pi.erase w v = Pi v := by
  simp [erase, h]
end PCtx

namespace NCtx
@[simp] theorem empty_apply (n : Name) : NCtx.empty n = none := rfl
@[simp] theorem ext_same (Δ : NCtx) (n : Name) (τ : Ty) : Δ.ext n τ n = some τ := by simp [ext]
theorem ext_other {Δ : NCtx} {n k : Name} (τ : Ty) (h : k ≠ n) : Δ.ext n τ k = Δ k := by
  simp [ext, h]
end NCtx

end StreamLog
