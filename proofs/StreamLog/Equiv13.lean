/-
StreamLog v0.13, §3.2: the three equivalences of the specification, for the labels of
v0.13, and that each implies the next.

* A transition system is a relation `σ → Label13 → σ → Prop` (`LTS`). `CStep P` is that of
  §3.3 on configurations: `some S` is a state, `none` is the halted configuration `⊥`, and
  the outcome labels `✓` and `δ` are the labels of the steps into `⊥`. They are visible.
* `Bisimilar` is `∼`, `WBisimilar` is `≈`, `TraceEq` is `≈ₜᵣ`. They are stated between two
  systems that may differ, since Theorem 4(c) compares a state of the calculus with one that
  has the auxiliary task `Ω`; for one system they are the relations of §3.2 (`Bisimilar.symm`
  and `.trans`, `WBisimilar.symm` and `.trans` give the largest symmetric relation its
  properties).
* `Tr L a w`: `w` is the sequence of visible labels of an execution prefix from `a`.
* `Bisimilar.weak`: `∼` implies `≈`; `WBisimilar.traceEq`: `≈` implies `≈ₜᵣ`; `WeakSim.tr`:
  a weak simulation gives the inclusion of traces.
-/
import StreamLog.Dynamic13

namespace StreamLog

/-- A transition system with the labels of v0.13. -/
abbrev LTS (σ : Type) := σ → Label13 → σ → Prop

/-- The transitions of configurations: a state, or `none` for the halted `⊥`. -/
inductive CStep (P : Program) : LTS (Option State13) where
  | mk {S : State13} {ℓ : Label13} {o : Option State13} : Step13 P S ℓ o → CStep P (some S) ℓ o

section Defs

variable {σ σ₁ σ₂ σ₃ : Type}

/-- `τ*`. -/
def Taus (L : LTS σ) : σ → σ → Prop := Star (fun a b => L a .tau b)

/-- What matches a transition with label `ℓ` in a weak bisimulation: `τ*` for `τ`,
`τ* ℓ τ*` for a visible `ℓ`. -/
def Weak (L : LTS σ) (a : σ) (ℓ : Label13) (b : σ) : Prop :=
  (ℓ = .tau ∧ Taus L a b) ∨ (ℓ ≠ .tau ∧ ∃ a₁ a₂, Taus L a a₁ ∧ L a₁ ℓ a₂ ∧ Taus L a₂ b)

/-- An execution prefix with its visible labels. -/
inductive Run (L : LTS σ) : σ → List Label13 → σ → Prop where
  | refl {a : σ} : Run L a [] a
  | tau {a b c : σ} {w : List Label13} : L a .tau b → Run L b w c → Run L a w c
  | vis {a b c : σ} {w : List Label13} {ℓ : Label13} :
      L a ℓ b → ℓ ≠ .tau → Run L b w c → Run L a (ℓ :: w) c

/-- `w ∈ Tr(a)`: a visible trace of `a`. -/
def Tr (L : LTS σ) (a : σ) (w : List Label13) : Prop := ∃ b, Run L a w b

/-- Every transition on the left is matched by one with the same label on the right. -/
def StrongSim (L₁ : LTS σ₁) (L₂ : LTS σ₂) (R : σ₁ → σ₂ → Prop) : Prop :=
  ∀ a b ℓ a', R a b → L₁ a ℓ a' → ∃ b', L₂ b ℓ b' ∧ R a' b'

/-- Every transition on the left is matched by a weak one on the right. -/
def WeakSim (L₁ : LTS σ₁) (L₂ : LTS σ₂) (R : σ₁ → σ₂ → Prop) : Prop :=
  ∀ a b ℓ a', R a b → L₁ a ℓ a' → ∃ b', Weak L₂ b ℓ b' ∧ R a' b'

/-- `a ∼ b` (§3.2). -/
def Bisimilar (L₁ : LTS σ₁) (L₂ : LTS σ₂) (a : σ₁) (b : σ₂) : Prop :=
  ∃ R : σ₁ → σ₂ → Prop, StrongSim L₁ L₂ R ∧ StrongSim L₂ L₁ (fun y x => R x y) ∧ R a b

/-- `a ≈ b` (§3.2). -/
def WBisimilar (L₁ : LTS σ₁) (L₂ : LTS σ₂) (a : σ₁) (b : σ₂) : Prop :=
  ∃ R : σ₁ → σ₂ → Prop, WeakSim L₁ L₂ R ∧ WeakSim L₂ L₁ (fun y x => R x y) ∧ R a b

/-- `a ≈ₜᵣ b` (§3.2): `Tr(a) = Tr(b)`. -/
def TraceEq (L₁ : LTS σ₁) (L₂ : LTS σ₂) (a : σ₁) (b : σ₂) : Prop := ∀ w, Tr L₁ a w ↔ Tr L₂ b w

end Defs

section Facts

variable {σ σ₁ σ₂ σ₃ : Type} {L : LTS σ} {L₁ : LTS σ₁} {L₂ : LTS σ₂} {L₃ : LTS σ₃}

theorem Weak.of_step {a b : σ} {ℓ : Label13} (h : L a ℓ b) : Weak L a ℓ b := by
  by_cases hℓ : ℓ = .tau
  · subst hℓ; exact Or.inl ⟨rfl, Star.single h⟩
  · exact Or.inr ⟨hℓ, a, b, .refl, h, .refl⟩

/-- `τ*` steps before a step give a weak transition. -/
theorem Weak.of_taus_step {a a₁ b : σ} {ℓ : Label13} (h₁ : Taus L a a₁) (h : L a₁ ℓ b) :
    Weak L a ℓ b := by
  by_cases hℓ : ℓ = .tau
  · subst hℓ; exact Or.inl ⟨rfl, h₁.tail h⟩
  · exact Or.inr ⟨hℓ, a₁, b, h₁, h, .refl⟩

theorem Weak.none {a : σ} : Weak L a .tau a := Or.inl ⟨rfl, .refl⟩

theorem Run.trans {a b c : σ} {w₁ w₂ : List Label13} (h₁ : Run L a w₁ b) (h₂ : Run L b w₂ c) :
    Run L a (w₁ ++ w₂) c := by
  induction h₁ with
  | refl => exact h₂
  | tau hs _ ih => exact .tau hs (ih h₂)
  | vis hs hne _ ih => exact .vis hs hne (ih h₂)

theorem Run.of_taus {a b : σ} (h : Taus L a b) : Run L a [] b := by
  induction h with
  | refl => exact .refl
  | tail _ hs ih => exact ih.trans (.tau hs .refl)

theorem Weak.run_tau {a b : σ} (h : Weak L a .tau b) : Run L a [] b := by
  rcases h with ⟨_, h⟩ | ⟨h, _⟩
  · exact .of_taus h
  · exact absurd rfl h

theorem Weak.run_vis {a b : σ} {ℓ : Label13} (hℓ : ℓ ≠ .tau) (h : Weak L a ℓ b) :
    Run L a [ℓ] b := by
  rcases h with ⟨h, _⟩ | ⟨_, a₁, a₂, h₁, h, h₂⟩
  · exact absurd h hℓ
  · exact (Run.of_taus h₁).trans (.vis h hℓ (.of_taus h₂))

/-- A weak simulation carries executions, with their visible labels. -/
theorem WeakSim.run {R : σ₁ → σ₂ → Prop} (hR : WeakSim L₁ L₂ R) {a a' : σ₁} {b : σ₂}
    {w : List Label13} (hab : R a b) (hx : Run L₁ a w a') : ∃ b', Run L₂ b w b' ∧ R a' b' := by
  induction hx generalizing b with
  | refl => exact ⟨b, .refl, hab⟩
  | tau hs _ ih =>
    obtain ⟨b₁, hw, h₁⟩ := hR _ _ _ _ hab hs
    obtain ⟨b', hx', h'⟩ := ih h₁
    exact ⟨b', hw.run_tau.trans hx', h'⟩
  | vis hs hne _ ih =>
    obtain ⟨b₁, hw, h₁⟩ := hR _ _ _ _ hab hs
    obtain ⟨b', hx', h'⟩ := ih h₁
    exact ⟨b', (hw.run_vis hne).trans hx', h'⟩

/-- A weak simulation gives the inclusion of traces. -/
theorem WeakSim.tr {R : σ₁ → σ₂ → Prop} (hR : WeakSim L₁ L₂ R) {a : σ₁} {b : σ₂} (hab : R a b)
    {w : List Label13} (h : Tr L₁ a w) : Tr L₂ b w :=
  let ⟨_, hx⟩ := h
  let ⟨b', hx', _⟩ := hR.run hab hx
  ⟨b', hx'⟩

theorem StrongSim.weak {R : σ₁ → σ₂ → Prop} (h : StrongSim L₁ L₂ R) : WeakSim L₁ L₂ R := by
  intro a b ℓ a' hab hs
  obtain ⟨b', hs', h'⟩ := h a b ℓ a' hab hs
  exact ⟨b', .of_step hs', h'⟩

/-- `∼` implies `≈`. -/
theorem Bisimilar.weak {a : σ₁} {b : σ₂} (h : Bisimilar L₁ L₂ a b) : WBisimilar L₁ L₂ a b :=
  let ⟨R, h₁, h₂, hab⟩ := h
  ⟨R, h₁.weak, h₂.weak, hab⟩

/-- `≈` implies `≈ₜᵣ`. -/
theorem WBisimilar.traceEq {a : σ₁} {b : σ₂} (h : WBisimilar L₁ L₂ a b) : TraceEq L₁ L₂ a b :=
  let ⟨_, h₁, h₂, hab⟩ := h
  fun _ => ⟨h₁.tr hab, h₂.tr hab⟩

theorem Bisimilar.refl (a : σ) : Bisimilar L L a a :=
  ⟨Eq, fun _ _ _ a' e hs => ⟨a', e ▸ hs, rfl⟩, fun _ _ _ a' e hs => ⟨a', e ▸ hs, rfl⟩, rfl⟩

theorem Bisimilar.symm {a : σ₁} {b : σ₂} (h : Bisimilar L₁ L₂ a b) : Bisimilar L₂ L₁ b a :=
  let ⟨R, h₁, h₂, hab⟩ := h
  ⟨fun y x => R x y, h₂, h₁, hab⟩

theorem StrongSim.comp {R : σ₁ → σ₂ → Prop} {R' : σ₂ → σ₃ → Prop} (h : StrongSim L₁ L₂ R)
    (h' : StrongSim L₂ L₃ R') : StrongSim L₁ L₃ (fun a c => ∃ b, R a b ∧ R' b c) := by
  rintro a c ℓ a' ⟨b, hab, hbc⟩ hs
  obtain ⟨b', hs', h₁⟩ := h _ _ _ _ hab hs
  obtain ⟨c', hs'', h₂⟩ := h' _ _ _ _ hbc hs'
  exact ⟨c', hs'', b', h₁, h₂⟩

theorem StrongSim.congr {R R' : σ₁ → σ₂ → Prop} (h : StrongSim L₁ L₂ R)
    (e : ∀ a b, R a b ↔ R' a b) : StrongSim L₁ L₂ R' := by
  intro a b ℓ a' hab hs
  obtain ⟨b', hs', h'⟩ := h _ _ _ _ ((e _ _).2 hab) hs
  exact ⟨b', hs', (e _ _).1 h'⟩

theorem Bisimilar.trans {a : σ₁} {b : σ₂} {c : σ₃} (h : Bisimilar L₁ L₂ a b)
    (h' : Bisimilar L₂ L₃ b c) : Bisimilar L₁ L₃ a c := by
  obtain ⟨R, h₁, h₂, hab⟩ := h
  obtain ⟨R', h₁', h₂', hbc⟩ := h'
  exact ⟨fun x z => ∃ y, R x y ∧ R' y z, h₁.comp h₁',
    (h₂'.comp h₂).congr fun _ _ => ⟨fun ⟨y, p, q⟩ => ⟨y, q, p⟩, fun ⟨y, p, q⟩ => ⟨y, q, p⟩⟩,
    b, hab, hbc⟩

/-- A weak simulation carries weak transitions. -/
theorem WeakSim.weak {R : σ₁ → σ₂ → Prop} (h : WeakSim L₁ L₂ R) {a a' : σ₁} {b : σ₂}
    {ℓ : Label13} (hab : R a b) (hw : Weak L₁ a ℓ a') : ∃ b', Weak L₂ b ℓ b' ∧ R a' b' := by
  have taus : ∀ {x x' : σ₁} {y : σ₂}, R x y → Taus L₁ x x' → ∃ y', Taus L₂ y y' ∧ R x' y' := by
    intro x x' y hxy ht
    induction ht with
    | refl => exact ⟨y, .refl, hxy⟩
    | tail _ hs ih =>
      obtain ⟨y₁, ht₁, h₁⟩ := ih
      obtain ⟨y', hw', h'⟩ := h _ _ _ _ h₁ hs
      rcases hw' with ⟨_, hw'⟩ | ⟨hne, _⟩
      · exact ⟨y', ht₁.trans hw', h'⟩
      · exact absurd rfl hne
  rcases hw with ⟨rfl, ht⟩ | ⟨hne, a₁, a₂, ht₁, hs, ht₂⟩
  · obtain ⟨b', ht', h'⟩ := taus hab ht
    exact ⟨b', Or.inl ⟨rfl, ht'⟩, h'⟩
  · obtain ⟨b₁, hb₁, h₁⟩ := taus hab ht₁
    obtain ⟨b₂, hw₂, h₂⟩ := h _ _ _ _ h₁ hs
    obtain ⟨b', hb', h'⟩ := taus h₂ ht₂
    rcases hw₂ with ⟨e, _⟩ | ⟨_, c₁, c₂, hc₁, hs', hc₂⟩
    · exact absurd e hne
    · exact ⟨b', Or.inr ⟨hne, c₁, c₂, hb₁.trans hc₁, hs', hc₂.trans hb'⟩, h'⟩

theorem WeakSim.comp {R : σ₁ → σ₂ → Prop} {R' : σ₂ → σ₃ → Prop} (h : WeakSim L₁ L₂ R)
    (h' : WeakSim L₂ L₃ R') : WeakSim L₁ L₃ (fun a c => ∃ b, R a b ∧ R' b c) := by
  rintro a c ℓ a' ⟨b, hab, hbc⟩ hs
  obtain ⟨b', hw, h₁⟩ := h _ _ _ _ hab hs
  obtain ⟨c', hw', h₂⟩ := h'.weak hbc hw
  exact ⟨c', hw', b', h₁, h₂⟩

theorem WBisimilar.symm {a : σ₁} {b : σ₂} (h : WBisimilar L₁ L₂ a b) : WBisimilar L₂ L₁ b a :=
  let ⟨R, h₁, h₂, hab⟩ := h
  ⟨fun y x => R x y, h₂, h₁, hab⟩

theorem WBisimilar.trans {a : σ₁} {b : σ₂} {c : σ₃} (h : WBisimilar L₁ L₂ a b)
    (h' : WBisimilar L₂ L₃ b c) : WBisimilar L₁ L₃ a c := by
  obtain ⟨R, h₁, h₂, hab⟩ := h
  obtain ⟨R', h₁', h₂', hbc⟩ := h'
  refine ⟨fun x z => ∃ y, R x y ∧ R' y z, h₁.comp h₁', ?_, b, hab, hbc⟩
  intro c a ℓ c' hca hs
  obtain ⟨y, p, q⟩ := hca
  obtain ⟨a', hw, y', p', q'⟩ := (h₂'.comp h₂) c a ℓ c' ⟨y, q, p⟩ hs
  exact ⟨a', hw, y', q', p'⟩

end Facts

end StreamLog
