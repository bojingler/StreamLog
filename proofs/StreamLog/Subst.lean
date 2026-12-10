/-
StreamLog v0.10.1, §4.2: the definitions of the static substitution layer.

* admissible substitutions (A1)–(A3);
* the action of a substitution on a context, `Γθ`, and on an obligation, `Oθ`;
* realizations `ρ : Γ ⇒ Γ'` and the domain-restricted composite `ρ ; θ`;
* capability substitutions for a linear context (Lemma 2(i)).

In this file `Pi` stands for the linear context `Π` of the specification
(`Π` is a reserved token in Lean).
-/
import StreamLog.Typing

namespace StreamLog

/-! ### Admissible substitutions -/

/-- `θ` is admissible for `Γ` under `Δ` (§4.2). -/
structure Admissible (D : Decls) (Δ : NCtx) (Γ : Ctx) (θ : Subst) : Prop where
  /-- (A1) `dom θ ⊆ dom Γ` -/
  a1 : ∀ x, θ x ≠ none → Γ x ≠ none
  /-- (A2) idempotent, introduces no variable:
  `vars(xθ) ⊆ dom Γ ∖ dom θ` for every `x ∈ dom θ` -/
  a2 : ∀ x t, θ x = some t → ∀ z, z ∈ t.vars → Γ z ≠ none ∧ θ z = none
  /-- (A3) type-preserving: if `Γ(x) = τᵐ` then `Γ;Δ ⊢ xθ : τ` -/
  a3 : ∀ x τ m, Γ x = some (τ, m) → HasTy D Δ Γ (θ.app x) τ

/-! ### The context `Γθ` and the obligation `Oθ` -/

/-- The *Mode* clause: `z` is `ᵍ` in `Γθ` iff some variable that is `ᵍ` in
`Γ` has `z` in its image. -/
def Ctx.imgGround (Γ : Ctx) (θ : Subst) (z : Var) : Prop :=
  ∃ x τ, Γ x = some (τ, Mode.g) ∧ z ∈ (θ.app x).vars

open Classical in
/-- `Γθ`. *Domain*: the residual variables `dom Γ ∖ dom θ`. *Type*: kept.
*Mode*: `Ctx.imgGround`. -/
noncomputable def Ctx.act (Γ : Ctx) (θ : Subst) : Ctx := fun z =>
  match θ z with
  | some _ => none
  | none =>
    match Γ z with
    | some (τ, _) => some (τ, if Γ.imgGround θ z then Mode.g else Mode.u)
    | none => none

/-- `Oθ = ⋃ { vars(xθ) | x ∈ O }`. -/
def VSet.act (O : VSet) (θ : Subst) : VSet := fun z => ∃ x, O x ∧ z ∈ (θ.app x).vars

/-! ### Realizations -/

/-- `ρ : Γ ⇒ Γ'` under `Δ`, for the linear context `Pi` (§4.2). -/
structure Realizes (D : Decls) (Δ : NCtx) (Pi : PCtx) (ρ : Subst) (Γ Γ' : Ctx) : Prop where
  /-- the domain of `ρ` is exactly `dom Γ` -/
  dom_eq : ∀ x, ρ x ≠ none ↔ Γ x ≠ none
  /-- `Γ'` assigns only `ᵘ` modes -/
  allU : Γ'.AllU
  /-- `dom Γ' ∩ pv(Π) = ∅` -/
  mixed : ∀ x, Γ' x ≠ none → Pi (.pvar x) = none
  /-- a ground variable is realized by a value, typed in the empty context -/
  ground : ∀ x τ, Γ x = some (τ, Mode.g) → HasTy D Δ Ctx.empty (ρ.app x) τ
  /-- an unbound variable is realized by a term over the residual context -/
  unbound : ∀ x τ, Γ x = some (τ, Mode.u) → HasTy D Δ Γ' (ρ.app x) τ

/-- The domain-restricted composite `ρ ; θ`: domain `dom ρ`, `x ↦ (xρ)θ`. -/
def Subst.seq (ρ θ : Subst) : Subst := fun x => (ρ x).map (Term.subst θ)

/-- The ordinary composite `ρθ`, which also acts on the variables outside
`dom ρ` (and is therefore *not* what a realization is updated with, R5). -/
def Subst.comp (ρ θ : Subst) : Subst := fun x =>
  match ρ x with
  | some t => some (t.subst θ)
  | none => θ x

infixl:70 " ;ₛ " => Subst.seq

/-! ### Instance substitution on contexts (Lemma 10(a)) -/

/-- `Γσ`: types substituted, modes kept. -/
def Ctx.tsubst (σ : Inst) (Γ : Ctx) : Ctx := fun x => (Γ x).map (fun p => (p.1.isubst σ, p.2))
/-- `Δσ`. -/
def NCtx.tsubst (σ : Inst) (Δ : NCtx) : NCtx := fun n => (Δ n).map (Ty.isubst σ)
/-- `Πσ`. -/
def PCtx.tsubst (σ : Inst) (Pi : PCtx) : PCtx := fun w => (Pi w).map (Ty.isubst σ)

/-! ### Binder conditions -/

/-- The value binders of `P` are apart from `dom Γ'`: the representative of
`P` that the definition of a realization asks for. -/
def Proc.BindersApart (P : Proc) (Γ' : Ctx) : Prop := ∀ x, x ∈ P.bv → Γ' x = none

def Goal.BindersApart (G : Goal) (Γ' : Ctx) : Prop := ∀ x, x ∈ G.bv → Γ' x = none

/-! ### Capability substitutions (Lemma 2(i)) -/

/-- `Πρ = { ρ(w) : prom(τ) | w : prom(τ) ∈ Π }`, as a relation between `Π`
and its image. -/
structure PCtx.IsImage (ρ : CapSubst) (Pi Pi' : PCtx) : Prop where
  fwd : ∀ w τ, Pi w = some τ → Pi' (w.csubst ρ) = some τ
  bwd : ∀ w' τ, Pi' w' = some τ → ∃ w, w.csubst ρ = w' ∧ Pi w = some τ

/-- `ρ` is a capability substitution for `Π`, injective on the **whole** of
`dom Π` and compatible with `Γ`. That `ρ` is the identity on the concrete
capabilities holds by the definition of `Cap.csubst`. -/
structure CapSubstFor (ρ : CapSubst) (Pi : PCtx) (Γ : Ctx) : Prop where
  inj : ∀ w₁ w₂, Pi w₁ ≠ none → Pi w₂ ≠ none → w₁.csubst ρ = w₂.csubst ρ → w₁ = w₂
  compat : ∀ w y, Pi w ≠ none → w.csubst ρ = .pvar y → Γ y = none

/-- The weaker condition that R22 shows to be insufficient: injective on the
promise variables of `dom Π` only. -/
def CapSubst.InjOnPVars (ρ : CapSubst) (Pi : PCtx) : Prop :=
  ∀ y₁ y₂, Pi (.pvar y₁) ≠ none → Pi (.pvar y₂) ≠ none →
    (Cap.pvar y₁).csubst ρ = (Cap.pvar y₂).csubst ρ → y₁ = y₂

end StreamLog
