/-
StreamLog v0.10.1, §1.8: built-ins as instances of the schema.

The results of §4 are proved for every table of built-ins that satisfies
(B1)–(B4) (`BuiltinsOk`, `ConfigTyping.lean`); no proof has a case for a
particular built-in. This file shows that `member` is such a built-in:

* its schema is `member : −⋄α × +set(⋄α)` (`memberSchema`); the instances
  are the signatures `−τ × +set(τ)` with `τ` name-free (`member_instance`);
* `⟦member⟧ = { (v, V) | V a set value, v ∈ V }` (§3.4, `memberInterp`);
* its completions at the input `V = {v₁, …, vₙ}` are the one-tuples
  `(v₁), …, (vₙ)`, in the order in which the set value lists its elements,
  which for a value is the canonical order (`memberCompletions`);
* it satisfies (B1)–(B4) in every program whose table lists it with these
  (`member_ok`).

S-BUILTIN instantiated with these is the rule S-MEMBER of v0.8: one branch
`⟨r, (u = vⱼ) . G⟩` per element (`RegressionDyn.lean`, R20).
-/
import StreamLog.ConfigTyping
import StreamLog.Basic

namespace StreamLog

/-! ### Name-free types -/

/-- The name-free parameter `⋄αᵢ`. -/
abbrev nfParam (i : Nat) : Ty := .param ⟨i, true⟩

/-- A schema type built from name-free parameters, base types and `set(·)`
only. -/
def Ty.plain : Ty → Bool
  | .param π => π.nf
  | .base _ => true
  | .set σ => σ.plain
  | _ => false

theorem Ty.inst_nameFree {D : Decls} {σ : Inst} (hs : InstSubst D σ) :
    ∀ τ : Ty, τ.plain = true → (τ.isubst σ).NameFree D
  | .param π, h => hs π h
  | .base b, _ => Ty.NameFree.base D b
  | .set τ, h => (Ty.inst_nameFree hs τ h).set
  | .data _ _, h => by cases h
  | .ch _, h => by cases h
  | .fut _, h => by cases h

/-- (B1) for a schema whose types are plain: every type of every instance is
name-free. -/
theorem nameFree_of_plain {D : Decls} {sch : Schema} (hp : ∀ e, e ∈ sch → e.2.plain = true) :
    ∀ sig, IsInstance D sch sig → ∀ e, e ∈ sig → e.2.NameFree D := by
  rintro sig ⟨s, hs, rfl⟩ e he
  obtain ⟨e₀, he₀, rfl⟩ := List.mem_map.mp he
  exact Ty.inst_nameFree hs e₀.2 (hp e₀ he₀)

/-- The modes of an instance are those of the schema. -/
theorem Schema.inst_modes (sch : Schema) (s : Inst) :
    (sch.inst s).map Prod.fst = sch.modes := by
  simp [Schema.inst, Schema.modes, Function.comp_def]

/-- The instance substitution that sends `⋄α₀` to `τ` and every other
parameter to itself. -/
def inst0 (τ : Ty) : Inst := fun π => if π = ⟨0, true⟩ then τ else .param π

theorem inst0_ok {D : Decls} {τ : Ty} (hτ : τ.NameFree D) : InstSubst D (inst0 τ) := by
  intro π hπ
  unfold inst0
  split
  · exact hτ
  · exact Ty.NameFree.param D hπ

/-! ### `member` -/

/-- `member : −⋄α × +set(⋄α)` (§1.6, §1.8). -/
def memberSchema : Schema := [(.out, nfParam 0), (.inp, .set (nfParam 0))]

/-- `⟦member⟧ = { (v, V) | V a set value, v ∈ V }` (§3.4). -/
def memberInterp (tup : List Term) : Prop := ∃ v vs, tup = [v, .setv vs] ∧ v ∈ vs

/-- The completions of `member` at the input `V`: the elements of `V`, each as
a one-tuple, in the order of the set value. -/
def memberCompletions : List Term → List (List Term)
  | [.setv vs] => vs.map (fun v => [v])
  | _ => []

/-- The instances of `−⋄α × +set(⋄α)` are `−τ × +set(τ)` with `τ`
name-free: the signatures of `member` in v0.8, restricted to name-free `τ`. -/
theorem member_instance {D : Decls} {sig : List (IO × Ty)} :
    IsInstance D memberSchema sig ↔
      ∃ τ, τ.NameFree D ∧ sig = [(.out, τ), (.inp, .set τ)] := by
  constructor
  · rintro ⟨s, hs, rfl⟩
    exact ⟨s ⟨0, true⟩, hs _ rfl, rfl⟩
  · rintro ⟨τ, hτ, rfl⟩
    exact ⟨inst0 τ, inst0_ok hτ, by simp [memberSchema, Schema.inst, inst0]⟩

theorem memberCompletions_mem {vin wout : List Term} :
    wout ∈ memberCompletions vin ↔ ∃ v vs, vin = [.setv vs] ∧ v ∈ vs ∧ wout = [v] := by
  unfold memberCompletions
  split
  · rename_i vs
    constructor
    · intro h
      obtain ⟨v, hv, rfl⟩ := List.mem_map.mp h
      exact ⟨v, vs, rfl, hv, rfl⟩
    · rintro ⟨v, vs', e, hv, rfl⟩
      cases e
      exact List.mem_map.mpr ⟨v, hv, rfl⟩
  · rename_i hne
    constructor
    · intro h
      cases h
    · rintro ⟨v, vs, rfl, _, _⟩
      exact absurd rfl (hne vs)

/-- **`member` is a built-in of the schema**: in a program whose table lists
`member` with `memberSchema`, `memberInterp` and `memberCompletions`, it
satisfies (B1)–(B4) and its completions are listed in canonical order. -/
theorem member_ok {P : Program} {b : Sym} (hi : P.interp b = memberInterp)
    (hc : P.completions b = memberCompletions) : BuiltinOk P b memberSchema where
  nameFree := nameFree_of_plain (by decide)
  complete := by
    intro vin wout
    rw [hc, memberCompletions_mem]
    constructor
    · rintro ⟨v, vs, rfl, hv, rfl⟩
      exact ⟨[v, .setv vs], by rw [hi]; exact ⟨v, vs, rfl, hv⟩, rfl, rfl, rfl⟩
    · rintro ⟨tup, ht, _, hin, hout⟩
      rw [hi] at ht
      obtain ⟨v, vs, rfl, hv⟩ := ht
      exact ⟨v, vs, hin.symm, hv, hout.symm⟩
  sorted := by
    intro vin hv
    rw [hc]
    unfold memberCompletions
    split
    · rename_i vs
      have hcan : P.canonical vs := by
        cases hv (.setv vs) (List.mem_singleton.mpr rfl) with
        | setv h _ => exact h
      exact List.pairwise_map.mpr (hcan.imp (fun h => List.Lex.rel h))
    · exact List.Pairwise.nil
  typed := by
    intro sig hsig Δ vin wout hv hw
    obtain ⟨τ, _, rfl⟩ := member_instance.mp hsig
    rw [hc, memberCompletions_mem] at hw
    obtain ⟨v, vs, rfl, hmem, rfl⟩ := hw
    have hv' : TyL P.D Δ Ctx.empty [.setv vs] [.set τ] := hv
    cases hv' with
    | cons hV _ =>
      cases hV with
      | set hvs _ => exact .cons (hvs v hmem) .nil

end StreamLog
