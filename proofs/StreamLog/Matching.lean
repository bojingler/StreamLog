/-
StreamLog v0.13.14, §3.6: **the instances of a clause body that hold, found by values**.

An eligible predicate is flat: when a goal of a clause is reached from the left, what it needs is known. So a body can be solved with values
only: an environment (`Env`) gives each variable that is known its value, a call is matched with the rows that are there, and no unifier is needed.

`matchT` matches a term with a value, `atomsF` an atom with everything that holds of its predicate. Each has a theorem for both directions: what it
finds holds (`_sound`), and nothing that holds is missing (`_complete`).
-/
import StreamLog.Values
import StreamLog.Evaluation13
import StreamLog.Theorem5Levels

namespace StreamLog

/-- The values of the variables that are known. -/
abbrev Env := List (Var × Term)

/-- The substitution of an environment. -/
def Env.sub (e : Env) : Subst := fun x => e.lookup x

/-- `σ` gives every known variable its value. -/
def Agrees (e : Env) (σ : Subst) : Prop := ∀ x v, e.lookup x = some v → σ.app x = v

/-- `e'` knows what `e` knows. -/
def Env.Ext (e e' : Env) : Prop := ∀ x v, e.lookup x = some v → e'.lookup x = some v

theorem Env.Ext.refl (e : Env) : e.Ext e := fun _ _ h => h

theorem Env.Ext.trans {e e' e'' : Env} (h : e.Ext e') (h' : e'.Ext e'') : e.Ext e'' :=
  fun x v hx => h' x v (h x v hx)

theorem Agrees.of_ext {e e' : Env} {σ : Subst} (h : Agrees e' σ) (hx : e.Ext e') : Agrees e σ :=
  fun x v hv => h x v (hx x v hv)

theorem Agrees.sub (e : Env) : Agrees e e.sub := fun x v h => by
  show (e.lookup x).getD _ = v
  rw [h]; rfl

/-! ### Terms with known variables -/

/-- Whether the environment knows all variables of the list. -/
def Env.knows (e : Env) (xs : List Var) : Bool := xs.all (fun x => (e.lookup x).isSome)

/-- The value of a term, if all its variables are known. -/
def valT (e : Env) (t : Term) : Option Term := if e.knows t.vars then some (t.subst e.sub) else none

/-- The values of terms. -/
def valL (e : Env) (ts : List Term) : Option (List Term) :=
  if e.knows (Term.varsL ts) then some (Term.substL e.sub ts) else none

theorem Agrees.app {e : Env} {σ : Subst} (h : Agrees e σ) {xs : List Var} (hk : e.knows xs = true) {x : Var} (hx : x ∈ xs) :
    e.sub.app x = σ.app x := by
  have := List.all_eq_true.mp hk x hx
  obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp this
  rw [h x v hv]
  exact Agrees.sub e x v hv

theorem valT_eq {e : Env} {σ : Subst} {t v : Term} (h : Agrees e σ) (hv : valT e t = some v) : t.subst σ = v := by
  unfold valT at hv
  split at hv
  · rename_i hk
    cases hv
    exact (Term.subst_congr t (fun x hx => h.app hk hx)).symm
  · cases hv

theorem valL_eq {e : Env} {σ : Subst} {ts vs : List Term} (h : Agrees e σ) (hv : valL e ts = some vs) :
    Term.substL σ ts = vs := by
  unfold valL at hv
  split at hv
  · rename_i hk
    cases hv
    exact (Term.substL_congr ts (fun x hx => h.app hk hx)).symm
  · cases hv

/-! ### Matching -/

mutual

/-- Matches a term with a value: the environment with what is known then. -/
def matchT : Term → Term → Env → Option Env
  | .var x, v, e =>
    match e.lookup x with
    | some w => if w = v then some e else none
    | none => some ((x, v) :: e)
  | .con g ts, v, e =>
    match v with
    | .con g' vs => if g = g' then matchL ts vs e else none
    | _ => none
  | .const a, v, e => if Term.const a = v then some e else none
  | .name n, v, e => if Term.name n = v then some e else none
  | .setv us, v, e => if Term.setv us = v then some e else none

def matchL : List Term → List Term → Env → Option Env
  | [], [], e => some e
  | t :: ts, v :: vs, e => (matchT t v e).bind (matchL ts vs)
  | _, _, _ => none

end

theorem lookup_cons_ne {x y : Var} {v : Term} {e : Env} (h : e.lookup x = none) {w : Term}
    (hy : e.lookup y = some w) : List.lookup y ((x, v) :: e) = some w := by
  rw [List.lookup_cons]
  have : y ≠ x := fun e' => by rw [e', h] at hy; cases hy
  have : (y == x) = false := by simpa using this
  rw [this]; exact hy

mutual

theorem matchT_sound : ∀ (t v : Term) (e e' : Env), matchT t v e = some e' →
    e.Ext e' ∧ ∀ σ, Agrees e' σ → t.subst σ = v
  | .var x, v, e, e', h => by
    unfold matchT at h
    split at h
    · rename_i w hw
      split at h
      · rename_i hwv; cases h; subst hwv; exact ⟨.refl _, fun σ hσ => hσ x w hw⟩
      · cases h
    · rename_i hw
      cases h
      refine ⟨fun y w hy => lookup_cons_ne hw hy, fun σ hσ => hσ x v ?_⟩
      simp [List.lookup_cons]
  | .con g ts, v, e, e', h => by
    unfold matchT at h
    split at h
    · rename_i g' vs
      split at h
      · rename_i hg
        subst hg
        obtain ⟨h₁, h₂⟩ := matchL_sound ts vs e e' h
        exact ⟨h₁, fun σ hσ => by rw [Term.subst, h₂ σ hσ]⟩
      · cases h
    · cases h
  | .const a, v, e, e', h => by
    unfold matchT at h
    split at h
    · rename_i hv; cases h; exact ⟨.refl _, fun σ _ => by rw [← hv]; rfl⟩
    · cases h
  | .name n, v, e, e', h => by
    unfold matchT at h
    split at h
    · rename_i hv; cases h; exact ⟨.refl _, fun σ _ => by rw [← hv]; rfl⟩
    · cases h
  | .setv us, v, e, e', h => by
    unfold matchT at h
    split at h
    · rename_i hv; cases h; exact ⟨.refl _, fun σ _ => by rw [← hv]; rfl⟩
    · cases h

theorem matchL_sound : ∀ (ts vs : List Term) (e e' : Env), matchL ts vs e = some e' →
    e.Ext e' ∧ ∀ σ, Agrees e' σ → Term.substL σ ts = vs
  | [], [], e, e', h => by unfold matchL at h; cases h; exact ⟨.refl _, fun _ _ => rfl⟩
  | [], _ :: _, _, _, h => by unfold matchL at h; cases h
  | _ :: _, [], _, _, h => by unfold matchL at h; cases h
  | t :: ts, v :: vs, e, e', h => by
    unfold matchL at h
    obtain ⟨e₁, h₁, h₂⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨hx, ht⟩ := matchT_sound t v e e₁ h₁
    obtain ⟨hx', hts⟩ := matchL_sound ts vs e₁ e' h₂
    exact ⟨hx.trans hx', fun σ hσ => by rw [Term.substL, ht σ (hσ.of_ext hx'), hts σ hσ]⟩

end

mutual

theorem matchT_complete {σ : Subst} : ∀ (t v : Term) (e : Env), Agrees e σ → t.subst σ = v →
    ∃ e', matchT t v e = some e' ∧ Agrees e' σ
  | .var x, v, e, ha, h => by
    have h' : σ.app x = v := h
    unfold matchT
    split
    · rename_i w hw
      have : w = v := (ha x w hw).symm.trans h'
      exact ⟨e, by rw [ite_eq_left this], ha⟩
    · refine ⟨_, rfl, fun y w hy => ?_⟩
      rw [List.lookup_cons] at hy
      by_cases hyx : y = x
      · subst hyx; simp at hy; rw [← hy]; exact h'
      · have : (y == x) = false := by simpa using hyx
        rw [this] at hy; exact ha y w hy
  | .con g ts, v, e, ha, h => by
    rw [Term.subst] at h
    subst h
    obtain ⟨e', h₁, h₂⟩ := matchL_complete ts _ e ha rfl
    exact ⟨e', by unfold matchT; simpa using h₁, h₂⟩
  | .const a, v, e, ha, h => ⟨e, by unfold matchT; rw [ite_eq_left]; exact h, ha⟩
  | .name n, v, e, ha, h => ⟨e, by unfold matchT; rw [ite_eq_left]; exact h, ha⟩
  | .setv us, v, e, ha, h => ⟨e, by unfold matchT; rw [ite_eq_left]; exact h, ha⟩

theorem matchL_complete {σ : Subst} : ∀ (ts vs : List Term) (e : Env), Agrees e σ → Term.substL σ ts = vs →
    ∃ e', matchL ts vs e = some e' ∧ Agrees e' σ
  | [], vs, e, ha, h => by
    have : vs = [] := h.symm
    subst this; exact ⟨e, by unfold matchL; rfl, ha⟩
  | t :: ts, vs, e, ha, h => by
    rw [Term.substL] at h
    subst h
    obtain ⟨e₁, h₁, ha₁⟩ := matchT_complete t _ e ha rfl
    obtain ⟨e₂, h₂, ha₂⟩ := matchL_complete ts _ e₁ ha₁ rfl
    exact ⟨e₂, by unfold matchL; rw [h₁]; exact h₂, ha₂⟩

end

end StreamLog
