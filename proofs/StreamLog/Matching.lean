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
import StreamLog.Gather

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
  | .setv us, v, e =>
    match v with
    | .setv vs => matchL us vs e
    | _ => none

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
      simp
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
    · rename_i vs
      obtain ⟨h₁, h₂⟩ := matchL_sound us vs e e' h
      exact ⟨h₁, fun σ hσ => by rw [Term.subst, h₂ σ hσ]⟩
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
  | .setv us, v, e, ha, h => by
    rw [Term.subst] at h
    subst h
    obtain ⟨e', h₁, h₂⟩ := matchL_complete us _ e ha rfl
    exact ⟨e', by unfold matchT; exact h₁, h₂⟩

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

/-! ### All results of a list, or none -/

/-- The results of `f` for every element, if `f` can decide each. -/
def allOf {α β : Type} (f : α → Option (List β)) : List α → Option (List β)
  | [] => some []
  | a :: l =>
    match f a, allOf f l with
    | some bs, some cs => some (bs ++ cs)
    | _, _ => none

theorem allOf_mem {α β : Type} {f : α → Option (List β)} : ∀ {l : List α} {r : List β}, allOf f l = some r →
    (∀ b, b ∈ r ↔ ∃ a bs, a ∈ l ∧ f a = some bs ∧ b ∈ bs) ∧ ∀ a, a ∈ l → ∃ bs, f a = some bs
  | [], r, h => by cases h; simp
  | a :: l, r, h => by
    unfold allOf at h
    split at h
    · rename_i bs cs h₁ h₂
      cases h
      obtain ⟨ih₁, ih₂⟩ := allOf_mem h₂
      constructor
      · intro b
        rw [List.mem_append, ih₁ b]
        constructor
        · rintro (hb | ⟨a', bs', ha', hf, hb⟩)
          · exact ⟨a, bs, List.mem_cons_self, h₁, hb⟩
          · exact ⟨a', bs', List.mem_cons_of_mem _ ha', hf, hb⟩
        · rintro ⟨a', bs', ha', hf, hb⟩
          rcases List.mem_cons.mp ha' with rfl | ha'
          · rw [h₁] at hf; cases hf; exact .inl hb
          · exact .inr ⟨a', bs', ha', hf, hb⟩
      · intro a' ha'
        rcases List.mem_cons.mp ha' with rfl | ha'
        · exact ⟨bs, h₁⟩
        · exact ih₂ a' ha'
    · cases h

/-! ### Atoms -/

/-- The environments in which the atom `q(ū)` holds: for a declared predicate by the rows that are there, for a built-in by its completions,
if its inputs are known. -/
def atomsF (P : Program) (rows : Sym → List (List Term)) (q : PredSym) (ū : List Term) (e : Env) : Option (List Env) :=
  match q with
  | .user r => some ((rows r.sym).filterMap (fun vs => matchL ū vs e))
  | .builtin b =>
    match P.D.builtinSig b with
    | some sch =>
      if ū.length = sch.length then
        (valL e (pick .inp sch.modes ū)).map (fun vin =>
          (P.completions b vin).filterMap (fun wout => matchL (pick .out sch.modes ū) wout e))
      else none
    | none => none

theorem substL_pick (σ : Subst) (m : IO) (ms : List IO) (ū : List Term) :
    Term.substL σ (pick m ms ū) = pick m ms (Term.substL σ ū) := by
  rw [Term.substL_eq_map, Term.substL_eq_map, pick_map]

/-- A tuple is in `⟦b⟧` iff its outputs complete its inputs. -/
theorem interp_iff_completes {P : Program} {b : Sym} {sch : Schema} {vs : List Term} (hl : vs.length = sch.length) :
    P.Completes b sch (pick .inp sch.modes vs) (pick .out sch.modes vs) ↔ P.interp b vs := by
  constructor
  · rintro ⟨tup, hi, hl', h₁, h₂⟩
    have hm : sch.modes.length = sch.length := List.length_map _
    rwa [pick_inj sch.modes tup vs (by omega) (by omega) h₁ h₂] at hi
  · exact fun h => ⟨vs, h, hl, rfl, rfl⟩

section Atoms

variable {P : Program} {rows : Sym → List (List Term)} {M : Interp} {q : PredSym} {ū : List Term} {e : Env}
  {es : List Env}

theorem atomsF_sound (hB : BuiltinsOk P) (hM : ∀ r vs, vs ∈ rows r.sym → M r vs) (h : atomsF P rows q ū e = some es)
    {e' : Env} (he : e' ∈ es) : e.Ext e' ∧ ∀ σ, Agrees e' σ → P.AtomIn M q (Term.substL σ ū) := by
  cases q with
  | user r =>
    cases h
    obtain ⟨vs, hvs, hm⟩ := List.mem_filterMap.mp he
    obtain ⟨h₁, h₂⟩ := matchL_sound _ _ _ _ hm
    exact ⟨h₁, fun σ hσ => by rw [h₂ σ hσ]; exact hM r vs hvs⟩
  | builtin b =>
    unfold atomsF at h
    dsimp only at h
    split at h
    · rename_i sch hsch
      split at h
      · rename_i hl
        obtain ⟨vin, hvin, rfl⟩ := of_map h
        obtain ⟨wout, hw, hm⟩ := List.mem_filterMap.mp he
        obtain ⟨h₁, h₂⟩ := matchL_sound _ _ _ _ hm
        refine ⟨h₁, fun σ hσ => ?_⟩
        have hin := valL_eq (hσ.of_ext h₁) hvin
        have hout := h₂ σ hσ
        rw [substL_pick] at hin hout
        have hc := ((hB b sch hsch).complete vin wout).mp hw
        rw [← hin, ← hout] at hc
        exact (interp_iff_completes (by rw [Term.length_substL]; exact hl)).mp hc
      · cases h
    · cases h

theorem atomsF_complete (hB : BuiltinsOk P) (hM : ∀ r vs, M r vs → vs ∈ rows r.sym) (h : atomsF P rows q ū e = some es)
    {σ : Subst} (ha : Agrees e σ) (hq : P.AtomIn M q (Term.substL σ ū)) : ∃ e', e' ∈ es ∧ Agrees e' σ := by
  cases q with
  | user r =>
    cases h
    obtain ⟨e', h₁, h₂⟩ := matchL_complete ū _ e ha rfl
    exact ⟨e', List.mem_filterMap.mpr ⟨_, hM r _ hq, h₁⟩, h₂⟩
  | builtin b =>
    unfold atomsF at h
    dsimp only at h
    split at h
    · rename_i sch hsch
      split at h
      · rename_i hl
        obtain ⟨vin, hvin, rfl⟩ := of_map h
        have hc := (interp_iff_completes (P := P) (b := b) (sch := sch)
          (by rw [Term.length_substL]; exact hl)).mpr hq
        have hin := valL_eq ha hvin
        rw [substL_pick] at hin
        rw [hin] at hc
        have hw := ((hB b sch hsch).complete _ _).mpr hc
        obtain ⟨e', h₁, h₂⟩ := matchL_complete (pick .out sch.modes ū) _ e ha (substL_pick _ _ _ _)
        exact ⟨e', List.mem_filterMap.mpr ⟨_, hw, h₁⟩, h₂⟩
      · cases h
    · cases h

end Atoms

end StreamLog
