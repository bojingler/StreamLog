/-
StreamLog v0.13.14, §1.7: **substitution in a renamed process**.

Where a rule puts terms into a process (R-EXISTS, R-UNIFY, a receive, a wait, a query that ends), the same rule puts renamed terms into the
renamed process. `Proc.subst_ren` says that the results are renamings of each other, if the new renaming of the variables is the old one
on the binders that are left; `Proc.csubst_ren` says it of the capabilities that a receive brings.
-/
import StreamLog.Iso13

namespace StreamLog

/-! ### A renaming matters only on what occurs -/

mutual
theorem Term.ren_congr₂ {ρ ρ' ν ν' : Ren} : ∀ t : Term, (∀ x, x ∈ t.vars → ρ.f x = ρ'.f x) → (∀ n, n ∈ t.names → ν.f n = ν'.f n) →
    t.ren ρ ν = t.ren ρ' ν'
  | .var x, h, _ => congrArg Term.var (h x (List.mem_cons.mpr (.inl rfl)))
  | .const _, _, _ => rfl
  | .con _ args, h, h' => by simp only [Term.ren]; rw [Term.renL_congr₂ args h h']
  | .name n, _, h' => congrArg Term.name (h' n (List.mem_cons.mpr (.inl rfl)))
  | .setv vs, h, h' => by simp only [Term.ren]; rw [Term.renL_congr₂ vs h h']
theorem Term.renL_congr₂ {ρ ρ' ν ν' : Ren} : ∀ ts : List Term, (∀ x, x ∈ Term.varsL ts → ρ.f x = ρ'.f x) →
    (∀ n, n ∈ Term.namesL ts → ν.f n = ν'.f n) → Term.renL ρ ν ts = Term.renL ρ' ν' ts
  | [], _, _ => rfl
  | t :: ts, h, h' => by
    simp only [Term.renL]
    rw [Term.ren_congr₂ t (fun x hx => h x (List.mem_append_left _ hx)) (fun n hn => h' n (List.mem_append_left _ hn)),
      Term.renL_congr₂ ts (fun x hx => h x (List.mem_append_right _ hx)) (fun n hn => h' n (List.mem_append_right _ hn))]
end

/-! ### Substitution -/

section Subst

variable {ρ ρ' ν : Ren}

mutual
/-- If `σ'` does after `ρ` what `ρ'` does after `σ`, then so do they on terms. -/
theorem Term.subst_ren₂ {σ σ' : Subst} : ∀ t : Term, (∀ x, x ∈ t.vars → σ'.app (ρ.f x) = (σ.app x).ren ρ' ν) →
    (t.ren ρ ν).subst σ' = (t.subst σ).ren ρ' ν
  | .var x, h => h x (List.mem_cons.mpr (.inl rfl))
  | .const _, _ => rfl
  | .con _ args, h => by simp only [Term.ren, Term.subst]; rw [Term.substL_ren₂ args h]
  | .name _, _ => rfl
  | .setv vs, h => by simp only [Term.ren, Term.subst]; rw [Term.substL_ren₂ vs h]
theorem Term.substL_ren₂ {σ σ' : Subst} : ∀ ts : List Term, (∀ x, x ∈ Term.varsL ts → σ'.app (ρ.f x) = (σ.app x).ren ρ' ν) →
    Term.substL σ' (Term.renL ρ ν ts) = Term.renL ρ' ν (Term.substL σ ts)
  | [], _ => rfl
  | t :: ts, h => by
    simp only [Term.renL, Term.substL]
    rw [Term.subst_ren₂ t (fun x hx => h x (List.mem_append_left _ hx)), Term.substL_ren₂ ts (fun x hx => h x (List.mem_append_right _ hx))]
end

theorem Term.substL_map_ren₂ {σ σ' : Subst} (ts : List Term) (h : ∀ x, x ∈ Term.varsL ts → σ'.app (ρ.f x) = (σ.app x).ren ρ' ν) :
    Term.substL σ' (ts.map (Term.ren ρ ν)) = (Term.substL σ ts).map (Term.ren ρ' ν) := by
  rw [← Term.renL_eq_map, ← Term.renL_eq_map]; exact Term.substL_ren₂ ts h

theorem Subst.erase_ren₂ {σ σ' : Subst} {x y : Var} (hx : ρ'.f x = ρ.f x) (h : y ≠ x → σ'.app (ρ.f y) = (σ.app y).ren ρ' ν) :
    (σ'.erase (ρ.f x)).app (ρ.f y) = ((σ.erase x).app y).ren ρ' ν := by
  by_cases hy : y = x
  · subst hy
    show ((σ'.erase (ρ.f y)) (ρ.f y)).getD (.var (ρ.f y)) = (((σ.erase y) y).getD (.var y)).ren ρ' ν
    simp [Subst.erase, Term.ren, hx]
  · have e₁ : σ'.erase (ρ.f x) (ρ.f y) = σ' (ρ.f y) := by
      have hne : ¬ ρ.f y = ρ.f x := fun e => hy (ρ.f_inj e)
      simp [Subst.erase, hne]
    have e₂ : σ.erase x y = σ y := by simp [Subst.erase, hy]
    show (σ'.erase (ρ.f x) (ρ.f y)).getD (.var (ρ.f y)) = ((σ.erase x y).getD (.var y)).ren ρ' ν
    rw [e₁, e₂]; exact h hy

/-- The promise variable in a capability position. -/
def Cap.pvs : Cap → List Var
  | .fut _ => []
  | .pvar y => [y]

def Actual.pvs : Actual → List Var
  | .tm _ => []
  | .cap w => w.pvs

/-- The promise variables of an action, of a process: those in capability positions. -/
def Action.pvs : Action → List Var
  | .bind w _ => w.pvs
  | .call _ es | .spawn _ es => es.flatMap Actual.pvs
  | .sendc _ _ ws => ws.flatMap Cap.pvs
  | .group w _ es => w.pvs ++ es.flatMap Actual.pvs
  | _ => []

def Proc.pvs : Proc → List Var
  | .nil => []
  | .act a P => a.pvs ++ P.pvs
  | .ite _ _ P Q | .par P Q | .on _ _ _ P Q => P.pvs ++ Q.pvs
  | .newc _ _ _ P | .newf _ _ P | .ex _ _ P | .recvc _ _ _ P | .newce _ _ _ _ _ P => P.pvs

theorem Cap.ren_on {w : Cap} (h : ∀ y, y ∈ w.pvs → ρ'.f y = ρ.f y) : w.ren ρ ν = w.ren ρ' ν := by
  cases w with
  | fut φ => rfl
  | pvar y => exact congrArg Cap.pvar (h y (List.mem_cons.mpr (.inl rfl))).symm

theorem Cap.map_ren_on {ws : List Cap} (h : ∀ y, y ∈ ws.flatMap Cap.pvs → ρ'.f y = ρ.f y) :
    ws.map (Cap.ren ρ ν) = ws.map (Cap.ren ρ' ν) :=
  List.map_congr_left (fun w hw => Cap.ren_on (fun y hy => h y (List.mem_flatMap.mpr ⟨w, hw, hy⟩)))

theorem Actual.subst_ren₂ {σ σ' : Subst} {e : Actual} (hp : ∀ y, y ∈ e.pvs → ρ'.f y = ρ.f y)
    (h : ∀ x, x ∈ e.vars → σ'.app (ρ.f x) = (σ.app x).ren ρ' ν) : (e.ren ρ ν).subst σ' = (e.subst σ).ren ρ' ν := by
  cases e with
  | tm t => exact congrArg Actual.tm (Term.subst_ren₂ t h)
  | cap w => exact congrArg Actual.cap (Cap.ren_on hp)

theorem Actual.mem_varsL {x : Var} {e : Actual} : ∀ {es : List Actual}, e ∈ es → x ∈ e.vars → x ∈ Actual.varsL es
  | _ :: _, he, hx => by
    rcases List.mem_cons.mp he with rfl | he
    · exact List.mem_append_left _ hx
    · exact List.mem_append_right _ (Actual.mem_varsL he hx)

theorem Actual.map_subst_ren₂ {σ σ' : Subst} {es : List Actual} (hp : ∀ y, y ∈ es.flatMap Actual.pvs → ρ'.f y = ρ.f y)
    (h : ∀ x, x ∈ Actual.varsL es → σ'.app (ρ.f x) = (σ.app x).ren ρ' ν) :
    (es.map (Actual.ren ρ ν)).map (Actual.subst σ') = (es.map (Actual.subst σ)).map (Actual.ren ρ' ν) := by
  rw [List.map_map, List.map_map]
  exact List.map_congr_left (fun e he => Actual.subst_ren₂ (fun y hy => hp y (List.mem_flatMap.mpr ⟨e, he, hy⟩))
    (fun x hx => h x (Actual.mem_varsL he hx)))

theorem Action.subst_ren₂ {σ σ' : Subst} {a : Action} (hb : ∀ x, a.bv = some x → ρ'.f x = ρ.f x)
    (hp : ∀ y, y ∈ a.pvs → ρ'.f y = ρ.f y) (h : ∀ x, x ∈ a.vars → a.bv ≠ some x → σ'.app (ρ.f x) = (σ.app x).ren ρ' ν)
    (hk : ∀ x, a.bv = some x → ∀ k : Term, (∃ y, a = .recv k y ∨ a = .wait k y) → x ∈ k.vars → σ'.app (ρ.f x) = (σ.app x).ren ρ' ν) :
    (a.ren ρ ν).subst σ' = (a.subst σ).ren ρ' ν := by
  have ht : ∀ t : Term, (∀ x, x ∈ t.vars → x ∈ a.vars) → a.bv = none → (t.ren ρ ν).subst σ' = (t.subst σ).ren ρ' ν := fun t hs e =>
    Term.subst_ren₂ t (fun x hx => h x (hs x hx) (by rw [e]; simp))
  have hl : ∀ ts : List Term, (∀ x, x ∈ Term.varsL ts → x ∈ a.vars) → a.bv = none →
      Term.substL σ' (ts.map (Term.ren ρ ν)) = (Term.substL σ ts).map (Term.ren ρ' ν) := fun ts hs e =>
    Term.substL_map_ren₂ (σ := σ) (σ' := σ') ts (fun x hx => h x (hs x hx) (by rw [e]; simp))
  have hc : ∀ (k : Term) (x : Var), (a = .recv k x ∨ a = .wait k x) → (k.ren ρ ν).subst σ' = (k.subst σ).ren ρ' ν := fun k x e =>
    Term.subst_ren₂ k (fun y hy => by
      by_cases hyx : a.bv = some y
      · exact hk y hyx k ⟨x, e⟩ hy
      · exact h y (by rcases e with e | e <;> rw [e] <;> exact List.mem_cons_of_mem _ hy) hyx)
  cases a with
  | send k t => simp only [Action.ren, Action.subst]; rw [ht k (fun x hx => by simp [Action.vars, hx]) rfl, ht t (fun x hx => by simp [Action.vars, hx]) rfl]
  | recv k x => simp only [Action.ren, Action.subst]; rw [hc k x (.inl rfl), hb x rfl]
  | unify k t => simp only [Action.ren, Action.subst]; rw [ht k (fun x hx => by simp [Action.vars, hx]) rfl, ht t (fun x hx => by simp [Action.vars, hx]) rfl]
  | bind w t => simp only [Action.ren, Action.subst]; rw [ht t (fun x hx => by simp [Action.vars, hx]) rfl, Cap.ren_on (ν := ν) hp]
  | wait k x => simp only [Action.ren, Action.subst]; rw [hc k x (.inr rfl), hb x rfl]
  | call q es | spawn q es =>
    simp only [Action.ren, Action.subst]; rw [Actual.map_subst_ren₂ hp (fun x hx => h x hx (by simp [Action.bv]))]
  | once p ū => simp only [Action.ren, Action.subst]; rw [hl ū (fun x hx => by simp [Action.vars, hx]) rfl]
  | all kd d t p ū =>
    simp only [Action.ren, Action.subst]
    rw [ht d (fun x hx => by simp [Action.vars, hx]) rfl, ht t (fun x hx => by simp [Action.vars, hx]) rfl,
      hl ū (fun x hx => by simp [Action.vars, hx]) rfl]
  | sendc k t ws =>
    simp only [Action.ren, Action.subst]
    rw [ht k (fun x hx => by simp [Action.vars, hx]) rfl, ht t (fun x hx => by simp [Action.vars, hx]) rfl, Cap.map_ren_on (ν := ν) hp]
  | group w q es =>
    simp only [Action.ren, Action.subst]
    rw [Cap.ren_on (ν := ν) (fun y hy => hp y (List.mem_append_left _ hy)),
      Actual.map_subst_ren₂ (fun y hy => hp y (List.mem_append_right _ hy)) (fun x hx => h x hx (by simp [Action.bv]))]

theorem Action.bv_ren (a : Action) : (a.ren ρ ν).bv = a.bv.map ρ.f := by cases a <;> rfl

/-- **Substitution in a renamed process**: `σ'` does after `ρ` what `ρ'` does after `σ`, on the variables that occur. -/
theorem Proc.subst_ren₂ : ∀ (P : Proc) {σ σ' : Subst}, (∀ x, x ∈ P.bv → ρ'.f x = ρ.f x) → (∀ y, y ∈ P.pvs → ρ'.f y = ρ.f y) →
    (∀ x, x ∈ P.vars → σ'.app (ρ.f x) = (σ.app x).ren ρ' ν) → (P.ren ρ ν).subst σ' = (P.subst σ).ren ρ' ν
  | .nil, _, _, _, _, _ => rfl
  | .act a P, σ, σ', hb, hp, h => by
    have hba : ∀ x, a.bv = some x → ρ'.f x = ρ.f x := fun x hx => hb x (by simp [Proc.bv, hx])
    have hv : ∀ x, x ∈ P.vars → (σ'.under (a.ren ρ ν)).app (ρ.f x) = ((σ.under a).app x).ren ρ' ν := by
      intro y hy
      unfold Subst.under
      rw [Action.bv_ren]
      cases e : a.bv with
      | none => exact h y (List.mem_append_right _ hy)
      | some x => exact Subst.erase_ren₂ (hba x e) (fun _ => h y (List.mem_append_right _ hy))
    simp only [Proc.ren, Proc.subst]
    rw [Action.subst_ren₂ hba (fun y hy => hp y (List.mem_append_left _ hy)) (fun x hx _ => h x (List.mem_append_left _ hx))
        (fun x _ k hk hx => h x (List.mem_append_left _ (by
          obtain ⟨y, e | e⟩ := hk <;> rw [e] <;> exact List.mem_cons_of_mem _ hx))),
      Proc.subst_ren₂ P (fun x hx => hb x (by simp [Proc.bv, hx])) (fun y hy => hp y (List.mem_append_right _ hy)) hv]
  | .ite p ū P Q, σ, σ', hb, hp, h => by
    simp only [Proc.ren, Proc.subst]
    rw [Term.substL_map_ren₂ ū (fun x hx => h x (by simp [Proc.vars, hx])),
      Proc.subst_ren₂ P (fun x hx => hb x (List.mem_append_left _ hx)) (fun y hy => hp y (List.mem_append_left _ hy))
        (fun x hx => h x (by simp [Proc.vars, hx])),
      Proc.subst_ren₂ Q (fun x hx => hb x (List.mem_append_right _ hx)) (fun y hy => hp y (List.mem_append_right _ hy))
        (fun x hx => h x (by simp [Proc.vars, hx]))]
  | .par P Q, σ, σ', hb, hp, h => by
    simp only [Proc.ren, Proc.subst]
    rw [Proc.subst_ren₂ P (fun x hx => hb x (List.mem_append_left _ hx)) (fun y hy => hp y (List.mem_append_left _ hy))
        (fun x hx => h x (by simp [Proc.vars, hx])),
      Proc.subst_ren₂ Q (fun x hx => hb x (List.mem_append_right _ hx)) (fun y hy => hp y (List.mem_append_right _ hy))
        (fun x hx => h x (by simp [Proc.vars, hx]))]
  | .newc c τ κ P, σ, σ', hb, hp, h => by simp only [Proc.ren, Proc.subst]; rw [Proc.subst_ren₂ P hb hp h]
  | .newf φ τ P, σ, σ', hb, hp, h => by simp only [Proc.ren, Proc.subst]; rw [Proc.subst_ren₂ P hb hp h]
  | .newce c cp cm τ κ P, σ, σ', hb, hp, h => by simp only [Proc.ren, Proc.subst]; rw [Proc.subst_ren₂ P hb hp h]
  | .ex x τ P, σ, σ', hb, hp, h => by
    have hx := hb x (List.mem_cons.mpr (.inl rfl))
    simp only [Proc.ren, Proc.subst]
    rw [Proc.subst_ren₂ P (fun y hy => hb y (List.mem_cons_of_mem _ hy)) hp
      (fun y hy => Subst.erase_ren₂ hx (fun _ => h y (List.mem_cons_of_mem _ hy))), hx]
  | .recvc k x ys P, σ, σ', hb, hp, h => by
    have hx := hb x (List.mem_cons.mpr (.inl rfl))
    have hys : ys.map ρ.f = ys.map ρ'.f :=
      List.map_congr_left (fun y hy => (hb y (List.mem_cons_of_mem _ (List.mem_append_left _ hy))).symm)
    simp only [Proc.ren, Proc.subst]
    rw [Term.subst_ren₂ k (fun x hx => h x (by simp [Proc.vars, hx])), hys,
      Proc.subst_ren₂ P (fun y hy => hb y (List.mem_cons_of_mem _ (List.mem_append_right _ hy))) hp
        (fun y hy => Subst.erase_ren₂ hx (fun _ => h y (by simp [Proc.vars, hy]))), hx]
  | .on k x ys P Q, σ, σ', hb, hp, h => by
    have hx := hb x (List.mem_cons.mpr (.inl rfl))
    have hys : ys.map ρ.f = ys.map ρ'.f :=
      List.map_congr_left (fun y hy => (hb y (List.mem_cons_of_mem _ (List.mem_append_left _ hy))).symm)
    simp only [Proc.ren, Proc.subst]
    rw [Term.subst_ren₂ k (fun x hx => h x (by simp [Proc.vars, hx])), hys,
      Proc.subst_ren₂ P (fun y hy => hb y (List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_append_left _ hy))))
        (fun y hy => hp y (List.mem_append_left _ hy)) (fun y hy => Subst.erase_ren₂ hx (fun _ => h y (by simp [Proc.vars, hy]))),
      Proc.subst_ren₂ Q (fun y hy => hb y (List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_append_right _ hy))))
        (fun y hy => hp y (List.mem_append_right _ hy)) (fun y hy => h y (by simp [Proc.vars, hy])), hx]

/-! ### Capabilities -/

theorem Cap.csubst_ren₂ {κ κ' : CapSubst} (h : ∀ y, κ' (ρ.f y) = (κ y).map (Cap.ren ρ ν)) (w : Cap) :
    (w.ren ρ ν).csubst κ' = (w.csubst κ).ren ρ ν := by
  cases w with
  | fut φ => rfl
  | pvar y =>
    show (κ' (ρ.f y)).getD (.pvar (ρ.f y)) = ((κ y).getD (.pvar y)).ren ρ ν
    rw [h y]; cases κ y <;> rfl

theorem Actual.csubst_ren₂ {κ κ' : CapSubst} (h : ∀ y, κ' (ρ.f y) = (κ y).map (Cap.ren ρ ν)) (e : Actual) :
    (e.ren ρ ν).csubst κ' = (e.csubst κ).ren ρ ν := by
  cases e with
  | tm t => rfl
  | cap w => exact congrArg Actual.cap (Cap.csubst_ren₂ h w)

theorem Action.csubst_ren₂ {κ κ' : CapSubst} (h : ∀ y, κ' (ρ.f y) = (κ y).map (Cap.ren ρ ν)) (a : Action) :
    (a.ren ρ ν).csubst κ' = (a.csubst κ).ren ρ ν := by
  have hc := Cap.csubst_ren₂ h
  have hl : ∀ ws : List Cap, (ws.map (Cap.ren ρ ν)).map (Cap.csubst κ') = (ws.map (Cap.csubst κ)).map (Cap.ren ρ ν) := fun ws => by
    rw [List.map_map, List.map_map]; exact List.map_congr_left (fun w _ => hc w)
  have ha : ∀ es : List Actual, (es.map (Actual.ren ρ ν)).map (Actual.csubst κ') = (es.map (Actual.csubst κ)).map (Actual.ren ρ ν) :=
    fun es => by rw [List.map_map, List.map_map]; exact List.map_congr_left (fun e _ => Actual.csubst_ren₂ h e)
  cases a <;> simp only [Action.ren, Action.csubst, hc, hl, ha]

theorem CapSubst.eraseL_ren₂ {κ κ' : CapSubst} (h : ∀ y, κ' (ρ.f y) = (κ y).map (Cap.ren ρ ν)) (ys : List Var) :
    ∀ y, (κ'.eraseL (ys.map ρ.f)) (ρ.f y) = ((κ.eraseL ys) y).map (Cap.ren ρ ν) := by
  intro y
  unfold CapSubst.eraseL
  have : ρ.f y ∈ ys.map ρ.f ↔ y ∈ ys := by rw [ρ.mem_map_iff, ρ.gf]
  by_cases hy : y ∈ ys
  · rw [ite_eq_left (this.mpr hy), ite_eq_left hy]; rfl
  · rw [ite_eq_right (fun hn => hy (this.mp hn)), ite_eq_right hy]; exact h y

/-- **The capabilities of a receive in a renamed process.** -/
theorem Proc.csubst_ren₂ : ∀ (P : Proc) {κ κ' : CapSubst}, (∀ y, κ' (ρ.f y) = (κ y).map (Cap.ren ρ ν)) →
    (P.ren ρ ν).csubst κ' = (P.csubst κ).ren ρ ν
  | .nil, _, _, _ => rfl
  | .act a P, _, _, h => by simp only [Proc.ren, Proc.csubst]; rw [Action.csubst_ren₂ h, Proc.csubst_ren₂ P h]
  | .ite _ _ P Q, _, _, h | .par P Q, _, _, h => by
    simp only [Proc.ren, Proc.csubst]; rw [Proc.csubst_ren₂ P h, Proc.csubst_ren₂ Q h]
  | .newc _ _ _ P, _, _, h | .newf _ _ P, _, _, h | .ex _ _ P, _, _, h | .newce _ _ _ _ _ P, _, _, h => by
    simp only [Proc.ren, Proc.csubst]; rw [Proc.csubst_ren₂ P h]
  | .recvc _ _ ys P, _, _, h => by
    simp only [Proc.ren, Proc.csubst]; rw [Proc.csubst_ren₂ P (CapSubst.eraseL_ren₂ h ys)]
  | .on _ _ ys P Q, _, _, h => by
    simp only [Proc.ren, Proc.csubst]; rw [Proc.csubst_ren₂ P (CapSubst.eraseL_ren₂ h ys), Proc.csubst_ren₂ Q h]

/-! ### Most general unifiers -/

/-- `θ` after the renaming: what it put for `x` it puts, renamed, for `ρ x`. -/
def Subst.ren₂ (ρ ν : Ren) (θ : Subst) : Subst := fun x => (θ (ρ.g x)).map (Term.ren ρ ν)

theorem Subst.app_ren₂ (θ : Subst) (x : Var) : (θ.ren₂ ρ ν).app (ρ.f x) = (θ.app x).ren ρ ν := by
  unfold Subst.app Subst.ren₂
  rw [ρ.gf]
  cases θ x <;> rfl

theorem Term.ren_back (t : Term) : (t.ren ρ ν).ren ρ.inv ν.inv = t := by
  rw [Term.ren_ren, Ren.comp_inv, Ren.comp_inv, Term.ren_id]

theorem Term.ren_forth (t : Term) : (t.ren ρ.inv ν.inv).ren ρ ν = t := Term.ren_back (ρ := ρ.inv) (ν := ν.inv) t

theorem Term.ren_injective {t u : Term} (h : t.ren ρ ν = u.ren ρ ν) : t = u := by
  rw [← Term.ren_back (ρ := ρ) (ν := ν) t, h, Term.ren_back]

/-- A most general unifier, renamed with its problem, is one. -/
theorem IsMgu.ren₂ {θ : Subst} {ts us : List Term} (h : IsMgu θ ts us) :
    IsMgu (θ.ren₂ ρ ν) (ts.map (Term.ren ρ ν)) (us.map (Term.ren ρ ν)) where
  unif := by
    rw [Term.substL_map_ren₂ (ρ' := ρ) ts (fun x _ => Subst.app_ren₂ θ x), Term.substL_map_ren₂ (ρ' := ρ) us (fun x _ => Subst.app_ren₂ θ x),
      h.unif]
  mg := by
    intro σ hσ y
    let τ : Subst := fun x => some ((σ.app (ρ.f x)).ren ρ.inv ν.inv)
    have hτ : ∀ y, τ.app (ρ.inv.f y) = (σ.app y).ren ρ.inv ν.inv := fun y => by
      show (σ.app (ρ.f (ρ.g y))).ren _ _ = _
      rw [ρ.fg]
    have back : ∀ t : Term, t.subst τ = ((t.ren ρ ν).subst σ).ren ρ.inv ν.inv := fun t => by
      have := Term.subst_ren₂ (ρ := ρ.inv) (ρ' := ρ.inv) (ν := ν.inv) (σ := σ) (σ' := τ) (t.ren ρ ν) (fun x _ => hτ x)
      rwa [Term.ren_back] at this
    have backL : ∀ ts : List Term, Term.substL τ ts = (Term.substL σ (ts.map (Term.ren ρ ν))).map (Term.ren ρ.inv ν.inv) := fun ts => by
      rw [Term.substL_eq_map, Term.substL_eq_map, List.map_map, List.map_map]
      exact List.map_congr_left (fun t _ => back t)
    have key := h.mg τ (by rw [backL, backL, hσ]) (ρ.g y)
    rw [back] at key
    have hy : (θ.ren₂ ρ ν).app y = (θ.app (ρ.g y)).ren ρ ν := by
      have := Subst.app_ren₂ (ρ := ρ) (ν := ν) θ (ρ.g y)
      rwa [ρ.fg] at this
    rw [hy]
    have key' : (((θ.app (ρ.g y)).ren ρ ν).subst σ).ren ρ.inv ν.inv = (σ.app y).ren ρ.inv ν.inv := by
      rw [key]; exact hτ y
    exact Term.ren_injective key'
  dom := by
    intro x hx
    have hx' : θ (ρ.g x) ≠ none := by
      intro e; apply hx; show (θ (ρ.g x)).map _ = none; rw [e]; rfl
    rw [Term.varsL_map_ren, Term.varsL_map_ren, ρ.mem_map_iff, ρ.mem_map_iff]
    exact h.dom _ hx'
  rng := by
    intro x t hx z hz
    obtain ⟨u, hu, rfl⟩ := Option.map_eq_some_iff.mp (show (θ (ρ.g x)).map (Term.ren ρ ν) = some t from hx)
    rw [Term.vars_ren, ρ.mem_map_iff] at hz
    obtain ⟨h₁, h₂⟩ := h.rng _ u hu _ hz
    rw [Term.varsL_map_ren, Term.varsL_map_ren, ρ.mem_map_iff, ρ.mem_map_iff]
    exact ⟨h₁, by show (θ (ρ.g z)).map _ = none; rw [h₂]; rfl⟩

/-- **What a process does after a unifier**: with any other unifier of the renamed problem, the renamed process is the same up to renaming, if
the binders that are left are none of the variables of the problem. -/
theorem IsMgu.proc_ren₂ {θ θ' : Subst} {ts us : List Term} (h : IsMgu θ ts us)
    (h' : IsMgu θ' (ts.map (Term.ren ρ ν)) (us.map (Term.ren ρ ν))) {Q : Proc}
    (hb : ∀ x, x ∈ Q.bv ∨ x ∈ Q.pvs → x ∉ Term.varsL ts ∧ x ∉ Term.varsL us) :
    ∃ ρ' : Ren, (Q.ren ρ ν).subst θ' = (Q.subst θ).ren ρ' ν ∧ ∀ x, θ'.app (ρ.f x) = (θ.app x).ren ρ' ν := by
  obtain ⟨π, hπ, hout⟩ := (h.ren₂ (ρ := ρ) (ν := ν)).variant h'
  have hx : ∀ x, θ'.app (ρ.f x) = (θ.app x).ren (ρ.comp π) ν := fun x => by
    rw [hπ, Subst.app_ren₂, Term.ren_ren]; rfl
  have hfix : ∀ x, x ∈ Q.bv ∨ x ∈ Q.pvs → (ρ.comp π).f x = ρ.f x := fun x hx => by
    refine hout (ρ.f x) ?_
    rw [Term.varsL_map_ren, Term.varsL_map_ren, List.mem_append, ρ.mem_map_iff, ρ.mem_map_iff, ρ.gf]
    exact fun hn => hn.elim (hb x hx).1 (hb x hx).2
  exact ⟨ρ.comp π, Proc.subst_ren₂ Q (fun x hx => hfix x (.inl hx)) (fun y hy => hfix y (.inr hy)) (fun x _ => hx x), hx⟩

/-- Renamed problems have a unifier if the problems have one. -/
theorem Unifiable.ren₂ {ts us : List Term} : Unifiable (ts.map (Term.ren ρ ν)) (us.map (Term.ren ρ ν)) ↔ Unifiable ts us := by
  have fwd : ∀ {ρ ν : Ren} {ts us : List Term}, Unifiable ts us → Unifiable (ts.map (Term.ren ρ ν)) (us.map (Term.ren ρ ν)) := by
    rintro ρ ν ts us ⟨σ, hσ⟩
    refine ⟨σ.ren₂ ρ ν, ?_⟩
    rw [Term.substL_map_ren₂ (ρ' := ρ) ts (fun x _ => Subst.app_ren₂ σ x), Term.substL_map_ren₂ (ρ' := ρ) us (fun x _ => Subst.app_ren₂ σ x), hσ]
  refine ⟨fun h => ?_, fwd⟩
  have := fwd (ρ := ρ.inv) (ν := ν.inv) h
  rwa [List.map_of_eq (Term.ren_back (ρ := ρ) (ν := ν)), List.map_of_eq (Term.ren_back (ρ := ρ) (ν := ν)),
    List.map_eq_self (fun _ => rfl), List.map_eq_self (fun _ => rfl)] at this

/-! ### A procedure clause put for its call -/

theorem Actual.ren_vars_congr {e : Actual} (h : ∀ x, x ∈ e.vars ∨ x ∈ e.pvs → ρ.f x = ρ'.f x) : e.ren ρ ν = e.ren ρ' ν := by
  cases e with
  | tm t => exact congrArg Actual.tm (Term.ren_congr₂ t (fun x hx => h x (.inl hx)) (fun _ _ => rfl))
  | cap w => exact congrArg Actual.cap (Cap.ren_on (fun y hy => (h y (.inr hy)).symm))

theorem Actual.map_ren_vars_congr {es : List Actual} (h : ∀ x, x ∈ Actual.varsL es ∨ x ∈ es.flatMap Actual.pvs → ρ.f x = ρ'.f x) :
    es.map (Actual.ren ρ ν) = es.map (Actual.ren ρ' ν) :=
  List.map_congr_left (fun e he => Actual.ren_vars_congr (fun x hx => h x
    (hx.imp (Actual.mem_varsL he) (fun hx => List.mem_flatMap.mpr ⟨e, he, hx⟩))))

theorem Term.map_ren_vars_congr {ts : List Term} (h : ∀ x, x ∈ Term.varsL ts → ρ.f x = ρ'.f x) :
    ts.map (Term.ren ρ ν) = ts.map (Term.ren ρ' ν) := by
  rw [← Term.renL_eq_map, ← Term.renL_eq_map]; exact Term.renL_congr₂ ts h (fun _ _ => rfl)

theorem Action.ren_vars_congr {a : Action} (h : ∀ x, x ∈ a.vars ∨ x ∈ a.pvs → ρ.f x = ρ'.f x) : a.ren ρ ν = a.ren ρ' ν := by
  have ht : ∀ t : Term, (∀ x, x ∈ t.vars → x ∈ a.vars) → t.ren ρ ν = t.ren ρ' ν := fun t hs =>
    Term.ren_congr₂ t (fun x hx => h x (.inl (hs x hx))) (fun _ _ => rfl)
  cases a with
  | send k t | unify k t =>
    simp only [Action.ren]; rw [ht k (fun x hx => by simp [Action.vars, hx]), ht t (fun x hx => by simp [Action.vars, hx])]
  | recv k x | wait k x =>
    simp only [Action.ren]; rw [ht k (fun x hx => by simp [Action.vars, hx]), h x (.inl (by simp [Action.vars]))]
  | bind w t =>
    simp only [Action.ren]
    rw [Cap.ren_on (ρ' := ρ') (fun y hy => (h y (.inr hy)).symm), ht t (fun x hx => by simp [Action.vars, hx])]
  | call q es | spawn q es => simp only [Action.ren]; rw [Actual.map_ren_vars_congr h]
  | once p ū => simp only [Action.ren]; rw [Term.map_ren_vars_congr (fun x hx => h x (.inl hx))]
  | all kd d t p ū =>
    simp only [Action.ren]
    rw [ht d (fun x hx => by simp [Action.vars, hx]), ht t (fun x hx => by simp [Action.vars, hx]),
      Term.map_ren_vars_congr (ts := ū) (fun x hx => h x (.inl (by simp [Action.vars, hx])))]
  | sendc k t ws =>
    simp only [Action.ren]
    rw [ht k (fun x hx => by simp [Action.vars, hx]), ht t (fun x hx => by simp [Action.vars, hx]),
      Cap.map_ren_on (ρ' := ρ') (fun y hy => (h y (.inr hy)).symm)]
  | group w q es =>
    simp only [Action.ren]
    rw [Cap.ren_on (ρ' := ρ') (fun y hy => (h y (.inr (List.mem_append_left _ hy))).symm),
      Actual.map_ren_vars_congr (fun x hx => h x (hx.imp id (List.mem_append_right _)))]

/-- A renaming of variables matters only on those that occur. -/
theorem Proc.ren_vars_congr : ∀ (P : Proc), (∀ x, x ∈ P.vars ∨ x ∈ P.pvs → ρ.f x = ρ'.f x) → P.ren ρ ν = P.ren ρ' ν
  | .nil, _ => rfl
  | .act a P, h => by
    simp only [Proc.ren]
    rw [Action.ren_vars_congr (fun x hx => h x (hx.imp (List.mem_append_left _) (List.mem_append_left _))),
      Proc.ren_vars_congr P (fun x hx => h x (hx.imp (List.mem_append_right _) (List.mem_append_right _)))]
  | .ite _ ū P Q, h => by
    simp only [Proc.ren]
    rw [Term.map_ren_vars_congr (ts := ū) (fun x hx => h x (.inl (by simp [Proc.vars, hx]))),
      Proc.ren_vars_congr P (fun x hx => h x (hx.imp (fun hx => by simp [Proc.vars, hx]) (List.mem_append_left _))),
      Proc.ren_vars_congr Q (fun x hx => h x (hx.imp (fun hx => by simp [Proc.vars, hx]) (List.mem_append_right _)))]
  | .par P Q, h => by
    simp only [Proc.ren]
    rw [Proc.ren_vars_congr P (fun x hx => h x (hx.imp (List.mem_append_left _) (List.mem_append_left _))),
      Proc.ren_vars_congr Q (fun x hx => h x (hx.imp (List.mem_append_right _) (List.mem_append_right _)))]
  | .newc _ _ _ P, h | .newf _ _ P, h | .newce _ _ _ _ _ P, h => by simp only [Proc.ren]; rw [Proc.ren_vars_congr P h]
  | .ex x _ P, h => by
    simp only [Proc.ren]
    rw [h x (.inl List.mem_cons_self), Proc.ren_vars_congr P (fun x hx => h x (hx.imp (List.mem_cons_of_mem _) id))]
  | .recvc k x ys P, h => by
    simp only [Proc.ren]
    rw [Term.ren_congr₂ k (fun x hx => h x (.inl (by simp [Proc.vars, hx]))) (fun _ _ => rfl), h x (.inl (by simp [Proc.vars])),
      List.map_congr_left (fun y hy => h y (.inl (by simp [Proc.vars, hy]))),
      Proc.ren_vars_congr P (fun x hx => h x (hx.imp (fun hx => by simp [Proc.vars, hx]) id))]
  | .on k x ys P Q, h => by
    simp only [Proc.ren]
    rw [Term.ren_congr₂ k (fun x hx => h x (.inl (by simp [Proc.vars, hx]))) (fun _ _ => rfl), h x (.inl (by simp [Proc.vars])),
      List.map_congr_left (fun y hy => h y (.inl (by simp [Proc.vars, hy]))),
      Proc.ren_vars_congr P (fun x hx => h x (hx.imp (fun hx => by simp [Proc.vars, hx]) (List.mem_append_left _))),
      Proc.ren_vars_congr Q (fun x hx => h x (hx.imp (fun hx => by simp [Proc.vars, hx]) (List.mem_append_right _)))]

theorem Proc.thread_ren₂ (Q : Proc) : ∀ B : Proc, (B ▹ Q).ren ρ ν = B.ren ρ ν ▹ Q.ren ρ ν
  | .nil => rfl
  | .act _ B => congrArg _ (Proc.thread_ren₂ Q B)
  | .ite _ _ B₁ B₂ => by
    show Proc.ite _ _ ((B₁ ▹ Q).ren ρ ν) ((B₂ ▹ Q).ren ρ ν) = _
    rw [Proc.thread_ren₂ Q B₁, Proc.thread_ren₂ Q B₂]; rfl
  | .par _ _ => rfl
  | .newc _ _ _ B => congrArg _ (Proc.thread_ren₂ Q B)
  | .newf _ _ B => congrArg _ (Proc.thread_ren₂ Q B)
  | .ex _ _ B => congrArg _ (Proc.thread_ren₂ Q B)
  | .recvc _ _ _ B => congrArg _ (Proc.thread_ren₂ Q B)
  | .on _ _ _ B₁ B₂ => by
    show Proc.on _ _ _ ((B₁ ▹ Q).ren ρ ν) ((B₂ ▹ Q).ren ρ ν) = _
    rw [Proc.thread_ren₂ Q B₁, Proc.thread_ren₂ Q B₂]; rfl
  | .newce _ _ _ _ _ B => congrArg _ (Proc.thread_ren₂ Q B)

theorem Action.tsubst_ren₂ (σ : Inst) (a : Action) : (a.ren ρ ν).tsubst σ = (a.tsubst σ).ren ρ ν := by cases a <;> rfl

theorem Proc.tsubst_ren₂ (σ : Inst) : ∀ P : Proc, (P.ren ρ ν).tsubst σ = (P.tsubst σ).ren ρ ν
  | .nil => rfl
  | .act a P => by simp only [Proc.ren, Proc.tsubst]; rw [Action.tsubst_ren₂, Proc.tsubst_ren₂ σ P]
  | .ite _ _ P Q | .par P Q | .on _ _ _ P Q => by simp only [Proc.ren, Proc.tsubst]; rw [Proc.tsubst_ren₂ σ P, Proc.tsubst_ren₂ σ Q]
  | .newc _ _ _ P | .newf _ _ P | .ex _ _ P | .recvc _ _ _ P | .newce _ _ _ _ _ P => by
    simp only [Proc.ren, Proc.tsubst]; rw [Proc.tsubst_ren₂ σ P]

theorem paramSubst_ren₂ : ∀ (ys : List Var) (es : List Actual) (x : Var),
    (paramSubst (ys.map ρ.f) (es.map (Actual.ren ρ ν))).app (ρ.f x) = ((paramSubst ys es).app x).ren ρ ν
  | [], _, _ => rfl
  | _ :: _, [], _ => rfl
  | y :: ys, .tm t :: es, x => by
    have ih := paramSubst_ren₂ ys es x
    simp only [List.map_cons, Actual.ren, paramSubst]
    unfold Subst.app at ih ⊢
    simp only [Subst.upd]
    by_cases e : x = y
    · subst e; simp
    · have e' : ¬ ρ.f x = ρ.f y := fun h => e (ρ.f_inj h)
      simp only [e, e', ite_false]; exact ih
  | _ :: ys, .cap _ :: es, x => paramSubst_ren₂ ys es x

theorem paramCSubst_ren₂ : ∀ (ys : List Var) (es : List Actual) (x : Var),
    paramCSubst (ys.map ρ.f) (es.map (Actual.ren ρ ν)) (ρ.f x) = (paramCSubst ys es x).map (Cap.ren ρ ν)
  | [], _, _ => rfl
  | _ :: _, [], _ => rfl
  | y :: ys, .cap w :: es, x => by
    have ih := paramCSubst_ren₂ ys es x
    simp only [List.map_cons, Actual.ren, paramCSubst]
    by_cases e : x = y
    · subst e; simp
    · have e' : ¬ ρ.f x = ρ.f y := fun h => e (ρ.f_inj h)
      simp only [e, e', ite_false]; exact ih
  | _ :: ys, .tm _ :: es, x => paramCSubst_ren₂ ys es x

/-- **The right-hand side of R-PROC in a renamed task.** -/
theorem expand_ren₂ (ys : List Var) (B : Proc) (es : List Actual) (Q : Proc) :
    expand (ys.map ρ.f) (B.ren ρ ν) (es.map (Actual.ren ρ ν)) (Q.ren ρ ν) = (expand ys B es Q).ren ρ ν := by
  unfold expand
  rw [← Proc.thread_ren₂, Proc.subst_ren₂ _ (fun _ _ => rfl) (fun _ _ => rfl) (fun x _ => paramSubst_ren₂ ys es x),
    Proc.csubst_ren₂ _ (paramCSubst_ren₂ ys es)]

end Subst

end StreamLog
