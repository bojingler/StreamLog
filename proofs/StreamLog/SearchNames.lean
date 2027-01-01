/-
StreamLog v0.13.14, §3.4: **a search does not look at the names that it carries.**

A predicate may get a channel or a future as an argument, and hand it on. The step of a search whose names are renamed is the renamed step
(`SStep.renN`). Two kinds of goals look deeper: the outcome of a negated call, and that of the atom of an aggregate, are those of another
traversal. There the names have to be those of the environment (`Goal.Tame`), which are not renamed. The inputs of built-ins have no names at
all, since their types are name-free (§1.8).
-/
import StreamLog.Change13
import StreamLog.RenProc

namespace StreamLog

section Names

variable {ν : Ren}

theorem Subst.erase_renN {σ σ' : Subst} (h : ∀ x, σ'.app x = (σ.app x).ren Ren.id ν) (y x : Var) :
    (σ'.erase y).app x = ((σ.erase y).app x).ren Ren.id ν :=
  Subst.erase_ren₂ (ρ := Ren.id) (ρ' := Ren.id) rfl (fun _ => h x)

theorem Subst.eraseL_renN : ∀ (ys : List Var) {σ σ' : Subst}, (∀ x, σ'.app x = (σ.app x).ren Ren.id ν) →
    ∀ x, (σ'.eraseL ys).app x = ((σ.eraseL ys).app x).ren Ren.id ν
  | [], _, _, h, x => h x
  | y :: ys, _, _, h, x => Subst.eraseL_renN ys (Subst.erase_renN h y) x

theorem Term.subst_renN {σ σ' : Subst} (h : ∀ x, σ'.app x = (σ.app x).ren Ren.id ν) (t : Term) :
    (t.ren Ren.id ν).subst σ' = (t.subst σ).ren Ren.id ν := Term.subst_ren₂ (ρ := Ren.id) (ρ' := Ren.id) t (fun x _ => h x)

theorem Term.substL_renN {σ σ' : Subst} (h : ∀ x, σ'.app x = (σ.app x).ren Ren.id ν) (ts : List Term) :
    Term.substL σ' (ts.map (Term.ren Ren.id ν)) = (Term.substL σ ts).map (Term.ren Ren.id ν) :=
  Term.substL_map_ren₂ (ρ := Ren.id) (ρ' := Ren.id) ts (fun x _ => h x)

theorem Goal.zs_id (zs : List (Var × Ty)) : zs.map (fun z => (Ren.id.f z.1, z.2)) = zs := List.map_id zs

theorem Goal.subst_renN : ∀ (G : Goal) {σ σ' : Subst}, (∀ x, σ'.app x = (σ.app x).ren Ren.id ν) →
    (G.ren Ren.id ν).subst σ' = (G.subst σ).ren Ren.id ν
  | .nil, _, _, _ => rfl
  | .unify t u G, _, _, h => by
    simp only [Goal.ren, Goal.subst, Term.subst_renN h, Goal.subst_renN G h]
  | .call p ū G, _, _, h | .neg p ū G, _, _, h => by
    simp only [Goal.ren, Goal.subst, Term.substL_renN h, Goal.subst_renN G h]
  | .ex x τ G, _, _, h => by
    simp only [Goal.ren, Goal.subst]
    exact congrArg _ (Goal.subst_renN G (Subst.erase_renN h x))
  | .agg k d zs p ū G, σ, σ', h => by
    simp only [Goal.ren, Goal.subst, Goal.zs_id, Term.subst_renN h, Goal.subst_renN G h, Term.substL_renN (Subst.eraseL_renN _ h)]

theorem Subst.zip_renN : ∀ (ys : List Var) (ū : List Term) (x : Var),
    (Subst.zip ys (ū.map (Term.ren Ren.id ν))).app x = ((Subst.zip ys ū).app x).ren Ren.id ν
  | [], _, _ | _ :: _, [], _ => rfl
  | y :: ys, u :: ū, x => by
    show ((Subst.zip ys (ū.map (Term.ren Ren.id ν))).upd y (u.ren Ren.id ν)).app x = (((Subst.zip ys ū).upd y u).app x).ren Ren.id ν
    by_cases e : x = y
    · subst e; simp [Subst.app, Subst.upd]
    · have := Subst.zip_renN ys ū x
      simp only [Subst.app, Subst.upd, e, ite_false] at this ⊢
      exact this

/-- What looks deeper than at its own terms gets no names but those of the environment. -/
def Goal.Tame (D : Decls) : Goal → Prop
  | .neg _ ū _ | .agg _ _ _ _ ū _ => ∀ n, n ∈ Term.namesL ū → D.ext n ≠ none
  | _ => True

/-- So it is for the next goal of a search. -/
def Stack.Tame (D : Decls) (Ξ : Stack) : Prop := ∀ b, Ξ.head? = some b → b.2.Tame D

end Names

section Step

variable {P : Program} {Δ : NCtx} {ν : Ren}

/-- The inputs of a built-in at the head of a well-moded branch have no names. -/
theorem WM.builtin_in_names (hP : P.Ok) {ts : List Term} {τs : List Ty} {b : Sym} {ū : List Term} {G : Goal} {sch : Schema}
    (h : WM P.D Δ ts τs (.call (.builtin b) ū G)) (hsch : P.D.builtinSig b = some sch) : Term.namesL (pick .inp sch.modes ū) = [] := by
  obtain ⟨O, Γ, hU, hG, _, _⟩ := h
  cases hG with
  | call hq _ =>
    obtain ⟨sig, hs, ha, _⟩ := hq
    obtain ⟨sch', hsch', s, hsnf, rfl⟩ := hs
    rw [hsch] at hsch'
    cases hsch'
    have hm : (sch.inst s).map Prod.fst = sch.modes := Schema.inst_modes sch s
    have hin := ha.pick_typed .inp
    rw [hm] at hin
    refine hin.names_nameFree (fun τ hτ => ?_)
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp (mem_pick _ _ _ hτ)
    exact (hP.builtins b sch hsch).nameFree (sch.inst s) ⟨s, hsnf, rfl⟩ e he

theorem Ren.map_id_f (l : List Var) : l.map Ren.id.f = l := List.map_id l

theorem Term.varsL_renN (ts : List Term) : Term.varsL (ts.map (Term.ren Ren.id ν)) = Term.varsL ts := by
  rw [Term.varsL_map_ren, Ren.map_id_f]

theorem Goal.vars_renN (G : Goal) : (G.ren Ren.id ν).vars = G.vars := by rw [Goal.vars_ren, Ren.map_id_f]

theorem Term.map_renN_fixed {ts : List Term} (h : ∀ n, n ∈ Term.namesL ts → ν.f n = n) : ts.map (Term.ren Ren.id ν) = ts := by
  rw [Term.map_ren_names_congr (ν' := Ren.id) h, show Term.ren Ren.id Ren.id = id from funext Term.ren_id, List.map_id]

/-- **A step of a search with other names is the step with these names** (§3.4). -/
theorem SStep.renN (hP : P.Ok) (hext : ∀ n, P.D.ext n ≠ none → ν.f n = n) {Ξ Ξ' : Stack} (h : SStep P Ξ Ξ') {τs : List Ty}
    (hwm : ∀ b, Ξ.head? = some b → WM P.D Δ b.1 τs b.2) (ht : Ξ.Tame P.D) :
    SStep P (Ξ.map (Branch.rename Ren.id ν)) (Ξ'.map (Branch.rename Ren.id ν)) := by
  cases h with
  | @unify r t₁ t₂ G Ξ η hη =>
    have hm := hη.ren₂ (ρ := Ren.id) (ν := ν)
    have := SStep.unify (P := P) (r := r.map (Term.ren Ren.id ν)) (G := G.ren Ren.id ν) (Ξ := Ξ.map (Branch.rename Ren.id ν)) hm
    rw [Term.substL_renN (Subst.app_ren₂ η), Goal.subst_renN G (Subst.app_ren₂ η)] at this
    exact this
  | @fail r t₁ t₂ G Ξ hn => exact .fail (fun hu => hn (Unifiable.ren₂ (ts := [t₁]) (us := [t₂]) |>.mp hu))
  | @ex r x τ G Ξ x' h₁ h₂ h₃ =>
    have := SStep.ex (P := P) (r := r.map (Term.ren Ren.id ν)) (x := x) (τ := τ) (G := G.ren Ren.id ν) (Ξ := Ξ.map (Branch.rename Ren.id ν))
      (x' := x') (by rw [Term.varsL_renN]; exact h₁) h₂ (by rw [Goal.vars_renN]; exact h₃)
    rw [Goal.subst_renN (σ := Subst.single x (.var x')) G (fun y => by
      by_cases e : y = x
      · subst e; simp [Subst.app, Subst.single, Term.ren, Ren.id]
      · simp [Subst.app, Subst.single, e, Term.ren, Ren.id])] at this
    exact this
  | @call r p ū G Ξ cs hcs hfresh =>
    have hnil : ∀ c, c ∈ cs → c.2.ren Ren.id ν = c.2 := by
      intro c hc
      obtain ⟨_, _, hok⟩ := hP.pureOk p cs hcs
      have := (hok c hc).typed.goal_names_nil
      rw [Goal.ren_names_congr (ν' := Ren.id) c.2 (fun n hn => by rw [this] at hn; cases hn), Goal.ren_id]
    have := SStep.call (P := P) (r := r.map (Term.ren Ren.id ν)) (ū := ū.map (Term.ren Ren.id ν)) (G := G.ren Ren.id ν)
      (Ξ := Ξ.map (Branch.rename Ren.id ν)) hcs (by
        intro c hc z hz
        have := hfresh c hc z hz
        rw [Term.varsL_renN, Term.varsL_renN, Goal.vars_renN]; exact this)
    have e : cs.map (fun c => (r.map (Term.ren Ren.id ν), (c.2 ▹ₚ G.ren Ren.id ν).subst (Subst.zip c.1 (ū.map (Term.ren Ren.id ν))))) =
        (cs.map (fun c => (r, (c.2 ▹ₚ G).subst (Subst.zip c.1 ū)))).map (Branch.rename Ren.id ν) := by
      rw [List.map_map]
      refine List.map_congr_left (fun c hc => ?_)
      show (_, _) = (_, _)
      rw [← Goal.subst_renN (c.2 ▹ₚ G) (Subst.zip_renN c.1 ū), Goal.thread_ren, hnil c hc]
    rw [e, ← List.map_append] at this
    exact this
  | @builtin r b ū G Ξ sch hb hin =>
    have hw := hwm _ rfl
    have hpin : pick .inp sch.modes (ū.map (Term.ren Ren.id ν)) = pick .inp sch.modes ū := by
      rw [pick_map, Term.map_renN_fixed (fun n hn => by rw [WM.builtin_in_names hP hw hb] at hn; cases hn)]
    have := SStep.builtin (P := P) (r := r.map (Term.ren Ren.id ν)) (ū := ū.map (Term.ren Ren.id ν)) (G := G.ren Ren.id ν)
      (Ξ := Ξ.map (Branch.rename Ren.id ν)) hb (by rw [hpin]; exact hin)
    rw [hpin] at this
    have e : (P.completions b (pick .inp sch.modes ū)).map (fun wout => (r.map (Term.ren Ren.id ν),
          Goal.eqs (pick .out sch.modes (ū.map (Term.ren Ren.id ν))) wout (G.ren Ren.id ν))) =
        ((P.completions b (pick .inp sch.modes ū)).map (fun wout => (r, Goal.eqs (pick .out sch.modes ū) wout G))).map (Branch.rename Ren.id ν) := by
      rw [List.map_map]
      refine List.map_congr_left (fun wout hwo => ?_)
      show (_, _) = (_, _)
      rw [Goal.eqs_ren, pick_map, Term.map_renN_fixed (ts := wout) (fun n hn => by rw [WM.builtin_names hP hw hb hwo] at hn; cases hn)]
    rw [e, ← List.map_append] at this
    exact this
  | @notYes r q ū G Ξ h₁ h₂ =>
    have e : ū.map (Term.ren Ren.id ν) = ū := Term.map_renN_fixed (fun n hn => hext n (ht _ rfl n hn))
    show SStep P ((_, Goal.neg q (ū.map (Term.ren Ren.id ν)) (G.ren Ren.id ν)) :: _) _
    rw [e]; exact .notYes h₁ h₂
  | @notNo r q ū G Ξ h₁ h₂ =>
    have e : ū.map (Term.ren Ren.id ν) = ū := Term.map_renN_fixed (fun n hn => hext n (ht _ rfl n hn))
    show SStep P ((_, Goal.neg q (ū.map (Term.ren Ren.id ν)) (G.ren Ren.id ν)) :: _) ((_, G.ren Ren.id ν) :: _)
    rw [e]; exact .notNo h₁ h₂
  | @notDiv r q ū G Ξ h₁ h₂ =>
    have e : ū.map (Term.ren Ren.id ν) = ū := Term.map_renN_fixed (fun n hn => hext n (ht _ rfl n hn))
    show SStep P ((_, Goal.neg q (ū.map (Term.ren Ren.id ν)) (G.ren Ren.id ν)) :: _) ((_, Goal.neg q (ū.map (Term.ren Ren.id ν)) (G.ren Ren.id ν)) :: _)
    rw [e]; exact .notDiv h₁ h₂
  | @aggVal r k d zs p ū G Ξ A v h₁ h₂ h₃ h₄ =>
    have e : ū.map (Term.ren Ren.id ν) = ū := Term.map_renN_fixed (fun n hn => hext n (ht _ rfl n hn))
    have ev : v.ren Ren.id ν = v := by
      have hn := WM.agg_names hP (hwm _ rfl) h₁ h₂ h₃
      have := Term.map_renN_fixed (ν := ν) (ts := [v]) (fun n h => by simp [Term.namesL, hn] at h)
      simpa using this
    show SStep P ((_, Goal.agg k (d.ren Ren.id ν) (zs.map fun z => (Ren.id.f z.1, z.2)) p (ū.map (Term.ren Ren.id ν)) (G.ren Ren.id ν)) :: _)
      ((_, Goal.unify (d.ren Ren.id ν) (v.ren Ren.id ν) (G.ren Ren.id ν)) :: _)
    rw [e, Goal.zs_id, ev]; exact .aggVal h₁ h₂ h₃ h₄
  | @aggNone r k d zs p ū G Ξ A h₁ h₂ h₃ =>
    have e : ū.map (Term.ren Ren.id ν) = ū := Term.map_renN_fixed (fun n hn => hext n (ht _ rfl n hn))
    show SStep P ((_, Goal.agg k (d.ren Ren.id ν) (zs.map fun z => (Ren.id.f z.1, z.2)) p (ū.map (Term.ren Ren.id ν)) (G.ren Ren.id ν)) :: _) _
    rw [e, Goal.zs_id]; exact .aggNone h₁ h₂ h₃
  | @aggDiv r k d zs p ū G Ξ h₁ h₂ =>
    have e : ū.map (Term.ren Ren.id ν) = ū := Term.map_renN_fixed (fun n hn => hext n (ht _ rfl n hn))
    show SStep P ((_, Goal.agg k (d.ren Ren.id ν) (zs.map fun z => (Ren.id.f z.1, z.2)) p (ū.map (Term.ren Ren.id ν)) (G.ren Ren.id ν)) :: _)
      ((_, Goal.agg k (d.ren Ren.id ν) (zs.map fun z => (Ren.id.f z.1, z.2)) p (ū.map (Term.ren Ren.id ν)) (G.ren Ren.id ν)) :: _)
    rw [e, Goal.zs_id]; exact .aggDiv h₁ h₂

end Step

end StreamLog
