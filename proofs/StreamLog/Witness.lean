/-
StreamLog v0.11, §4.4: Lemma 5(e2) at its final instances, and Lemma 5(e3).

A path of the search tree with history is `Star (HChild P)` (`Search`). Here it
is taken head first, with the unifiers of its S-UNIFY steps in order
(`HPath`); their composite (`finSubst`) gives the *final instance* `t↓` of a
term at a step of the path: `t` with the unifiers from that step onward
applied in order (`Term.subst_comp`).

* (e2), final instances (`lemma5_e2_final`, `lemma5_e2_intro`,
  `lemma5_e2_terms`). The final history is the history of any earlier step
  under the later unifiers, followed by the entries introduced later
  (`HPath.history`). So at a success leaf every entry of an earlier history,
  under the later unifiers, is a value of its declared type, the variable
  chosen at an S-EXISTS step has as its final instance the entry of the final
  history at its position, and every term whose variables occur in `r` or in
  `h` has a variable-free final instance. Positions are list positions, so a
  name that is introduced twice on a path (R13) has two entries. Terms whose
  variables are free in the goal but occur in neither `r` nor `h` are not
  covered: the development has no free variables of goals. (Every such
  variable was introduced on the path, by the query or an S-EXISTS step, so it
  is in `h`; this is not mechanized.)
* (e3) (`lemma5_e3`, `lemma5_e3_answer`), as soundness: the goal at every step
  holds under the later unifiers in the sense of `Holds`, a ground proof tree
  whose S-CALL nodes are instances of the selected clause variants and whose
  `∃` witnesses are the entries of the final history; at the query, the answer
  `r` is the final instance of `ū` and `p(r)` has such a tree. It takes the
  interpretations of built-ins to be sets of values (`Program.InterpGround`).
-/
import StreamLog.Search
import StreamLog.RenameTask

namespace StreamLog

variable {P : Program}

/-- A path with history, head first, with the unifiers of its S-UNIFY steps in
order. -/
inductive HPath (P : Program) : HBranch → List Subst → HBranch → Prop where
  | nil {b : HBranch} : HPath P b [] b
  | unify {r : List Term} {h : List (Term × Ty)} {t₁ t₂ : Term} {G : Goal} {η : Subst}
      {us : List Subst} {b' : HBranch} :
      IsMgu η [t₁] [t₂] → HPath P (Term.substL η r, substH η h, G.subst η) us b' →
      HPath P (r, h, .unify t₁ t₂ G) (η :: us) b'
  | step {b b₁ : HBranch} {us : List Subst} {b' : HBranch} :
      HChild P b b₁ → (∀ t₁ t₂ G, b.2.2 ≠ .unify t₁ t₂ G) → HPath P b₁ us b' → HPath P b us b'

/-- The composite of the unifiers of a path, first to last. -/
def finSubst : List Subst → Subst
  | [] => Subst.empty
  | η :: us => η.comp (finSubst us)

theorem Star.head {α : Type} {R : α → α → Prop} {a b c : α} (h : R a b) (h' : Star R b c) :
    Star R a c :=
  (Star.single h).trans h'

theorem HPath.toStar {b : HBranch} {us : List Subst} {b' : HBranch} (h : HPath P b us b') :
    Star (HChild P) b b' := by
  induction h with
  | nil => exact .refl
  | unify hη _ ih => exact Star.head (HChild.unify hη) ih
  | step hc _ _ ih => exact Star.head hc ih

/-- One more step at the end of a path. -/
theorem HPath.snoc {b : HBranch} {us : List Subst} {b₁ : HBranch} (h : HPath P b us b₁)
    {b₂ : HBranch} (hc : HChild P b₁ b₂) : ∃ us', HPath P b us' b₂ := by
  induction h with
  | nil =>
    cases hc with
    | unify hη => exact ⟨_, .unify hη .nil⟩
    | ex h₁ h₂ h₃ h₄ => exact ⟨[], .step (.ex h₁ h₂ h₃ h₄) (by intro _ _ _ e; cases e) .nil⟩
    | call h₁ h₂ h₃ => exact ⟨[], .step (.call h₁ h₂ h₃) (by intro _ _ _ e; cases e) .nil⟩
    | builtin h₁ h₂ h₃ => exact ⟨[], .step (.builtin h₁ h₂ h₃) (by intro _ _ _ e; cases e) .nil⟩
    | notNo h₁ h₂ => exact ⟨[], .step (.notNo h₁ h₂) (by intro _ _ _ e; cases e) .nil⟩
    | notDiv h₁ h₂ => exact ⟨[], .step (.notDiv h₁ h₂) (by intro _ _ _ e; cases e) .nil⟩
    | aggVal h₁ h₂ h₃ h₄ =>
      exact ⟨[], .step (.aggVal h₁ h₂ h₃ h₄) (by intro _ _ _ e; cases e) .nil⟩
    | aggDiv h₁ h₂ => exact ⟨[], .step (.aggDiv h₁ h₂) (by intro _ _ _ e; cases e) .nil⟩
  | unify hη _ ih =>
    obtain ⟨us', h'⟩ := ih hc
    exact ⟨_, .unify hη h'⟩
  | step hc' hn _ ih =>
    obtain ⟨us', h'⟩ := ih hc
    exact ⟨us', .step hc' hn h'⟩

/-- Every finite path with history is an `HPath`. -/
theorem HPath.of_star {b b' : HBranch} (h : Star (HChild P) b b') : ∃ us, HPath P b us b' := by
  induction h with
  | refl => exact ⟨[], .nil⟩
  | tail _ hc ih =>
    obtain ⟨us, hp⟩ := ih
    exact hp.snoc hc

theorem substH_empty (h : List (Term × Ty)) : substH Subst.empty h = h := by
  simp [substH, Term.subst_empty]

theorem substH_comp (η θ : Subst) (h : List (Term × Ty)) :
    substH θ (substH η h) = substH (η.comp θ) h := by
  simp [substH, Term.subst_comp]

theorem substH_append (θ : Subst) (h h' : List (Term × Ty)) :
    substH θ (h ++ h') = substH θ h ++ substH θ h' := by
  simp [substH]

theorem substH_length (θ : Subst) (h : List (Term × Ty)) : (substH θ h).length = h.length := by
  simp [substH]

/-- The final history begins with the history of an earlier step under the later
unifiers (the entries introduced later follow it); the final tuple is the
earlier one under the later unifiers. -/
theorem HPath.history {b : HBranch} {us : List Subst} {b' : HBranch} (hp : HPath P b us b') :
    b'.2.1.take b.2.1.length = substH (finSubst us) b.2.1 ∧
      b'.1 = Term.substL (finSubst us) b.1 := by
  induction hp with
  | nil =>
    refine ⟨?_, by simp [finSubst, Term.substL_empty]⟩
    simp [finSubst, substH_empty]
  | unify _ _ ih =>
    obtain ⟨he, hr⟩ := ih
    refine ⟨?_, ?_⟩
    · simp only [substH_length] at he
      rw [he, substH_comp]; rfl
    · rw [hr, Term.substL_comp]; rfl
  | step hc hn _ ih =>
    obtain ⟨he, hr⟩ := ih
    cases hc with
    | unify => exact absurd rfl (hn _ _ _)
    | @ex r h x τ G x' _ _ _ _ =>
      refine ⟨?_, hr⟩
      simp only [List.length_append, List.length_singleton] at he
      simp only
      rw [show h.length = min h.length (h.length + 1) by omega, ← List.take_take, he, substH_append,
        List.take_left' (substH_length _ _)]
    | call => exact ⟨he, hr⟩
    | builtin => exact ⟨he, hr⟩
    | notNo => exact ⟨he, hr⟩
    | notDiv => exact ⟨he, hr⟩
    | aggVal => exact ⟨he, hr⟩
    | aggDiv => exact ⟨he, hr⟩

/-- A typed list of history entries types each entry. -/
theorem TyL.entries {D : Decls} {Δ : NCtx} {Γ : Ctx} :
    ∀ {l : List (Term × Ty)}, TyL D Δ Γ (l.map Prod.fst) (l.map Prod.snd) →
      ∀ e, e ∈ l → HasTy D Δ Γ e.1 e.2
  | [], _, _, he => absurd he List.not_mem_nil
  | e₀ :: l, h, e, he => by
    cases h with
    | cons h₁ h₂ =>
      rcases List.mem_cons.1 he with rfl | he
      · exact h₁
      · exact TyL.entries h₂ e he

/-- The right part of a typed list, where the left parts have the same length. -/
theorem TyL.drop_left {D : Decls} {Δ : NCtx} {Γ : Ctx} :
    ∀ {ts us : List Term} {τs σs : List Ty}, ts.length = τs.length →
      TyL D Δ Γ (ts ++ us) (τs ++ σs) → TyL D Δ Γ us σs
  | [], _, [], _, _, h => h
  | _ :: _, _, _ :: _, _, e, h => by
    cases h with
    | cons _ h₂ => exact TyL.drop_left (by simpa using e) h₂
  | [], _, _ :: _, _, e, _ => by simp at e
  | _ :: _, _, [], _, e, _ => by simp at e

variable {Δ : NCtx} {τs : List Ty}

/-- **Lemma 5(e2), final instances.** On a path to a success leaf, every entry
of the history of an earlier step, under the unifiers of the steps from there
on, is variable-free and typed at its declared type: a value of its own type. -/
theorem lemma5_e2_final (hP : P.Ok) {b : HBranch} (hroot : WellModedH P.D Δ τs b)
    {us : List Subst} {b' : HBranch} (hp : HPath P b us b') (hleaf : b'.2.2 = .nil) :
    ∀ e, e ∈ b.2.1 → (∀ z, z ∉ (e.1.subst (finSubst us)).vars) ∧
      HasTy P.D Δ Ctx.empty (e.1.subst (finSubst us)) e.2 := by
  obtain ⟨r', h', G'⟩ := b'
  simp only at hleaf
  subst hleaf
  have hleaf := lemma5_e1' hP hroot hp.toStar
  obtain ⟨_, hgh, hty⟩ := lemma5_e2 hleaf
  obtain ⟨he, _⟩ := hp.history
  simp only at he
  intro e hmem
  have hin : (e.1.subst (finSubst us), e.2) ∈ h' := by
    have ht : (e.1.subst (finSubst us), e.2) ∈ h'.take b.2.1.length := by
      rw [he]
      exact List.mem_map.2 ⟨e, hmem, rfl⟩
    exact List.mem_of_mem_take ht
  refine ⟨fun z hz => hgh z ?_, ?_⟩
  · exact Term.mem_varsL.2 ⟨_, List.mem_map.2 ⟨_, hin, rfl⟩, hz⟩
  · have hlen : r'.length = τs.length := by
      have := hty.length_eq
      simp only [List.length_append, List.length_map] at this
      omega
    exact TyL.entries (TyL.drop_left hlen hty) _ hin

/-- **Lemma 5(e2), the variable of an S-EXISTS step.** After the step that
introduced `x'` at position `|h|`, the final instance of `x'` is the entry of
the final history at that position: a value of the binder's type. -/
theorem lemma5_e2_intro (hP : P.Ok) {r : List Term} {h : List (Term × Ty)} {x' : Var} {τ : Ty}
    {G : Goal} (hroot : WellModedH P.D Δ τs (r, h ++ [(.var x', τ)], G)) {us : List Subst}
    {b' : HBranch} (hp : HPath P (r, h ++ [(.var x', τ)], G) us b') (hleaf : b'.2.2 = .nil) :
    b'.2.1[h.length]? = some ((Term.var x').subst (finSubst us), τ) ∧
      (∀ z, z ∉ ((Term.var x').subst (finSubst us)).vars) ∧
      HasTy P.D Δ Ctx.empty ((Term.var x').subst (finSubst us)) τ := by
  have hfin := lemma5_e2_final hP hroot hp hleaf (.var x', τ)
    (List.mem_append_right _ (List.mem_singleton_self _))
  obtain ⟨r', h', G'⟩ := b'
  simp only at hleaf ⊢
  obtain ⟨he, _⟩ := hp.history
  simp only [List.length_append, List.length_singleton] at he
  refine ⟨?_, hfin⟩
  have e₁ : h'[h.length]? = (h'.take (h.length + 1))[h.length]? := by
    rw [List.getElem?_take]; simp
  rw [e₁, he, substH_append, List.getElem?_append_right (by simp [substH])]
  simp [substH]

/-- **Lemma 5(e2), terms.** A term at an earlier step of a path to a success
leaf whose variables occur in the tuple or the history of that step has a
variable-free final instance. -/
theorem lemma5_e2_terms (hP : P.Ok) {b : HBranch} (hroot : WellModedH P.D Δ τs b)
    {us : List Subst} {b' : HBranch} (hp : HPath P b us b') (hleaf : b'.2.2 = .nil) {t : Term}
    (ht : ∀ z, z ∈ t.vars → z ∈ Term.varsL b.1 ∨ z ∈ Term.varsL (b.2.1.map Prod.fst)) :
    ∀ z, z ∉ (t.subst (finSubst us)).vars := by
  intro z hz
  obtain ⟨x, hx, hzx⟩ := (Term.mem_vars_subst t).1 hz
  rcases ht x hx with hr | hh
  · obtain ⟨r', h', G'⟩ := b'
    simp only at hleaf
    subst hleaf
    have hwl := lemma5_e1' hP hroot hp.toStar
    obtain ⟨hgr, _, _⟩ := lemma5_e2 hwl
    obtain ⟨_, hr'⟩ := hp.history
    simp only at hr'
    apply hgr z
    rw [hr']
    exact (Term.mem_varsL_substL _).2 ⟨x, hr, hzx⟩
  · obtain ⟨u, hu, hxu⟩ := Term.mem_varsL.1 hh
    obtain ⟨e, he, rfl⟩ := List.mem_map.1 hu
    exact (lemma5_e2_final hP hroot hp hleaf e he).1 z ((Term.mem_vars_subst e.1).2 ⟨x, hxu, hzx⟩)

/-! ### Lemma 5(e3): a successful path supplies a ground proof tree

"For every S-CALL step on such a path, with the call `q(ū')` as it stands at
that step and the clause variant `q(ȳ) :- G_q` selected by the path, the path
supplies a well-typed ground instance of that clause: the head is `q(ū'↓)`, in
the body each parameter is replaced by the corresponding term of `ū'↓`, and each
`∃` binder of `G_q` by the entry of `σ_π` at the position of the S-EXISTS step
that consumed that binder on `π`. In this instance every equation of the body
holds syntactically, every built-in atom holds in its `⟦b⟧`, and every `pred` or
`table` call atom of the body is the head of the instance supplied for a later
S-CALL step of `π`."

The instances form a proof tree, which `Holds` makes explicit: a goal holds
under a substitution `σ` when its equations hold syntactically under `σ`, each
`∃` has a witness, a value of the binder's type, its built-in atoms are in
their interpretation (`Program.Completes`), and each call of a declared
predicate has a clause variant whose body holds under a substitution that maps
each parameter to the actual under `σ` (`Subst.zip`). `lemma5_e3`: the goal at
any step of a path to a success leaf holds under the composite of the later
unifiers, the witness of each `∃` being the final instance of the variable its
S-EXISTS step chose (the entry of the final history at its position,
`lemma5_e2_intro`). The proof goes backwards along the path, one case per step;
the binders of a goal are apart from the variables an S-UNIFY step binds
(`WM.unifyApart`), from the variable an S-EXISTS step chooses, and from the
continuation of the clause body an S-CALL step inserts, which makes
substitution and evaluation commute (`Holds.of_subst`). A body is evaluated in
an environment, not with its parameters substituted, so that the later
variants need not be apart from the earlier unifiers.
-/

/-- A ground proof tree for a goal under the substitution `σ`. -/
inductive Holds (P : Program) (Δ : NCtx) : Subst → Goal → Prop where
  | nil {σ : Subst} : Holds P Δ σ .nil
  | unify {σ : Subst} {t₁ t₂ : Term} {G : Goal} :
      t₁.subst σ = t₂.subst σ → Holds P Δ σ G → Holds P Δ σ (.unify t₁ t₂ G)
  | ex {σ : Subst} {x : Var} {τ : Ty} {G : Goal} (v : Term) :
      (∀ z, z ∉ v.vars) → HasTy P.D Δ Ctx.empty v τ →
      Holds P Δ (σ.upd x v) G → Holds P Δ σ (.ex x τ G)
  | builtin {σ : Subst} {b : Sym} {ū : List Term} {G : Goal} {sch : Schema} :
      P.D.builtinSig b = some sch →
      P.Completes b sch (pick .inp sch.modes (Term.substL σ ū)) (pick .out sch.modes (Term.substL σ ū)) →
      Holds P Δ σ G → Holds P Δ σ (.call (.builtin b) ū G)
  | call {σ : Subst} {p : Ref} {ū : List Term} {G : Goal} {cs : List (List Var × Goal)}
      {c : List Var × Goal} (σ' : Subst) :
      P.predVariants p cs → c ∈ cs →
      (∀ y, Subst.zip c.1 ū y ≠ none → σ'.app y = ((Subst.zip c.1 ū).app y).subst σ) →
      Holds P Δ σ' c.2 → Holds P Δ σ G → Holds P Δ σ (.call (.user p) ū G)
  /-- v0.12: relative to the outcome of the traversal of the level below. -/
  | neg {σ : Subst} {q : PredSym} {ū : List Term} {G : Goal} :
      P.NegHolds σ q ū → Holds P Δ σ G → Holds P Δ σ (.neg q ū G)
  | agg {σ : Subst} {k : AggKind} {d : Term} {zs : List (Var × Ty)} {p : PredSym}
      {ū : List Term} {G : Goal} :
      P.AggHolds σ k d zs p ū → Holds P Δ σ G → Holds P Δ σ (.agg k d zs p ū G)

theorem Subst.zip_some_mem : ∀ {ys : List Var} {ū : List Term} {y : Var} {u : Term},
    Subst.zip ys ū y = some u → u ∈ ū
  | [], _, _, _, h => by simp [Subst.zip, Subst.empty] at h
  | _ :: _, [], _, _, h => by simp [Subst.zip, Subst.empty] at h
  | y' :: ys, u' :: ū, y, u, h => by
    simp only [Subst.zip, Subst.upd] at h
    split at h
    · cases h; exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (Subst.zip_some_mem h)

theorem Subst.zip_substL (θ : Subst) : ∀ (ys : List Var) (ū : List Term) (y : Var),
    Subst.zip ys (Term.substL θ ū) y = (Subst.zip ys ū y).map (·.subst θ)
  | [], _, _ => rfl
  | _ :: _, [], _ => rfl
  | y' :: ys, u :: ū, y => by
    simp only [Term.substL, Subst.zip, Subst.upd]
    split
    · rfl
    · exact Subst.zip_substL θ ys ū y

theorem Subst.app_erase_self (θ : Subst) (x : Var) : (θ.erase x).app x = .var x := by
  simp [Subst.app, Subst.erase]

theorem Subst.app_erase_ne (θ : Subst) {x y : Var} (h : y ≠ x) : (θ.erase x).app y = θ.app y := by
  simp [Subst.app, Subst.erase, h]

/-! ### Negated calls and aggregates under substitutions (v0.12) -/

theorem Program.NegHolds.congr {σ σ' : Subst} {q : PredSym} {ū : List Term}
    (h : P.NegHolds σ q ū) (hag : ∀ x, x ∈ Term.varsL ū → σ.app x = σ'.app x) :
    P.NegHolds σ' q ū := by
  have e : Term.substL σ ū = Term.substL σ' ū := Term.substL_congr ū hag
  rw [Program.NegHolds, ← e]; exact h

/-- An aggregate depends on the environment at its destination and its group only. -/
theorem Program.AggHolds.congr {σ σ' : Subst} {k : AggKind} {d : Term} {zs : List (Var × Ty)}
    {p : PredSym} {ū : List Term} (h : P.AggHolds σ k d zs p ū)
    (hd : ∀ x, x ∈ d.vars → σ.app x = σ'.app x)
    (hu : ∀ x, x ∈ Term.varsL ū → x ∉ zs.map Prod.fst → σ.app x = σ'.app x) :
    P.AggHolds σ' k d zs p ū := by
  obtain ⟨hgv, S, h₁, h₂⟩ := h
  have eu : Term.substL (σ.eraseL (zs.map Prod.fst)) ū =
      Term.substL (σ'.eraseL (zs.map Prod.fst)) ū := by
    refine Term.substL_congr ū (fun x hx => ?_)
    by_cases hz : x ∈ zs.map Prod.fst
    · simp [Subst.app, Subst.eraseL_mem hz]
    · simp only [Subst.app, Subst.eraseL_not_mem hz]
      exact hu x hx hz
  refine ⟨fun x hx hn => ?_, S, by rw [← eu]; exact h₁,
    by rw [← Term.subst_congr d hd]; exact h₂⟩
  rw [← hu x hx hn]; exact hgv x hx hn

/-- The atom of an aggregate under `θ` and then `σ` is the atom under their composite, where
the tuple variables are apart from the terms that `θ` puts in. -/
theorem aggAtom_comp {θ σ : Subst} {xs : List Var} {ū : List Term}
    (hap : ∀ y, y ∈ xs → ∀ z t, θ z = some t → y ∉ t.vars) :
    Term.substL (σ.eraseL xs) (Term.substL (θ.eraseL xs) ū) =
      Term.substL ((θ.comp σ).eraseL xs) ū := by
  rw [Term.substL_comp]
  refine Term.substL_congr ū (fun x _ => ?_)
  rw [Subst.app_comp]
  by_cases hz : x ∈ xs
  · simp [Subst.app, Subst.eraseL_mem hz, Term.subst]
  · have e₁ : (θ.eraseL xs).app x = θ.app x := by simp only [Subst.app, Subst.eraseL_not_mem hz]
    have e₂ : ((θ.comp σ).eraseL xs).app x = (θ.comp σ).app x := by
      simp only [Subst.app, Subst.eraseL_not_mem hz]
    rw [e₁, e₂, Subst.app_comp]
    refine Term.subst_congr _ (fun y hy => ?_)
    have hyz : y ∉ xs := by
      intro hyz
      cases hθ : θ x with
      | none =>
        rw [Subst.app, hθ] at hy
        simp [Term.vars] at hy
        exact hz (hy ▸ hyz)
      | some t =>
        rw [Subst.app, hθ] at hy
        exact hap y hyz x t hθ hy
    simp only [Subst.app, Subst.eraseL_not_mem hyz]

/-- An aggregate that holds under a composite holds, substituted, under the second part. -/
theorem Program.AggHolds.subst {σ θ : Subst} {k : AggKind} {d : Term} {zs : List (Var × Ty)}
    {p : PredSym} {ū : List Term}
    (hap : ∀ y, y ∈ zs.map Prod.fst → ∀ z t, θ z = some t → y ∉ t.vars)
    (h : P.AggHolds (θ.comp σ) k d zs p ū) :
    P.AggHolds σ k (d.subst θ) zs p (Term.substL (θ.eraseL (zs.map Prod.fst)) ū) := by
  obtain ⟨hgv, S, h₁, h₂⟩ := h
  refine ⟨fun x hx hn => ?_, S, by rw [aggAtom_comp hap]; exact h₁,
    by rw [Term.subst_comp]; exact h₂⟩
  obtain ⟨y, hy, hxy⟩ := (Term.mem_varsL_substL _).mp hx
  by_cases hyz : y ∈ zs.map Prod.fst
  · simp [Subst.app, Subst.eraseL_mem hyz, Term.vars] at hxy
    subst hxy
    exact absurd hyz hn
  · have e₁ : (θ.eraseL (zs.map Prod.fst)).app y = θ.app y := by
      simp only [Subst.app, Subst.eraseL_not_mem hyz]
    rw [e₁] at hxy
    have hg := hgv y hy hyz
    rw [Subst.app_comp] at hg
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro w hw
    have hw' : w ∈ ((θ.app y).subst σ).vars := (Term.mem_vars_subst _).mpr ⟨x, hxy, hw⟩
    rw [hg] at hw'
    cases hw'

/-- A ground proof tree depends on the substitution only at the variables of
the goal. -/
theorem Holds.congr {σ : Subst} {G : Goal} (h : Holds P Δ σ G) :
    ∀ {σ' : Subst}, (∀ x, x ∈ G.vars → σ.app x = σ'.app x) → Holds P Δ σ' G := by
  induction h with
  | nil => intro _ _; exact .nil
  | @unify σ t₁ t₂ G he _ ih =>
    intro σ' hag
    refine .unify ?_ (ih fun x hx => hag x (Goal.mem_vars_unify.2 (Or.inr (Or.inr hx))))
    rw [← Term.subst_congr t₁ (fun x hx => hag x (Goal.mem_vars_unify.2 (Or.inl hx))),
      ← Term.subst_congr t₂ (fun x hx => hag x (Goal.mem_vars_unify.2 (Or.inr (Or.inl hx))))]
    exact he
  | @ex σ x τ G v hv ht _ ih =>
    intro σ' hag
    refine .ex v hv ht (ih fun y hy => ?_)
    by_cases hyx : y = x
    · subst hyx; rw [Subst.app_upd_self, Subst.app_upd_self]
    · rw [Subst.app_upd_ne _ hyx, Subst.app_upd_ne _ hyx]
      exact hag y (Goal.mem_vars_ex.2 (Or.inr hy))
  | @builtin σ b ū G sch hb hc _ ih =>
    intro σ' hag
    have e : Term.substL σ ū = Term.substL σ' ū :=
      Term.substL_congr ū (fun x hx => hag x (Goal.mem_vars_call.2 (Or.inl hx)))
    rw [e] at hc
    exact .builtin hb hc (ih fun x hx => hag x (Goal.mem_vars_call.2 (Or.inr hx)))
  | @call σ p ū G cs c σb hcs hc hpar hbody _ _ ih =>
    intro σ' hag
    refine .call σb hcs hc (fun y hy => ?_) hbody
      (ih fun x hx => hag x (Goal.mem_vars_call.2 (Or.inr hx)))
    rw [hpar y hy]
    obtain ⟨u, hu⟩ := Option.ne_none_iff_exists'.1 hy
    rw [Subst.app_of_some hu]
    exact Term.subst_congr u (fun x hx => hag x (Goal.mem_vars_call.2
      (Or.inl (Term.mem_varsL.2 ⟨u, Subst.zip_some_mem hu, hx⟩))))
  | @neg σ q ū G hn _ ih =>
    intro σ' hag
    have e : Term.substL σ ū = Term.substL σ' ū :=
      Term.substL_congr ū (fun x hx => hag x (Goal.mem_vars_neg.2 (Or.inl hx)))
    refine .neg (by rw [Program.NegHolds, ← e]; exact hn)
      (ih fun x hx => hag x (Goal.mem_vars_neg.2 (Or.inr hx)))
  | @agg σ k d zs p ū G ha _ ih =>
    intro σ' hag
    obtain ⟨hgv, S, h₁, h₂⟩ := ha
    have eu : Term.substL (σ.eraseL (zs.map Prod.fst)) ū =
        Term.substL (σ'.eraseL (zs.map Prod.fst)) ū := by
      refine Term.substL_congr ū (fun x hx => ?_)
      by_cases hz : x ∈ zs.map Prod.fst
      · simp [Subst.app, Subst.eraseL_mem hz]
      · simp only [Subst.app, Subst.eraseL_not_mem hz]
        exact hag x (Goal.mem_vars_agg.2 (Or.inr (Or.inr (Or.inl hx))))
    have ed : d.subst σ = d.subst σ' :=
      Term.subst_congr d (fun x hx => hag x (Goal.mem_vars_agg.2 (Or.inl hx)))
    refine .agg ⟨fun x hx hn => ?_, S, by rw [← eu]; exact h₁, by rw [← ed]; exact h₂⟩
      (ih fun x hx => hag x (Goal.mem_vars_agg.2 (Or.inr (Or.inr (Or.inr hx)))))
    rw [← hag x (Goal.mem_vars_agg.2 (Or.inr (Or.inr (Or.inl hx))))]
    exact hgv x hx hn

/-- Substitution and evaluation commute, where the binders of the goal are apart
from the terms that `θ` puts in. -/
theorem Holds.of_subst : ∀ (G : Goal) {σ θ : Subst}, Holds P Δ σ (G.subst θ) →
    (∀ y, y ∈ G.bv → ∀ z t, θ z = some t → y ∉ t.vars) → Holds P Δ (θ.comp σ) G
  | .nil, _, _, _, _ => .nil
  | .unify t₁ t₂ G, σ, θ, h, hap => by
    cases h with
    | unify he hG =>
      refine .unify ?_ (Holds.of_subst G hG hap)
      rw [← Term.subst_comp, ← Term.subst_comp]
      exact he
  | .call (.builtin b) ū G, σ, θ, h, hap => by
    cases h with
    | builtin hb hc hG =>
      refine .builtin hb ?_ (Holds.of_subst G hG hap)
      rw [← Term.substL_comp]
      exact hc
  | .call (.user p) ū G, σ, θ, h, hap => by
    cases h with
    | @call _ _ _ _ cs c σb hcs hc hpar hbody hG =>
      refine .call σb hcs hc (fun y hy => ?_) hbody (Holds.of_subst G hG hap)
      have hz := Subst.zip_substL θ c.1 ū y
      obtain ⟨u, hu⟩ := Option.ne_none_iff_exists'.1 hy
      have hu' : Subst.zip c.1 (Term.substL θ ū) y = some (u.subst θ) := by rw [hz, hu]; rfl
      rw [hpar y (by rw [hu']; simp), Subst.app_of_some hu', Subst.app_of_some hu, Term.subst_comp]
  | .ex x τ G, σ, θ, h, hap => by
    cases h with
    | ex v hv ht hG =>
      refine .ex v hv ht ?_
      have ih := Holds.of_subst G hG (fun y hy z t hzt => hap y (List.mem_cons_of_mem _ hy) z t (by
        simp only [Subst.erase] at hzt
        split at hzt
        · cases hzt
        · exact hzt))
      refine Holds.congr ih (fun y _ => ?_)
      by_cases hyx : y = x
      · subst hyx
        rw [Subst.app_comp, Subst.app_erase_self, Subst.app_upd_self]
        show (σ.upd y v).app y = v
        rw [Subst.app_upd_self]
      · rw [Subst.app_comp, Subst.app_erase_ne _ hyx, Subst.app_upd_ne _ hyx, Subst.app_comp]
        refine Term.subst_congr _ (fun z hz => ?_)
        have hzx : z ≠ x := by
          intro e
          subst e
          cases hθ : θ y with
          | none =>
            rw [Subst.app, hθ] at hz
            simp [Term.vars] at hz
            exact hyx hz.symm
          | some t =>
            rw [Subst.app, hθ] at hz
            exact hap z List.mem_cons_self y t hθ hz
        exact Subst.app_upd_ne _ hzx
  | .neg q ū G, σ, θ, h, hap => by
    cases h with
    | neg hn hG =>
      refine .neg ?_ (Holds.of_subst G hG hap)
      obtain ⟨hn₁, hn₂⟩ := hn
      rw [Term.substL_comp] at hn₁ hn₂
      exact ⟨hn₁, hn₂⟩
  | .agg k d zs p ū G, σ, θ, h, hap => by
    cases h with
    | agg ha hG =>
      refine .agg ?_ (Holds.of_subst G hG (fun y hy => hap y (List.mem_append_right _ hy)))
      obtain ⟨hgv, S, h₁, h₂⟩ := ha
      have eu : Term.substL (σ.eraseL (zs.map Prod.fst))
            (Term.substL (θ.eraseL (zs.map Prod.fst)) ū) =
          Term.substL ((θ.comp σ).eraseL (zs.map Prod.fst)) ū := by
        rw [Term.substL_comp]
        refine Term.substL_congr ū (fun x _ => ?_)
        rw [Subst.app_comp]
        by_cases hz : x ∈ zs.map Prod.fst
        · simp [Subst.app, Subst.eraseL_mem hz, Term.subst]
        · have e₁ : (θ.eraseL (zs.map Prod.fst)).app x = θ.app x := by
            simp only [Subst.app, Subst.eraseL_not_mem hz]
          have e₂ : ((θ.comp σ).eraseL (zs.map Prod.fst)).app x = (θ.comp σ).app x := by
            simp only [Subst.app, Subst.eraseL_not_mem hz]
          rw [e₁, e₂, Subst.app_comp]
          refine Term.subst_congr _ (fun y hy => ?_)
          have hyz : y ∉ zs.map Prod.fst := by
            intro hyz
            cases hθ : θ x with
            | none =>
              rw [Subst.app, hθ] at hy
              simp [Term.vars] at hy
              exact hz (hy ▸ hyz)
            | some t =>
              rw [Subst.app, hθ] at hy
              exact hap y (List.mem_append_left _ hyz) x t hθ hy
          simp only [Subst.app, Subst.eraseL_not_mem hyz]
      refine ⟨fun x hx hn => ?_, S, by rw [← eu]; exact h₁, by rw [← Term.subst_comp]; exact h₂⟩
      rw [Subst.app_comp]
      apply List.eq_nil_iff_forall_not_mem.mpr
      intro y hy
      obtain ⟨w, hw, hyw⟩ := (Term.mem_vars_subst _).mp hy
      have hwz : w ∉ zs.map Prod.fst := by
        intro hwz
        cases hθ : θ x with
        | none =>
          rw [Subst.app, hθ] at hw
          simp [Term.vars] at hw
          exact hn (hw ▸ hwz)
        | some t =>
          rw [Subst.app, hθ] at hw
          exact hap w (List.mem_append_left _ hwz) x t hθ hw
      have hwu : w ∈ Term.varsL (Term.substL (θ.eraseL (zs.map Prod.fst)) ū) := by
        refine (Term.mem_varsL_substL _).mpr ⟨x, hx, ?_⟩
        simp only [Subst.app, Subst.eraseL_not_mem hn]
        exact hw
      rw [hgv w hwu hwz] at hyw
      cases hyw

/-- A threaded goal holds when both parts do, where the binders of the first are
apart from the second. -/
theorem Holds.thread : ∀ (A : Goal) {σ : Subst} {B : Goal}, Holds P Δ σ (A ▹ₚ B) →
    (∀ y, y ∈ A.bv → y ∉ B.vars) → Holds P Δ σ A ∧ Holds P Δ σ B
  | .nil, _, _, h, _ => ⟨.nil, h⟩
  | .unify t₁ t₂ A, σ, B, h, hap => by
    cases h with
    | unify he h' =>
      obtain ⟨h₁, h₂⟩ := Holds.thread A h' hap
      exact ⟨.unify he h₁, h₂⟩
  | .call (.builtin b) ū A, σ, B, h, hap => by
    cases h with
    | builtin hb hc h' =>
      obtain ⟨h₁, h₂⟩ := Holds.thread A h' hap
      exact ⟨.builtin hb hc h₁, h₂⟩
  | .call (.user p) ū A, σ, B, h, hap => by
    cases h with
    | call σb hcs hc hpar hbody h' =>
      obtain ⟨h₁, h₂⟩ := Holds.thread A h' hap
      exact ⟨.call σb hcs hc hpar hbody h₁, h₂⟩
  | .ex x τ A, σ, B, h, hap => by
    cases h with
    | ex v hv ht h' =>
      obtain ⟨h₁, h₂⟩ := Holds.thread A h' (fun y hy => hap y (List.mem_cons_of_mem _ hy))
      refine ⟨.ex v hv ht h₁, Holds.congr h₂ (fun y hy => ?_)⟩
      have hyx : y ≠ x := fun e => hap x List.mem_cons_self (e ▸ hy)
      exact Subst.app_upd_ne _ hyx
  | .neg q ū A, σ, B, h, hap => by
    cases h with
    | neg hn h' =>
      obtain ⟨h₁, h₂⟩ := Holds.thread A h' hap
      exact ⟨.neg hn h₁, h₂⟩
  | .agg k d zs p ū A, σ, B, h, hap => by
    cases h with
    | agg ha h' =>
      obtain ⟨h₁, h₂⟩ := Holds.thread A h' (fun y hy => hap y (List.mem_append_right _ hy))
      exact ⟨.agg ha h₁, h₂⟩

/-- The equations that S-BUILTIN puts in front, of a completion as long as the
outputs. -/
theorem Holds.eqs {σ : Subst} {G : Goal} : ∀ (ts ws : List Term), ts.length = ws.length →
    Holds P Δ σ (Goal.eqs ts ws G) → Term.substL σ ts = Term.substL σ ws ∧ Holds P Δ σ G
  | [], [], _, h => ⟨rfl, h⟩
  | t :: ts, w :: ws, e, h => by
    cases h with
    | unify he h' =>
      obtain ⟨h₁, h₂⟩ := Holds.eqs ts ws (by simpa using e) h'
      exact ⟨by simp only [Term.substL]; rw [he, h₁], h₂⟩
  | [], _ :: _, e, _ => by simp at e
  | _ :: _, [], e, _ => by simp at e

theorem pick_substL (θ : Subst) (m : IO) : ∀ (ms : List IO) (ū : List Term),
    pick m ms (Term.substL θ ū) = Term.substL θ (pick m ms ū)
  | [], _ => by simp [pick, Term.substL]
  | _ :: _, [] => by simp [pick, Term.substL]
  | m' :: ms, u :: ū => by
    simp only [Term.substL, pick]
    split
    · simp only [Term.substL, pick_substL θ m ms ū]
    · exact pick_substL θ m ms ū

theorem pick_length {α β : Type} (m : IO) : ∀ (ms : List IO) (as : List α) (bs : List β),
    as.length = bs.length → (pick m ms as).length = (pick m ms bs).length
  | [], _, _, _ => by simp [pick]
  | _ :: _, [], [], _ => by simp [pick]
  | _ :: _, [], _ :: _, e => by simp at e
  | _ :: _, _ :: _, [], e => by simp at e
  | m' :: ms, a :: as, b :: bs, e => by
    simp only [pick]
    split
    · simp only [List.length_cons]
      rw [pick_length m ms as bs (by simpa using e)]
    · exact pick_length m ms as bs (by simpa using e)

theorem QArgs.length_eq {D : Decls} {Γ : Ctx} {sig : List (IO × Ty)} {ū : List Term}
    (h : QArgs D Δ Γ sig ū) : sig.length = ū.length := by
  induction h with
  | nil => rfl
  | cons _ _ _ ih => simp [ih]

/-- The binders of a well-moded goal are apart from an equation at its head. -/
theorem WM.unifyApart {D : Decls} {ts : List Term} {t₁ t₂ : Term} {G : Goal}
    (h : WM D Δ ts τs (.unify t₁ t₂ G)) : ∀ x, x ∈ G.bv → x ∉ Term.varsL [t₁] ++ Term.varsL [t₂] := by
  intro x hx hmem
  obtain ⟨O, Γ, _, hty, _⟩ := h
  cases hty with
  | unify h₁ h₂ hrest =>
    have hfresh := hrest.bv_fresh x hx
    have hdom : Γ x ≠ none := by
      simp only [Term.varsL, List.append_nil, List.mem_append] at hmem
      rcases hmem with hm | hm
      · exact h₁.vars_dom x hm
      · exact h₂.vars_dom x hm
    apply hdom
    unfold Ctx.markEq at hfresh
    split at hfresh
    · exact Ctx.mark_eq_none.mp hfresh
    · exact hfresh

/-- The arguments of a well-moded built-in call are as many as the positions of
its schema. -/
theorem WM.builtin_length {D : Decls} {ts : List Term} {b : Sym} {ū : List Term} {G : Goal}
    {sch : Schema} (h : WM D Δ ts τs (.call (.builtin b) ū G)) (hsch : D.builtinSig b = some sch) :
    ū.length = sch.length := by
  obtain ⟨O, Γ, _, hG, _, _⟩ := h
  cases hG with
  | call hq _ =>
    obtain ⟨sig, hs, ha, _⟩ := hq
    obtain ⟨sch', hsch', s, _, rfl⟩ := hs
    rw [hsch] at hsch'
    cases hsch'
    rw [← ha.length_eq]
    simp [Schema.inst]

/-- **Lemma 5(e3).** On a path to a success leaf, the goal of every step holds
under the composite of the unifiers of the steps from there on: its equations
hold syntactically, the witness of each `∃` is the final instance of the
variable its S-EXISTS step chose, a value of the binder's type, its built-in
atoms are in their interpretations, and each call of a declared predicate is
the head of an instance of the clause variant its S-CALL step selected, whose
body holds in turn.

The proof tree is over a program `P'` that has the declarations, variants and built-ins of
`P` and may decide negated calls and aggregates otherwise: at each well-typed negated call
and aggregate the path passes, `hneg` and `hagg` say that `P'` decides as the path did. With
`P' = P` this is `lemma5_e3`; with the outcomes read in an interpretation it gives the
soundness of Theorem 5 for the perfect model (`Theorem5Perfect.lean`). -/
theorem lemma5_e3_with (hP : P.Ok) (hI : P.InterpGround) {P' : Program} (hD : P'.D = P.D)
    (hv : ∀ p cs, P.predVariants p cs → P'.predVariants p cs) (hint : P'.interp = P.interp)
    {root : HBranch}
    (hneg : ∀ {Γ Γ₁ : Ctx} {r : List Term} {h : List (Term × Ty)} {q : PredSym} {ū : List Term}
      {G : Goal}, Star (HChild P) root (r, h, .neg q ū G) → Query P.D Δ Γ q ū Γ₁ →
      Term.varsL ū = [] → P.negates q ū = .exhausted → P'.negates q ū = .exhausted)
    (hagg : ∀ {Γ Γ₁ : Ctx} {r : List Term} {h : List (Term × Ty)} {k : AggKind} {d : Term}
      {zs : List (Var × Ty)} {q : PredSym} {ū : List Term} {G : Goal}
      {S : List (List Term)} {v : Term}, Star (HChild P) root (r, h, .agg k d zs q ū G) →
      Query P.D Δ (Γ.extL zs) q ū Γ₁ → (zs.map Prod.fst).Nodup →
      (∀ z, z ∈ zs → Γ z.1 = none) → (∀ z, z ∈ zs → Γ₁.isG z.1 = true) →
      (∀ x, x ∈ Term.varsL ū → x ∈ zs.map Prod.fst) →
      P.collects q (canonAtom (zs.map Prod.fst) ū) zs.length = .exhausted S →
      P.aggregate k S = some v → ∃ S', P'.collects q (canonAtom (zs.map Prod.fst) ū)
        zs.length = .exhausted S' ∧ P'.aggregate k S' = some v)
    {b : HBranch} {us : List Subst} {b' : HBranch} (hp : HPath P b us b') :
    Star (HChild P) root b → b'.2.2 = .nil → WellModedH P.D Δ τs b →
      Holds P' Δ (finSubst us) b.2.2 := by
  have hC : P'.Completes = P.Completes := by
    funext b sch vin wout
    simp only [Program.Completes, hint]
  induction hp with
  | nil => intro _ hleaf _; rw [hleaf]; exact .nil
  | @unify r h t₁ t₂ G η us b' hη hp' ih =>
    intro hst hleaf hwm
    have hwm' := lemma5_e1_step' hP hwm (HChild.unify hη)
    have ih' := ih (hst.tail (HChild.unify hη)) hleaf hwm'
    show Holds P' Δ (η.comp (finSubst us)) (.unify t₁ t₂ G)
    refine .unify ?_ (Holds.of_subst G ih' (fun y hy z t hzt hyt => ?_))
    · rw [← Term.subst_comp, ← Term.subst_comp, IsMgu.unif_single hη]
    · have hap := WM.unifyApart (D := P.D) hwm y hy
      exact hap ((hη.rng z t hzt y hyt).1.elim (fun m => List.mem_append_left _ m)
        (fun m => List.mem_append_right _ m))
  | @step b₀ b₁ us b' hc hn hp' ih =>
    intro hst hleaf hwm
    have hwm' := lemma5_e1_step' hP hwm hc
    have ih' := ih (hst.tail hc) hleaf hwm'
    cases hc with
    | unify => exact absurd rfl (hn _ _ _)
    | @ex r h x τ G x' h₁ h₂ h₃ h₄ =>
      obtain ⟨_, hground, htyped⟩ := lemma5_e2_intro hP hwm' hp' hleaf
      refine .ex ((Term.var x').subst _) hground (by rw [hD]; exact htyped) ?_
      have h₅ := Holds.of_subst G ih' (fun y hy z t hzt hyt => by
        simp only [Subst.single] at hzt
        split at hzt
        · cases hzt
          simp only [Term.vars, List.mem_singleton] at hyt
          subst hyt
          exact h₄ (Goal.mem_vars_of_mem_bv hy)
        · cases hzt)
      refine Holds.congr h₅ (fun y _ => ?_)
      rw [Subst.app_comp]
      by_cases hyx : y = x
      · subst hyx
        rw [Subst.app_upd_self]
        simp [Subst.app, Subst.single]
      · rw [Subst.app_upd_ne _ hyx]
        simp [Subst.app, Subst.single, hyx, Term.subst]
    | @call r h p ū G cs c h₁ h₂ h₃ =>
      have hfr := h₂ c h₃
      have hfG : ∀ x, x ∈ c.1 → x ∉ G.vars := fun x hx hG =>
        hfr x (List.mem_append_left _ hx) (List.mem_append_right _ hG)
      have hfu : ∀ x, x ∈ c.2.vars → x ∉ Term.varsL ū := fun x hx hu =>
        hfr x (List.mem_append_right _ hx) (List.mem_append_left _ (List.mem_append_right _ hu))
      have hfcG : ∀ x, x ∈ c.2.vars → x ∉ G.vars := fun x hx hG =>
        hfr x (List.mem_append_right _ hx) (List.mem_append_right _ hG)
      have e₁ : (c.2 ▹ₚ G).subst (Subst.zip c.1 ū) = (c.2.subst (Subst.zip c.1 ū)) ▹ₚ G := by
        refine Goal.thread_subst G c.2 _ (fun θ' hθ' => Goal.subst_eq_self G θ' (fun x hx => ?_))
        cases hθ : θ' x with
        | none => rfl
        | some t =>
          exact absurd hx (hfG x (Subst.zip_dom c.1 ū x (hθ' x (by rw [hθ]; simp))))
      have ih'' : Holds P' Δ (finSubst us) ((c.2.subst (Subst.zip c.1 ū)) ▹ₚ G) := by
        rw [← e₁]; exact ih'
      obtain ⟨hA, hB⟩ := Holds.thread _ ih'' (fun y hy => by
        rw [Goal.bv_subst] at hy
        exact hfcG y (Goal.mem_vars_of_mem_bv hy))
      have hbody := Holds.of_subst c.2 hA (fun y hy z t hzt hyt => by
        exact hfu y (Goal.mem_vars_of_mem_bv hy)
          (Term.mem_varsL.2 ⟨t, Subst.zip_some_mem hzt, hyt⟩))
      exact .call _ (hv _ _ h₁) h₃ (fun y _ => Subst.app_comp _ _ y) hbody hB
    | @builtin r h b ū G sch wout h₁ h₂ h₃ =>
      have hground := completions_ground hP.builtins hI h₁ h₃
      have hcomp := ((hP.builtins b sch h₁).complete _ wout).1 h₃
      obtain ⟨tup, _, htl, _, hto⟩ := id hcomp
      have hlen : (pick .out sch.modes ū).length = wout.length := by
        rw [← hto]
        refine pick_length .out sch.modes ū tup ?_
        rw [htl, WM.builtin_length (hwm : WM P.D Δ (r ++ h.map Prod.fst) (τs ++ h.map Prod.snd) _) h₁]
      obtain ⟨heq, hG⟩ := Holds.eqs _ _ hlen ih'
      refine .builtin (by rw [hD]; exact h₁) ?_ hG
      rw [hC]
      rw [pick_substL, pick_substL, heq, Term.substL_eq_self (by simp [h₂]),
        Term.substL_eq_self (by simp [hground])]
      exact hcomp
    -- A divergent node: the path stays at the same goal.
    | notDiv => exact ih'
    | aggDiv => exact ih'
    -- The path supplies the outcome of the sub-search: exhausted, without an answer.
    | notNo h₁ h₂ =>
      obtain ⟨_, _, _, ht, _, _⟩ := hwm
      cases ht with
      | neg hq _ _ =>
        refine .neg ⟨?_, ?_⟩ ih'
        · rw [Term.substL_eq_self (fun x hx => by rw [h₁] at hx; cases hx)]; exact h₁
        · rw [Term.substL_eq_self (fun x hx => by rw [h₁] at hx; cases hx)]
          exact hneg hst hq h₁ h₂
    -- Exhausted with the tuples `S`, and the equation with `agg(S)` holds below.
    | @aggVal r h k d zs p ū G S v h₁ h₂ h₃ h₄ =>
      obtain ⟨_, _, _, ht, _, _⟩ := hwm
      cases ht with
      | agg hfr hnd hq _ htg _ _ _ =>
        obtain ⟨S', h₂', h₃'⟩ := hagg hst hq hnd hfr htg h₁ h₂ h₃
        cases ih' with
        | unify he hG =>
          refine .agg ⟨fun x hx hn => absurd (h₁ x hx) hn, S', ?_, ?_⟩ hG
          · rw [Term.substL_eq_self (fun x hx => Subst.eraseL_mem (h₁ x hx))]; exact h₂'
          · rw [he, Term.subst_eq_self (fun x hx => by rw [h₄] at hx; cases hx)]; exact h₃'

/-- **Lemma 5(e3)**, with the negated calls and aggregates read in the outcomes the program
supplies. -/
theorem lemma5_e3 (hP : P.Ok) (hI : P.InterpGround) {b : HBranch} {us : List Subst}
    {b' : HBranch} (hp : HPath P b us b') :
    b'.2.2 = .nil → WellModedH P.D Δ τs b → Holds P Δ (finSubst us) b.2.2 :=
  lemma5_e3_with hP hI rfl (fun _ _ h => h) rfl (root := b) (fun _ _ _ h => h)
    (fun _ _ _ _ _ _ h₂ h₃ => ⟨_, h₂, h₃⟩) hp .refl

/-- A proof tree of a single call under `σ` is one of the call with its actuals
under `σ`. -/
theorem Holds.answer {σ : Subst} {p : PredSym} {ū : List Term} (h : Holds P Δ σ (.call p ū .nil)) :
    Holds P Δ Subst.empty (.call p (Term.substL σ ū) .nil) := by
  cases p with
  | builtin b =>
    cases h with
    | builtin hb hc _ =>
      refine .builtin hb ?_ .nil
      rw [Term.substL_empty]
      exact hc
  | user p =>
    cases h with
    | @call _ _ _ _ cs c σb hcs hc hpar hbody _ =>
      refine .call σb hcs hc (fun y hy => ?_) hbody .nil
      have hz := Subst.zip_substL σ c.1 ū y
      cases hu : Subst.zip c.1 ū y with
      | none => rw [hz, hu] at hy; exact absurd rfl hy
      | some u =>
        have hu' : Subst.zip c.1 (Term.substL σ ū) y = some (u.subst σ) := by rw [hz, hu]; rfl
        rw [hpar y (by rw [hu]; simp), Subst.app_of_some hu', Subst.app_of_some hu, Term.subst_empty]

/-- **Lemma 5(e3) at the query.** A path from the root `⟨tup(ū) ; h₀ ; p(ū)⟩` to a
success leaf `⟨r ; h ; 0⟩` makes the answer `r` variable-free, the final instance
of `ū`, and `p(r)` has a ground proof tree. -/
theorem lemma5_e3_answer (hP : P.Ok) (hI : P.InterpGround) {p : PredSym} {ū : List Term}
    {h₀ : List (Term × Ty)} (hroot : WellModedH P.D Δ τs (ū, h₀, .call p ū .nil)) {us : List Subst}
    {b' : HBranch} (hp : HPath P (ū, h₀, .call p ū .nil) us b') (hleaf : b'.2.2 = .nil) :
    (∀ z, z ∉ Term.varsL b'.1) ∧ b'.1 = Term.substL (finSubst us) ū ∧
      Holds P Δ Subst.empty (.call p b'.1 .nil) := by
  have hr := hp.history.2
  have hground : ∀ z, z ∉ Term.varsL b'.1 := by
    obtain ⟨r', h', G'⟩ := b'
    simp only at hleaf
    subst hleaf
    exact (lemma5_e2 (lemma5_e1' hP hroot hp.toStar)).1
  refine ⟨hground, hr, ?_⟩
  rw [hr]
  exact (lemma5_e3 hP hI hp hleaf hroot).answer

end StreamLog
