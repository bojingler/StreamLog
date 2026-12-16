/-
StreamLog v0.11, §3.4 and §4.3: Theorem 5(a) and (b) on the ordered search tree `𝒯(p(ū))`.

Soundness (`Theorem5.lean`) and completeness (`Completeness.lean`) are proved on paths with
history (`Star (HChild P)`), the form Lemma 5(e) works in. The search tree of §3.4, on which
Lemma 8 and Lemma 6(c) speak, has its nodes by paths (`Node`, each step one successor of
an S-rule, `Child`). The two are the same paths:

* every step with history is a step of the tree (`HChild.child`), whose freshness premises
  include those of the S-rule (`Star.node`);
* every node of the tree is the end of a path with history (`Node.hpath`): in a well-moded
  branch every variable of the history occurs in the goal (`WM.vars_goal`: an obligation
  that is not ground in the all-`ᵘ` context of Lemma 5 must still be grounded by the goal,
  `PTyped.obl_vars`), so a variable fresh for the branch is fresh for its history.

So (`theorem5_a_tree`) every success leaf of `𝒯(p(ū))` has a ground answer `r` with `p(r)`
in the model, and (`theorem5_b_tree`) for every `γ` under which `p(ū)` has a ground proof
there is a success leaf whose answer substitution `η` gives `ūη = ūγ`
(`theorem5_answers`: the answers are exactly the instances in the model).
-/
import StreamLog.Completeness
import StreamLog.Traverse

namespace StreamLog

variable {P : Program} {cls : Sym → List (List Var × Goal)}

/-! ### Steps with history are steps of the tree -/

theorem HChild.child {b b' : HBranch} (hc : HChild P b b') :
    ∃ i, Child P (b.1, b.2.2) i (b'.1, b'.2.2) := by
  cases hc with
  | unify hη => exact ⟨0, _, SStep.unify (Ξ := []) hη, rfl⟩
  | ex h₁ _ h₃ h₄ => exact ⟨0, _, SStep.ex (Ξ := []) h₁ h₃ h₄, rfl⟩
  | @call r h p ū G cs c hpv happ hc =>
    obtain ⟨i, hi, hci⟩ := List.getElem_of_mem hc
    refine ⟨i, _, SStep.call (Ξ := []) hpv (fun c' hc' z hz hzl => happ c' hc' z hz ?_), ?_⟩
    · simp only [List.mem_append] at hzl ⊢
      rcases hzl with (h1 | h2) | h3
      · exact Or.inl (Or.inl (Or.inl h1))
      · exact Or.inl (Or.inr h2)
      · exact Or.inr h3
    · simp [List.getElem?_map, List.getElem?_eq_getElem hi, hci]
  | builtin hb hin hw =>
    obtain ⟨i, hi, hwi⟩ := List.getElem_of_mem hw
    exact ⟨i, _, SStep.builtin (Ξ := []) hb hin,
      by simp [List.getElem?_map, List.getElem?_eq_getElem hi, hwi]⟩
  | notNo h₁ h₂ => exact ⟨0, _, SStep.notNo (Ξ := []) h₁ h₂, rfl⟩
  | notDiv h₁ h₂ => exact ⟨0, _, SStep.notDiv (Ξ := []) h₁ h₂, rfl⟩
  | aggVal h₁ h₂ h₃ h₄ => exact ⟨0, _, SStep.aggVal (Ξ := []) h₁ h₂ h₃ h₄, rfl⟩
  | aggDiv h₁ h₂ => exact ⟨0, _, SStep.aggDiv (Ξ := []) h₁ h₂, rfl⟩

/-- A path with history is a path of the tree. -/
theorem Star.node {root b : HBranch} (h : Star (HChild P) root b) :
    ∃ π, Node P (root.1, root.2.2) π (b.1, b.2.2) := by
  induction h with
  | refl => exact ⟨[], .root⟩
  | tail _ hc ih =>
    obtain ⟨π, hn⟩ := ih
    obtain ⟨i, hi⟩ := HChild.child hc
    exact ⟨π ++ [i], .child hn hi⟩

/-! ### Nodes of the tree are ends of paths with history -/

theorem qOuts_sub : ∀ (sig : List (IO × Ty)) (ū : List Term) (t : Term), t ∈ qOuts sig ū → t ∈ ū
  | [], _, _, h => by simp [qOuts] at h
  | (m, _) :: _, [], _, h => by cases m <;> simp [qOuts] at h
  | (.out, _) :: sig, u :: ū, t, h => by
    simp only [qOuts, List.mem_cons] at h
    rcases h with rfl | h
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (qOuts_sub sig ū t h)
  | (.inp, _) :: sig, _ :: ū, t, h => List.mem_cons_of_mem _ (qOuts_sub sig ū t h)

/-- An obligation that is not ground occurs in the goal: only the goal can ground it. -/
theorem PTyped.obl_vars {D : Decls} {Δ : NCtx} {O : VSet} {Γ : Ctx} {G : Goal}
    (h : PTyped D Δ O Γ G) : ∀ x, O x → Γ.isG x = false → x ∈ G.vars := by
  induction h with
  | nil hO => intro x hx hg; rw [hO x hx] at hg; cases hg
  | @unify O Γ t₁ t₂ τ G _ _ _ ih =>
    intro x hx hg
    by_cases hm : (Γ.markEq t₁ t₂).isG x = true
    · unfold Ctx.markEq at hm
      split at hm
      · rcases Ctx.isG_mark.mp hm with h' | ⟨h', _⟩
        · rw [h'] at hg; cases hg
        · rcases List.mem_append.1 h' with h' | h'
          · exact Goal.mem_vars_unify.2 (Or.inl h')
          · exact Goal.mem_vars_unify.2 (Or.inr (Or.inl h'))
      · rw [hm] at hg; cases hg
    · exact Goal.mem_vars_unify.2 (Or.inr (Or.inr (ih x hx (by simpa using hm))))
  | @call O Γ Γ₁ p ū G hq _ ih =>
    intro x hx hg
    obtain ⟨sig, _, _, rfl⟩ := hq
    by_cases hm : (Γ.mark (Term.varsL (qOuts sig ū))).isG x = true
    · rcases Ctx.isG_mark.mp hm with h' | ⟨h', _⟩
      · rw [h'] at hg; cases hg
      · obtain ⟨t, ht, hxt⟩ := Term.mem_varsL.1 h'
        exact Goal.mem_vars_call.2 (Or.inl (Term.mem_varsL.2 ⟨t, qOuts_sub sig ū t ht, hxt⟩))
    · exact Goal.mem_vars_call.2 (Or.inr (ih x hx (by simpa using hm)))
  | @ex O Γ x₀ τ G _ _ ih =>
    intro x hx hg
    by_cases e : x = x₀
    · exact Goal.mem_vars_ex.2 (Or.inl e)
    · refine Goal.mem_vars_ex.2 (Or.inr (ih x (Or.inl hx) ?_))
      simpa [Ctx.isG, Ctx.ext, e] using hg
  | neg _ _ _ ih =>
    intro x hx hg
    exact Goal.mem_vars_neg.2 (Or.inr (ih x hx hg))
  | @agg O Γ Γ₁ k d zs p ū G τ _ _ _ _ _ _ _ _ ih =>
    intro x hx hg
    by_cases hm : (Γ.mark d.vars).isG x = true
    · rcases Ctx.isG_mark.mp hm with h' | ⟨h', _⟩
      · rw [h'] at hg; cases hg
      · exact Goal.mem_vars_agg.2 (Or.inl h')
    · exact Goal.mem_vars_agg.2 (Or.inr (Or.inr (Or.inr (ih x hx (by simpa using hm)))))

/-- In a well-moded branch every variable of its terms occurs in its goal. -/
theorem WM.vars_goal {D : Decls} {Δ : NCtx} {ts : List Term} {τs : List Ty} {G : Goal}
    (h : WM D Δ ts τs G) : ∀ x, x ∈ Term.varsL ts → x ∈ G.vars := by
  obtain ⟨O, Γ, hU, hG, _, hO⟩ := h
  intro x hx
  refine hG.obl_vars x (hO x hx) ?_
  cases e : Γ x with
  | none => simp [Ctx.isG, e]
  | some p =>
    obtain ⟨τ, m⟩ := p
    have := hU x τ m e
    subst this
    simp [Ctx.isG, e]

/-- The successor at index `i` of a list of one branch per element. -/
theorem getElem?_map_append_nil {α β : Type} {f : α → β} {l : List α} {i : Nat} {b : β}
    (h : (l.map f ++ [])[i]? = some b) : ∃ a, a ∈ l ∧ b = f a := by
  rw [List.append_nil, List.getElem?_map] at h
  obtain ⟨a, ha, rfl⟩ := Option.map_eq_some_iff.1 h
  exact ⟨a, List.mem_of_getElem? ha, rfl⟩

/-- **Every node of the search tree is the end of a path with history** from the root
with the query's history, the root well-moded. -/
theorem Node.hpath (hP : P.Ok) {Δ : NCtx} {τs : List Ty} {ū : List Term} {h₀ : List (Term × Ty)}
    {G₀ : Goal} (hroot : WellModedH P.D Δ τs (ū, h₀, G₀)) :
    ∀ {π : List Nat} {b : Branch}, Node P (ū, G₀) π b →
      ∃ h, Star (HChild P) (ū, h₀, G₀) (b.1, h, b.2) := by
  intro π b hn
  induction hn with
  | root => exact ⟨h₀, .refl⟩
  | @child π b i b' _ hc ih =>
    obtain ⟨h, hp⟩ := ih
    have hwm := lemma5_e1' hP hroot hp
    have hvars : ∀ x, x ∈ Term.varsL (h.map Prod.fst) → x ∈ b.2.vars := fun x hx =>
      WM.vars_goal hwm x (Term.mem_varsL_append.mpr (Or.inr hx))
    obtain ⟨Ξ', hs, hi⟩ := hc
    obtain ⟨r, G⟩ := b
    cases hs with
    | unify hη =>
      cases i with
      | zero =>
        simp only [List.getElem?_cons_zero, Option.some.injEq] at hi
        subst hi
        exact ⟨_, hp.tail (HChild.unify hη)⟩
      | succ k => simp at hi
    | fail _ => simp at hi
    | @ex _ x τ G' _ x' h₁ h₂ h₃ =>
      cases i with
      | zero =>
        simp only [List.getElem?_cons_zero, Option.some.injEq] at hi
        subst hi
        refine ⟨_, hp.tail (HChild.ex h₁ (fun hx => ?_) h₂ h₃)⟩
        rcases Goal.mem_vars_ex.1 (hvars x' hx) with e | e
        · exact h₂ e
        · exact h₃ e
      | succ k => simp at hi
    | @call _ p ū G' _ cs hpv happ =>
      obtain ⟨c, hc, rfl⟩ := getElem?_map_append_nil hi
      refine ⟨h, hp.tail (HChild.call hpv (fun c' hc' z hz hzl => ?_) hc)⟩
      simp only [List.mem_append] at hzl
      rcases hzl with ((h1 | h2) | h3) | h4
      · exact happ c' hc' z hz (List.mem_append.2 (Or.inl (List.mem_append.2 (Or.inl h1))))
      · rcases Goal.mem_vars_call.1 (hvars z h2) with e | e
        · exact happ c' hc' z hz (List.mem_append.2 (Or.inl (List.mem_append.2 (Or.inr e))))
        · exact happ c' hc' z hz (List.mem_append.2 (Or.inr e))
      · exact happ c' hc' z hz (List.mem_append.2 (Or.inl (List.mem_append.2 (Or.inr h3))))
      · exact happ c' hc' z hz (List.mem_append.2 (Or.inr h4))
    | builtin hb hin =>
      obtain ⟨w, hw, rfl⟩ := getElem?_map_append_nil hi
      exact ⟨h, hp.tail (HChild.builtin hb hin hw)⟩
    | notYes _ _ => simp at hi
    | aggNone _ _ _ => simp at hi
    | notNo h₁ h₂ =>
      cases i with
      | zero =>
        simp only [List.getElem?_cons_zero, Option.some.injEq] at hi
        subst hi
        exact ⟨_, hp.tail (HChild.notNo h₁ h₂)⟩
      | succ k => simp at hi
    | notDiv h₁ h₂ =>
      cases i with
      | zero =>
        simp only [List.getElem?_cons_zero, Option.some.injEq] at hi
        subst hi
        exact ⟨_, hp.tail (HChild.notDiv h₁ h₂)⟩
      | succ k => simp at hi
    | aggVal h₁ h₂ h₃ h₄ =>
      cases i with
      | zero =>
        simp only [List.getElem?_cons_zero, Option.some.injEq] at hi
        subst hi
        exact ⟨_, hp.tail (HChild.aggVal h₁ h₂ h₃ h₄)⟩
      | succ k => simp at hi
    | aggDiv h₁ h₂ =>
      cases i with
      | zero =>
        simp only [List.getElem?_cons_zero, Option.some.injEq] at hi
        subst hi
        exact ⟨_, hp.tail (HChild.aggDiv h₁ h₂)⟩
      | succ k => simp at hi

/-! ### Theorem 5(a) and (b) on the tree -/

/-- **Theorem 5(a) on the search tree.** Every success leaf of `𝒯(p(ū))` has a ground
answer `r`, and `p(r)` is derived by ground instances of the clauses as written. -/
theorem theorem5_a_tree (hP : P.OkC cls) (hI : P.InterpGround) {Δ : NCtx} {τs : List Ty}
    {p : PredSym} {ū : List Term} {h₀ : List (Term × Ty)}
    (hroot : WellModedH P.D Δ τs (ū, h₀, .call p ū .nil)) {π : List Nat} {r : List Term}
    (hn : Node P (rootBranch p ū) π (r, .nil)) :
    (∀ z, z ∉ Term.varsL r) ∧ Derives P cls (WVal P Δ) Subst.empty (.call p r .nil) := by
  obtain ⟨h, hp⟩ := Node.hpath hP.ok hroot hn
  obtain ⟨us, hpath⟩ := HPath.of_star hp
  obtain ⟨hg, _, hd⟩ := theorem5_a hP hI hroot hpath rfl
  exact ⟨hg, hd⟩

/-- **Theorem 5(a), for an answer substitution**: if `η` is the answer of a success leaf,
the instance `p(ū)η` is derived by ground instances of the clauses. -/
theorem theorem5_a_answer (hP : P.OkC cls) (hI : P.InterpGround) {Δ : NCtx} {τs : List Ty}
    {p : PredSym} {ū : List Term} {h₀ : List (Term × Ty)}
    (hroot : WellModedH P.D Δ τs (ū, h₀, .call p ū .nil)) {π : List Nat} {η : Subst}
    (ha : AnswerAt P (rootBranch p ū) ū π η) :
    Derives P cls (WVal P Δ) Subst.empty (.call p (Term.substL η ū) .nil) := by
  obtain ⟨r, hn, hη⟩ := ha
  obtain ⟨hg, hd⟩ := theorem5_a_tree hP hI hroot hn
  rw [hη.unif, Term.substL_of_ground hg]
  exact hd

/-- **Theorem 5(b) on the search tree.** For every `γ` under which `p(ū)` has a ground
proof, a success leaf of `𝒯(p(ū))` has an answer substitution `η` with `ūη = ūγ`. -/
theorem theorem5_b_tree (hP : P.OkC cls) (hI : P.InterpGround)
    (hvar : ∀ p cs, P.predVariants p cs ↔ clauseVariants P.D cls p cs)
    {Δ : NCtx} {τs : List Ty} {p : PredSym} {ū : List Term} {h₀ : List (Term × Ty)}
    (hroot : WellModedH P.D Δ τs (ū, h₀, .call p ū .nil)) {γ : Subst}
    (hγ : Derives P cls (WVal P Δ) γ (.call p ū .nil)) :
    ∃ π η, AnswerAt P (rootBranch p ū) ū π η ∧ Term.substL η ū = Term.substL γ ū := by
  obtain ⟨b', hp, hnil, hr⟩ := theorem5_b_clauses hP hI hvar hroot hγ
  obtain ⟨us, hpath⟩ := HPath.of_star hp
  have hground : ∀ z, z ∉ Term.varsL (Term.substL γ ū) := by
    rw [← hr]
    exact (theorem5_a hP hI hroot hpath hnil).1
  obtain ⟨π, hn⟩ := Star.node hp
  rw [hnil, hr] at hn
  obtain ⟨η, hη⟩ := exists_mgu (ts := ū) (us := Term.substL γ ū)
    ⟨γ, by rw [Term.substL_of_ground hground]⟩
  refine ⟨π, η, ⟨_, hn, hη⟩, ?_⟩
  rw [hη.unif, Term.substL_of_ground hground]

/-! ### Theorem 5(c), a finite tree -/

/-- **Theorem 5(c), a finite tree.** If `𝒯(p(ū))` is finite, the traversal is finite and
ends in `([], Y)`, where `Y` lists the answer substitutions of all success leaves in
left-to-right order, one per leaf (Lemma 8); and those answers are exactly the instances
of the query in the model: each `ūη` with `η` in `Y` is derived (5(a)), and each `γ` under
which the query has a ground proof is matched by an entry of `Y` with `ūη = ūγ` (5(b)). -/
theorem theorem5_c_finite {Δ : NCtx} {τs τs' : List Ty} {p : PredSym} {ū : List Term}
    {h₀ : List (Term × Ty)} (h : TreeOk P cls Δ ū τs (rootBranch p ū)) (hP : P.OkC cls)
    (hroot : WellModedH P.D Δ τs' (ū, h₀, .call p ū .nil))
    (hfin : FiniteAt P (rootBranch p ū) []) :
    ∃ A : List (List Nat × Subst), Trav P p ū ([], A.map Prod.snd) ∧
      Leaves P (rootBranch p ū) ū (fun _ => True) A ∧
      (∀ e, e ∈ A → Derives P cls (WVal P Δ) Subst.empty (.call p (Term.substL e.2 ū) .nil)) ∧
      (∀ γ, Derives P cls (WVal P Δ) γ (.call p ū .nil) →
        ∃ e, e ∈ A ∧ Term.substL e.2 ū = Term.substL γ ū) := by
  obtain ⟨A, ht, hl⟩ := lemma8_finite_root h hfin
  refine ⟨A, ht, hl, fun e he => theorem5_a_answer hP h.ground hroot (hl.answerAt e he),
    fun γ hγ => ?_⟩
  obtain ⟨π, η, ha, hη⟩ := theorem5_b_tree hP h.ground h.variants hroot hγ
  have hleaf : IsLeaf P (rootBranch p ū) π := let ⟨r, hn, _⟩ := ha; ⟨r, hn⟩
  obtain ⟨e, he, hπ⟩ := List.mem_map.1 ((hl.leaves π).2 ⟨hleaf, trivial⟩)
  refine ⟨e, he, ?_⟩
  have := AnswerAt.unique h (hπ ▸ hl.answerAt e he) ha
  rw [this, hη]

/-! ### Theorem 5(f), world independence

The search rules do not consult `Δ`: a node of the tree (`Node P b₀ π b`) and an answer at a
leaf (`AnswerAt P b₀ ū π η`) are defined without a world, so `𝒯(p(ū))` and `Ans(p(ū))` are the
same in every world by construction. What is left to prove is that the models agree on the
atoms of a smaller world. -/

/-- A well-moded branch stays well-moded in a larger world. -/
theorem WM.weaken_names {D : Decls} {Δ Δ' : NCtx} {ts : List Term} {τs : List Ty} {G : Goal}
    (h : WM D Δ ts τs G) (hΔ : Δ.Le Δ') : WM D Δ' ts τs G := by
  obtain ⟨O, Γ, hU, hG, ht, hO⟩ := h
  exact ⟨O, Γ, hU, hG.weaken hΔ (Ctx.Le.refl Γ) hG.bv_fresh, ht.weaken_names hΔ, hO⟩

/-- The witnesses of a world are witnesses of every larger world: `Val_Δ(τ) ⊆ Val_Δ'(τ)`. -/
theorem WVal.weaken {Δ Δ' : NCtx} (hΔ : Δ.Le Δ') {τ : Ty} {v : Term} (h : WVal P Δ τ v) :
    WVal P Δ' τ v :=
  ⟨h.1, h.2.weaken_names hΔ⟩

/-- **Theorem 5(f), world independence.** If `Δ ⊆ Δ'` and the query `p(vs)` is well-moded in
`Δ`, then `p(vs)` is derived with the witnesses of `Δ'` iff it is derived with those of `Δ`:
names allocated later never change the truth of an atom that does not mention them. As in
the sketch: `⊇` is monotonicity of the derivations in their witnesses; for `⊆`, completeness
(5(b)) in `Δ'` gives a success leaf of the tree, which is the same tree in `Δ`, and soundness
(5(a)) in `Δ` derives the atom there. No groundness of `vs` is needed: the answer of the leaf
is `vs` itself. -/
theorem theorem5_f (hP : P.OkC cls) (hI : P.InterpGround)
    (hvar : ∀ p cs, P.predVariants p cs ↔ clauseVariants P.D cls p cs)
    {Δ Δ' : NCtx} (hΔ : Δ.Le Δ') {τs : List Ty} {p : PredSym} {vs : List Term}
    {h₀ : List (Term × Ty)} (hroot : WellModedH P.D Δ τs (vs, h₀, .call p vs .nil)) :
    Derives P cls (WVal P Δ') Subst.empty (.call p vs .nil) ↔
      Derives P cls (WVal P Δ) Subst.empty (.call p vs .nil) := by
  constructor
  · intro h
    have hroot' : WellModedH P.D Δ' τs (vs, h₀, .call p vs .nil) := WM.weaken_names hroot hΔ
    obtain ⟨_, _, ha, hη⟩ := theorem5_b_tree hP hI hvar hroot' h
    have hd := theorem5_a_answer hP hI hroot ha
    rwa [hη, Term.substL_empty] at hd
  · exact Derives.mono (fun _ _ hv => WVal.weaken hΔ hv)

/-- **Theorem 5(f) for the model**: `p(vs) ∈ M_{Cls,Δ'}` iff `p(vs) ∈ M_{Cls,Δ}`, at the instance
of the query, for `Δ ⊆ Δ'` and a query well-moded in `Δ`. -/
theorem theorem5_f_model (hP : P.OkC cls) (hI : P.InterpGround)
    (hvar : ∀ p cs, P.predVariants p cs ↔ clauseVariants P.D cls p cs)
    {Δ Δ' : NCtx} (hΔ : Δ.Le Δ') {τs : List Ty} {p : Ref} {vs : List Term}
    {h₀ : List (Term × Ty)} (hroot : WellModedH P.D Δ τs (vs, h₀, .call (.user p) vs .nil)) :
    ModelAt P cls Δ' p vs ↔ ModelAt P cls Δ p vs :=
  theorem5_f hP hI hvar hΔ hroot

end StreamLog
