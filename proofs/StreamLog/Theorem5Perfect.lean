/-
StreamLog v0.12, §4.3: **Theorem 5(a) and (b) for the perfect model** of a stratified
program, under the hypothesis that the outcomes of the sub-searches agree with the model
(`Program.OutcomesAgree`, `Perfect.lean`).

* **(a) Soundness** (`theorem5_a_perfect`, `theorem5_a_perfect_model`). The answer at the
  success leaf of every path of `𝒯(p(ū))`, whether a traversal reaches it or not, is in the
  perfect model. A path passes a negated call only by the exhausted case of S-NOT, and the
  hypothesis puts that atom outside the model; it passes an aggregate only by the exhausted
  case of S-AGG, and the hypothesis makes the tuples listed the set `S` of the model.
  Lemma 5(e3) for the program that decides in the model (`lemma5_e3_with`) then gives the
  ground proof.
* **(b) Completeness, up to divergent nodes** (`theorem5_b_perfect`,
  `theorem5_b_perfect_model`). If `p(ū)γ` has a ground proof in the perfect model, the tree
  has a success leaf with answer `γ` on `ū`, or a divergent node. If it has no divergent
  node, every negated call and aggregate on the lifted path has an exhausted traversal
  (an answer would put the negated atom in the model; an infinite traversal is a divergent
  node), and the lifting step goes through (`liftWith`).
* **A finite tree has no divergent node** (`Program.Divergent.not_finite`): its one child is
  itself, so the nodes below it have unbounded depth. So for a finite tree completeness is
  unconditional (`theorem5_b_perfect_finite`), as §4.3 says.

The hypothesis `P.OutcomesAgree Δ M` is the induction hypothesis of §4.3 for the levels
below ("it uses (a) and (b) for the levels below"); discharging it from the traversals of
the lower levels is the next step. `P.AggSet` says that `agg(S)` depends on the set only.
-/
import StreamLog.Perfect
import StreamLog.Theorem5Tree

namespace StreamLog

variable {P : Program} {cls : Sym → List (List Var × Goal)}

/-! ### The program that decides in a model -/

theorem Program.VariantsOf.withModel {M : Interp} (h : P.VariantsOf cls) :
    (P.withModel M).VariantsOf cls := ⟨h.pred, h.proc⟩

theorem Program.ClausesOk.withModel {M : Interp} (h : P.ClausesOk cls) :
    (P.withModel M).ClausesOk cls := ⟨h.pred, h.proc⟩

/-- Where a path passes a negated call (exhausted), the model decides it alike. -/
theorem Program.AgreeAt.neg_sound {Δ : NCtx} {M : Interp} {root : HBranch}
    (hA : P.AgreeAt Δ M root) {Γ Γ₁ : Ctx} {r : List Term} {h : List (Term × Ty)} {q : PredSym}
    {ū : List Term} {G : Goal} (hst : Star (HChild P) root (r, h, .neg q ū G))
    (hq : Query P.D Δ Γ q ū Γ₁) (hv : Term.varsL ū = []) (he : P.negates q ū = .exhausted) :
    (P.withModel M).negates q ū = .exhausted := by
  show P.negatesIn M q ū = .exhausted
  rw [Program.negatesIn_exhausted]
  exact hA.exhausted hst hq hv he

/-- Where a path passes an aggregate (exhausted with `S`), the model has the set of `S`,
and so the same aggregate. -/
theorem Program.AgreeAt.agg_sound {Δ : NCtx} {M : Interp} {root : HBranch}
    (hA : P.AgreeAt Δ M root) (hS : P.AggSet) {Γ Γ₁ : Ctx} {r : List Term}
    {h : List (Term × Ty)} {k : AggKind} {d : Term} {zs : List (Var × Ty)} {q : PredSym}
    {ū : List Term} {G : Goal} {S : List (List Term)} {v : Term}
    (hst : Star (HChild P) root (r, h, .agg k d zs q ū G)) (hq : Query P.D Δ (Γ.extL zs) q ū Γ₁)
    (hnd : (zs.map Prod.fst).Nodup) (hfr : ∀ z, z ∈ zs → Γ z.1 = none)
    (htg : ∀ z, z ∈ zs → Γ₁.isG z.1 = true) (hz : ∀ x, x ∈ Term.varsL ū → x ∈ zs.map Prod.fst)
    (h₂ : P.collects q (canonAtom (zs.map Prod.fst) ū) zs.length = .exhausted S)
    (h₃ : P.aggregate k S = some v) :
    ∃ S', (P.withModel M).collects q (canonAtom (zs.map Prod.fst) ū) zs.length =
      .exhausted S' ∧ (P.withModel M).aggregate k S' = some v := by
  obtain ⟨S', h₁', h₂'⟩ := Program.collectsIn_of (hA.collects hst hq hnd hfr htg hz h₂)
  refine ⟨S', h₁', ?_⟩
  show P.aggregate k S' = some v
  rw [hS k S' S h₂']
  exact h₃

/-! ### Theorem 5(a) -/

/-- **Theorem 5(a) for the perfect model (Soundness).** At the success leaf of every path of
the search tree of a well-moded query `p(ū)`, the answer `r` is ground, is `ū` under the
unifiers of the path, and `p(r)` has a ground proof whose negated calls and aggregates hold
in `M`, if the outcomes agree with `M`. -/
theorem theorem5_a_perfect_at (hP : P.OkC cls) (hI : P.InterpGround) {Δ : NCtx} {M : Interp}
    {τs : List Ty} {p : PredSym} {ū : List Term} {h₀ : List (Term × Ty)}
    (hA : P.AgreeAt Δ M (ū, h₀, .call p ū .nil)) (hS : P.AggSet)
    (hroot : WellModedH P.D Δ τs (ū, h₀, .call p ū .nil))
    {us : List Subst} {b' : HBranch} (hp : HPath P (ū, h₀, .call p ū .nil) us b')
    (hleaf : b'.2.2 = .nil) :
    (∀ z, z ∉ Term.varsL b'.1) ∧ b'.1 = Term.substL (finSubst us) ū ∧
      Derives (P.withModel M) cls (WVal P Δ) Subst.empty (.call p b'.1 .nil) := by
  obtain ⟨hg, hr, _⟩ := theorem5_a hP hI hroot hp hleaf
  refine ⟨hg, hr, ?_⟩
  have hh : Holds (P.withModel M) Δ (finSubst us) (.call p ū .nil) :=
    lemma5_e3_with (P' := P.withModel M) hP.ok hI rfl (fun _ _ h => h) rfl
      (fun hst hq hv h => hA.neg_sound hst hq hv h)
      (fun hst hq hnd hfr htg hz h₂ h₃ => hA.agg_sound hS hst hq hnd hfr htg hz h₂ h₃) hp .refl hleaf hroot
  rw [hr]
  refine hh.answer.derives hP.variants.withModel hP.clauses.withModel ?_
  obtain ⟨_, _, _, ht, _, _⟩ := hroot
  have ha : (Goal.call p ū .nil).ArityOk P.D := ht.arityOk
  cases p with
  | builtin b => trivial
  | user r =>
    obtain ⟨⟨sig, hs, hl⟩, _⟩ := ha
    exact ⟨⟨sig, hs, by rw [Term.length_substL]; exact hl⟩, trivial⟩

/-- **Theorem 5(a) for the perfect model**, under the agreement of the outcomes everywhere. -/
theorem theorem5_a_perfect (hP : P.OkC cls) (hI : P.InterpGround) {Δ : NCtx} {M : Interp}
    (hA : P.OutcomesAgree Δ M) (hS : P.AggSet) {τs : List Ty} {p : PredSym} {ū : List Term}
    {h₀ : List (Term × Ty)} (hroot : WellModedH P.D Δ τs (ū, h₀, .call p ū .nil))
    {us : List Subst} {b' : HBranch} (hp : HPath P (ū, h₀, .call p ū .nil) us b')
    (hleaf : b'.2.2 = .nil) :
    (∀ z, z ∉ Term.varsL b'.1) ∧ b'.1 = Term.substL (finSubst us) ū ∧
      Derives (P.withModel M) cls (WVal P Δ) Subst.empty (.call p b'.1 .nil) :=
  theorem5_a_perfect_at hP hI (hA.at _) hS hroot hp hleaf

/-- **Theorem 5(a) for the perfect model, for a declared predicate**: every answer of the
query is in `M_{Cls,Δ}`, at the instance of the query. -/
theorem theorem5_a_perfect_model (hP : P.OkC cls) (hI : P.InterpGround) {Δ : NCtx}
    {ℓ : Sym → Nat} (hs : Stratified cls ℓ) (hA : P.OutcomesAgree Δ (PerfectModel P cls Δ ℓ))
    (hS : P.AggSet) {τs : List Ty} {p : Ref} {ū : List Term} {h₀ : List (Term × Ty)}
    (hroot : WellModedH P.D Δ τs (ū, h₀, .call (.user p) ū .nil)) {us : List Subst}
    {b' : HBranch} (hp : HPath P (ū, h₀, .call (.user p) ū .nil) us b') (hleaf : b'.2.2 = .nil) :
    PerfectModel P cls Δ ℓ p b'.1 :=
  (PerfectModel.fixpoint hs p b'.1).2 (theorem5_a_perfect hP hI hA hS hroot hp hleaf).2.2

/-! ### Theorem 5(b) -/

/-- **Theorem 5(b) for the perfect model (Completeness, up to divergent nodes).** If the
query has a ground proof under `γ` whose negated calls and aggregates hold in `M`, and the
outcomes agree with `M`, then `𝒯(p(ū))` has a success leaf whose answer is `ūγ`, or a
divergent node. -/
theorem theorem5_b_perfect_at (hP : P.OkC cls) (hI : P.InterpGround)
    (hvar : ∀ p cs, P.predVariants p cs ↔ clauseVariants P.D cls p cs) {Δ : NCtx} {M : Interp}
    {τs : List Ty} {p : PredSym} {ū : List Term} {h₀ : List (Term × Ty)}
    (hA : P.AgreeAt Δ M (ū, h₀, .call p ū .nil)) (hS : P.AggSet)
    (hroot : WellModedH P.D Δ τs (ū, h₀, .call p ū .nil)) {γ : Subst}
    (hγ : Derives (P.withModel M) cls (WVal P Δ) γ (.call p ū .nil)) :
    (∃ b', Star (HChild P) (ū, h₀, .call p ū .nil) b' ∧ b'.2.2 = .nil ∧
      b'.1 = Term.substL γ ū) ∨
    (∃ b', Star (HChild P) (ū, h₀, .call p ū .nil) b' ∧ P.Divergent b') := by
  by_cases hd : ∃ b', Star (HChild P) (ū, h₀, .call p ū .nil) b' ∧ P.Divergent b'
  · exact .inr hd
  · left
    have hnd : ∀ b', Star (HChild P) (ū, h₀, .call p ū .nil) b' → ¬ P.Divergent b' :=
      fun b' h hdiv => hd ⟨b', h, hdiv⟩
    obtain ⟨n, hn⟩ := hγ.sized
    refine liftWith (P' := P.withModel M) hP hI (fun p cs h => (hvar p cs).1 h)
      (variantsExist_of_clauses hvar) rfl rfl hroot ?_ ?_ n ū h₀ _ γ .refl hn
    · intro Γ Γ₁ r h q ū' G δ hpath hq hv hneg
      obtain ⟨_, hn₂⟩ := hneg
      rw [Term.substL_eq_self (fun x hx => by rw [hv] at hx; cases hx)] at hn₂
      have hnot : ¬ P.AtomIn M q ū' := Program.negatesIn_exhausted.1 hn₂
      cases e : P.negates q ū' with
      | answer => exact absurd (hA.answer hpath hq hv e) hnot
      | exhausted => rfl
      | infinite => exact (hnd _ hpath ⟨hv, e⟩).elim
    · intro Γ Γ₁ r h k d zs q ū' G δ hpath hq hnd' hfr htg hz ha
      obtain ⟨_, S', h₁, h₂⟩ := ha
      rw [Term.substL_eq_self (fun x hx => Subst.eraseL_mem (hz x hx))] at h₁
      have hm' := Program.collectsIn_exhausted h₁
      cases e : P.collects q (canonAtom (zs.map Prod.fst) ū') zs.length with
      | exhausted S =>
        refine ⟨S, rfl, ?_⟩
        have hm := hA.collects hpath hq hnd' hfr htg hz e
        rw [hS k S S' (fun w => (hm w).trans (hm' w).symm)]
        exact h₂
      | infinite => exact (hnd _ hpath ⟨hz, e⟩).elim

/-- **Theorem 5(b) for the perfect model**, under the agreement of the outcomes everywhere. -/
theorem theorem5_b_perfect (hP : P.OkC cls) (hI : P.InterpGround)
    (hvar : ∀ p cs, P.predVariants p cs ↔ clauseVariants P.D cls p cs) {Δ : NCtx} {M : Interp}
    (hA : P.OutcomesAgree Δ M) (hS : P.AggSet) {τs : List Ty} {p : PredSym} {ū : List Term}
    {h₀ : List (Term × Ty)} (hroot : WellModedH P.D Δ τs (ū, h₀, .call p ū .nil)) {γ : Subst}
    (hγ : Derives (P.withModel M) cls (WVal P Δ) γ (.call p ū .nil)) :
    (∃ b', Star (HChild P) (ū, h₀, .call p ū .nil) b' ∧ b'.2.2 = .nil ∧
      b'.1 = Term.substL γ ū) ∨
    (∃ b', Star (HChild P) (ū, h₀, .call p ū .nil) b' ∧ P.Divergent b') :=
  theorem5_b_perfect_at hP hI hvar (hA.at _) hS hroot hγ

/-- **Theorem 5(b) for the perfect model, for a declared predicate**: if `p(ū)γ` is in
`M_{Cls,Δ}` (at the instance of the query), the tree has a success leaf with answer `ūγ`, or a
divergent node. -/
theorem theorem5_b_perfect_model (hP : P.OkC cls) (hI : P.InterpGround)
    (hvar : ∀ p cs, P.predVariants p cs ↔ clauseVariants P.D cls p cs) {Δ : NCtx}
    {ℓ : Sym → Nat} (hs : Stratified cls ℓ) (hA : P.OutcomesAgree Δ (PerfectModel P cls Δ ℓ))
    (hS : P.AggSet) {τs : List Ty} {p : Ref} {ū : List Term} {h₀ : List (Term × Ty)}
    (hroot : WellModedH P.D Δ τs (ū, h₀, .call (.user p) ū .nil)) {γ : Subst}
    (hγ : PerfectModel P cls Δ ℓ p (Term.substL γ ū)) :
    (∃ b', Star (HChild P) (ū, h₀, .call (.user p) ū .nil) b' ∧ b'.2.2 = .nil ∧
      b'.1 = Term.substL γ ū) ∨
    (∃ b', Star (HChild P) (ū, h₀, .call (.user p) ū .nil) b' ∧ P.Divergent b') :=
  theorem5_b_perfect hP hI hvar hA hS hroot ((PerfectModel.fixpoint hs p _).1 hγ).query

/-! ### A finite tree has no divergent node -/

theorem length_le_sum_lengths : ∀ (L : List (List Nat)) (l : List Nat), l ∈ L →
    l.length ≤ (L.map List.length).sum
  | [], _, h => absurd h List.not_mem_nil
  | a :: L, l, h => by
    simp only [List.map_cons, List.sum_cons]
    rcases List.mem_cons.1 h with rfl | h
    · omega
    · have := length_le_sum_lengths L l h
      omega

/-- **A divergent node makes the tree infinite**: it is its own child, so there are nodes
below it at every depth. -/
theorem Program.Divergent.not_finite {p : PredSym} {ū : List Term} {h₀ : List (Term × Ty)}
    {b : HBranch} (hb : Star (HChild P) (ū, h₀, .call p ū .nil) b) (hd : P.Divergent b) :
    ¬ FiniteAt P (rootBranch p ū) [] := by
  rintro ⟨L, hL⟩
  obtain ⟨π, hn⟩ := Star.node hb
  obtain ⟨i, hi⟩ := HChild.child hd.self
  have hk : ∀ k, Node P (rootBranch p ū) (π ++ List.replicate k i) (b.1, b.2.2) := by
    intro k
    induction k with
    | zero =>
      simp only [List.replicate_zero, List.append_nil]
      exact hn
    | succ k ih =>
      rw [List.replicate_succ', ← List.append_assoc]
      exact .child ih hi
  have hmem := hL (π ++ List.replicate ((L.map List.length).sum + 1) i)
    ⟨_, by rw [List.nil_append]; exact hk _⟩
  rw [List.nil_append] at hmem
  have := length_le_sum_lengths L _ hmem
  simp only [List.length_append, List.length_replicate] at this
  omega

/-- **Theorem 5(b) for the perfect model, a finite tree**: completeness is unconditional. -/
theorem theorem5_b_perfect_finite (hP : P.OkC cls) (hI : P.InterpGround)
    (hvar : ∀ p cs, P.predVariants p cs ↔ clauseVariants P.D cls p cs) {Δ : NCtx} {M : Interp}
    {τs : List Ty} {p : PredSym} {ū : List Term} {h₀ : List (Term × Ty)}
    (hA : P.AgreeAt Δ M (ū, h₀, .call p ū .nil)) (hS : P.AggSet)
    (hroot : WellModedH P.D Δ τs (ū, h₀, .call p ū .nil))
    (hfin : FiniteAt P (rootBranch p ū) []) {γ : Subst}
    (hγ : Derives (P.withModel M) cls (WVal P Δ) γ (.call p ū .nil)) :
    ∃ b', Star (HChild P) (ū, h₀, .call p ū .nil) b' ∧ b'.2.2 = .nil ∧
      b'.1 = Term.substL γ ū := by
  rcases theorem5_b_perfect_at hP hI hvar hA hS hroot hγ with h | ⟨b, hb, hd⟩
  · exact h
  · exact absurd hfin (hd.not_finite hb)

end StreamLog
