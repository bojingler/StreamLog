/-
StreamLog v0.12, §4.3: **the outcomes of the sub-searches agree with the perfect model**,
by induction on the levels. This discharges the hypothesis `Program.OutcomesAgree` of
Theorem 5 for the perfect model (`Theorem5Perfect.lean`) from one about the search alone:

* `Program.SubSearchOk P Δ`: the outcomes the program supplies are those of the reference
  traversals (§3.4, S-NOT and S-AGG): at a well-typed negated call with ground arguments, an
  answer means the traversal of `q(v̄)` yields one, an exhausted outcome that it ends
  without one; at a well-typed aggregate, an exhausted outcome means the traversal of its
  atom ends and lists the tuples of its answers. This is what the rules *are*, read as a
  hypothesis because the outcomes are parameters of `Program`.

The argument is the one §4.3 gives ("it uses (a) and (b) for the levels below"). For a
predicate of level `L`, the tree of its sub-search stays at level `L` (`Star.strat`), so it
negates and aggregates only below `L`, where the hypothesis holds by induction; Theorem 5(a)
puts the answers of its success leaves in the model, and Theorem 5(b) for a finite tree
(an exhausted traversal has one, Lemma 8) gives a success leaf to every atom of the model. A
built-in's tree has no negated call at all (`Goal.Basic`), which starts the induction.

The sub-search's root must be a realized query: for a negated call that is its ground
arguments typed at the signature (`negRoot`).
-/
import StreamLog.Theorem5Perfect
import StreamLog.Theorem4b

namespace StreamLog

variable {P : Program} {cls : Sym → List (List Var × Goal)}

/-! ### Realized sub-searches -/

theorem Ctx.allU_empty : Ctx.empty.AllU := fun _ _ _ h => by cases h

theorem QArgs.tyL {D : Decls} {Δ : NCtx} {Γ : Ctx} :
    ∀ {sig : List (IO × Ty)} {ū : List Term}, QArgs D Δ Γ sig ū → TyL D Δ Γ ū (sig.map Prod.snd)
  | _, _, .nil => .nil
  | _, _, .cons hu _ h => .cons hu h.tyL

theorem QArgs.ground_empty {D : Decls} {Δ : NCtx} {Γ : Ctx} :
    ∀ {sig : List (IO × Ty)} {ū : List Term}, QArgs D Δ Γ sig ū → Term.varsL ū = [] →
      QArgs D Δ Ctx.empty sig ū
  | _, _, .nil, _ => .nil
  | _, _, .cons (u := u) (ū := ū) hu _ h, hv => by
    have hv' : u.vars ++ Term.varsL ū = [] := hv
    obtain ⟨hu₁, hū⟩ := List.append_eq_nil_iff.1 hv'
    refine .cons (hu.of_no_vars (fun x hx => by rw [hu₁] at hx; cases hx) _)
      (fun _ x hx => by rw [hu₁] at hx; cases hx) (h.ground_empty hū)

/-- **The sub-search of a well-typed negated call with ground arguments is a realized
query**: its arguments are typed at the signature, and its root is well-moded with those
types. -/
theorem negRoot {D : Decls} {Δ : NCtx} {Γ Γ₁ : Ctx} {q : PredSym} {vs : List Term}
    (hq : Query D Δ Γ q vs Γ₁) (hv : Term.varsL vs = []) :
    ∃ sig, HasPredSig D q sig ∧ QArgs D Δ Ctx.empty sig vs ∧
      WellModedH D Δ (sig.map Prod.snd) (vs, [], .call q vs .nil) ∧
      WellModed D Δ vs (sig.map Prod.snd) (rootBranch q vs) := by
  obtain ⟨sig, hps, hqa, rfl⟩ := hq
  have hqa' := hqa.ground_empty hv
  have hwm : WM D Δ vs (sig.map Prod.snd) (.call q vs .nil) :=
    ⟨fun _ => False, Ctx.empty, Ctx.allU_empty, .call ⟨sig, hps, hqa', rfl⟩ (.nil fun _ h => h.elim),
      hqa'.tyL, fun x hx => by rw [hv] at hx; cases hx⟩
  refine ⟨sig, hps, hqa', ?_, ⟨hwm, Subst.empty, (Term.substL_empty _).symm⟩⟩
  show WM D Δ (vs ++ ([] : List (Term × Ty)).map Prod.fst)
    (sig.map Prod.snd ++ ([] : List (Term × Ty)).map Prod.snd) (.call q vs .nil)
  simpa using hwm

/-- A tuple is determined by its parts at the `+` and at the `−` positions. -/
theorem pick_inj {α : Type} : ∀ (ms : List IO) (a b : List α), a.length = ms.length →
    b.length = ms.length → pick .inp ms a = pick .inp ms b → pick .out ms a = pick .out ms b →
    a = b
  | [], [], [], _, _, _, _ => rfl
  | [], _ :: _, _, ha, _, _, _ => by simp at ha
  | [], [], _ :: _, _, hb, _, _ => by simp at hb
  | _ :: _, [], _, ha, _, _, _ => by simp at ha
  | _ :: _, _ :: _, [], _, hb, _, _ => by simp at hb
  | m :: ms, x :: a, y :: b, ha, hb, hi, ho => by
    simp only [List.length_cons, Nat.add_right_cancel_iff] at ha hb
    cases m with
    | inp =>
      simp only [pick, ↓reduceIte, reduceCtorEq, List.cons.injEq] at hi ho
      rw [hi.1, pick_inj ms a b ha hb hi.2 ho]
    | out =>
      simp only [pick, ↓reduceIte, reduceCtorEq, List.cons.injEq] at hi ho
      rw [ho.1, pick_inj ms a b ha hb hi ho.2]

/-! ### The outcomes are the traversals -/

/-- **The outcomes the program supplies are those of the reference traversals** (§3.4,
S-NOT and S-AGG), wherever the rules read them: at well-typed negated calls with ground
arguments and at well-typed aggregates at a node (no variable outside the tuple). The rule
reads an aggregate's outcome at its atom with the tuple variables numbered (`canonAtom`); the
traversal named here is that of the atom as it stands, whose answers `η` give the tuples
`z̄η`. -/
structure Program.SubSearchOk (P : Program) (Δ : NCtx) : Prop where
  answer : ∀ {Γ Γ₁ : Ctx} {q : PredSym} {vs : List Term}, Query P.D Δ Γ q vs Γ₁ →
    Term.varsL vs = [] → P.negates q vs = .answer → ∃ Ξ Y, Trav P q vs (Ξ, Y) ∧ Y ≠ []
  exhausted : ∀ {Γ Γ₁ : Ctx} {q : PredSym} {vs : List Term}, Query P.D Δ Γ q vs Γ₁ →
    Term.varsL vs = [] → P.negates q vs = .exhausted → Trav P q vs ([], [])
  /-- An infinite outcome is a traversal that never ends and yields nothing, so a divergent
  node (`Program.Divergent`) is one of §3.4. The theorems below do not use this part. -/
  infinite : ∀ {Γ Γ₁ : Ctx} {q : PredSym} {vs : List Term}, Query P.D Δ Γ q vs Γ₁ →
    Term.varsL vs = [] → P.negates q vs = .infinite → ∀ c, Trav P q vs c → c.1 ≠ [] ∧ c.2 = []
  collects : ∀ {Γ Γ₁ : Ctx} {zs : List (Var × Ty)} {q : PredSym} {ū : List Term}
    {S : List (List Term)}, Query P.D Δ (Γ.extL zs) q ū Γ₁ → (zs.map Prod.fst).Nodup →
    (∀ z, z ∈ zs → Γ z.1 = none) → (∀ z, z ∈ zs → Γ₁.isG z.1 = true) →
    (∀ x, x ∈ Term.varsL ū → x ∈ zs.map Prod.fst) →
    P.collects q (canonAtom (zs.map Prod.fst) ū) zs.length = .exhausted S →
    ∃ Y, Trav P q ū ([], Y) ∧ S = Y.map (fun η => (zs.map Prod.fst).map η.app)
  /-- An infinite outcome of an aggregate is a traversal of its atom that never ends. Not
  used below. -/
  collectsInfinite : ∀ {Γ Γ₁ : Ctx} {zs : List (Var × Ty)} {q : PredSym} {ū : List Term},
    Query P.D Δ (Γ.extL zs) q ū Γ₁ → (zs.map Prod.fst).Nodup →
    (∀ z, z ∈ zs → Γ z.1 = none) → (∀ z, z ∈ zs → Γ₁.isG z.1 = true) →
    (∀ x, x ∈ Term.varsL ū → x ∈ zs.map Prod.fst) →
    P.collects q (canonAtom (zs.map Prod.fst) ū) zs.length = .infinite →
    ∀ c, Trav P q ū c → c.1 ≠ []

/-! ### Negated calls -/

/-- The answer of a success leaf of the tree of a query is in the perfect model (Theorem
5(a) at the level of the query). -/
theorem atomIn_of_leaf (hP : P.OkC cls) (hI : P.InterpGround) (hS : P.AggSet)
    {ℓ : Sym → Nat} (hs : Stratified cls ℓ) {Δ : NCtx} {τs : List Ty} {q : PredSym}
    {ū : List Term} (hroot : WellModedH P.D Δ τs (ū, [], .call q ū .nil))
    (hA : P.AgreeAt Δ (PerfectModel P cls Δ ℓ) (ū, [], .call q ū .nil))
    {π : List Nat} {r : List Term} (hn : Node P (rootBranch q ū) π (r, .nil)) :
    P.AtomIn (PerfectModel P cls Δ ℓ) q r := by
  obtain ⟨h, hst⟩ := Node.hpath hP.ok hroot hn
  obtain ⟨us, hpath⟩ := HPath.of_star hst
  obtain ⟨_, hr, hd⟩ := theorem5_a_perfect_at hP hI hA hS hroot hpath rfl
  change Derives (P.withModel (PerfectModel P cls Δ ℓ)) cls (WVal P Δ) Subst.empty
    (.call q r .nil) at hd
  cases q with
  | user p => exact (PerfectModel.fixpoint hs p r).2 hd
  | builtin b =>
    obtain ⟨O, Γ, _, ht, _, _⟩ := hroot
    cases ht with
    | call hq _ =>
      obtain ⟨sig, ⟨sch, hsch, σ, _, rfl⟩, hqa, _⟩ := hq
      cases hd with
      | builtin hb hc _ =>
        have hb' : P.D.builtinSig b = _ := hb
        rw [hsch] at hb'
        cases hb'
        obtain ⟨tup, hi, hl, hin, hout⟩ := hc
        rw [Term.substL_empty] at hin hout
        have hlr : r.length = sch.length := by
          rw [show r = Term.substL (finSubst us) ū from hr, Term.length_substL, ← hqa.length_eq]
          simp [Schema.inst]
        have e : tup = r := pick_inj sch.modes tup r (by simpa [Schema.modes] using hl)
          (by simpa [Schema.modes] using hlr) hin hout
        rw [← e]
        exact hi

/-- An atom of the perfect model is the answer of a success leaf of the tree of its query,
if the tree is finite (Theorem 5(b) at the level of the query). -/
theorem leaf_of_atomIn (hP : P.OkC cls) (hI : P.InterpGround)
    (hvar : ∀ p cs, P.predVariants p cs ↔ clauseVariants P.D cls p cs) (hS : P.AggSet)
    {ℓ : Sym → Nat} (hs : Stratified cls ℓ) {Δ : NCtx} {τs : List Ty} {q : PredSym}
    {vs : List Term} {sig : List (IO × Ty)} (hps : HasPredSig P.D q sig)
    (hqa : QArgs P.D Δ Ctx.empty sig vs) (hroot : WellModedH P.D Δ τs (vs, [], .call q vs .nil))
    (hA : P.AgreeAt Δ (PerfectModel P cls Δ ℓ) (vs, [], .call q vs .nil))
    (hfin : FiniteAt P (rootBranch q vs) []) (hm : P.AtomIn (PerfectModel P cls Δ ℓ) q vs) :
    ∃ π r, Node P (rootBranch q vs) π (r, .nil) := by
  have hd : Derives (P.withModel (PerfectModel P cls Δ ℓ)) cls (WVal P Δ) Subst.empty
      (.call q vs .nil) := by
    cases q with
    | user p =>
      have h1 := (PerfectModel.fixpoint hs p vs).1 hm
      have h2 : ModelAt (P.withModel (PerfectModel P cls Δ ℓ)) cls Δ p
          (Term.substL Subst.empty vs) := by rw [Term.substL_empty]; exact h1
      exact h2.query
    | builtin b =>
      obtain ⟨sch, hsch, σ, _, rfl⟩ := hps
      have hlv : vs.length = sch.length := by
        rw [← hqa.length_eq]; simp [Schema.inst]
      refine .builtin hsch ⟨vs, hm, hlv, ?_, ?_⟩ .nil <;> rw [Term.substL_empty]
  obtain ⟨b', hst, hnil, _⟩ := theorem5_b_perfect_finite hP hI hvar hA hS hroot hfin hd
  obtain ⟨π, hn⟩ := Star.node hst
  refine ⟨π, b'.1, ?_⟩
  rw [hnil] at hn
  exact hn

/-- **A negated call's outcome agrees with the perfect model**, if it does in the tree of its
sub-search. -/
theorem neg_agree (hP : P.OkC cls) (hI : P.InterpGround)
    (hvar : ∀ p cs, P.predVariants p cs ↔ clauseVariants P.D cls p cs) (hS : P.AggSet)
    {ℓ : Sym → Nat} (hs : Stratified cls ℓ) {Δ : NCtx} (hsub : P.SubSearchOk Δ)
    {Γ Γ₁ : Ctx} {q : PredSym} {vs : List Term} (hq : Query P.D Δ Γ q vs Γ₁)
    (hv : Term.varsL vs = [])
    (hA : P.AgreeAt Δ (PerfectModel P cls Δ ℓ) (vs, [], .call q vs .nil)) :
    (P.negates q vs = .answer → P.AtomIn (PerfectModel P cls Δ ℓ) q vs) ∧
    (P.negates q vs = .exhausted → ¬ P.AtomIn (PerfectModel P cls Δ ℓ) q vs) := by
  obtain ⟨sig, hps, hqa, hwmH, hwm⟩ := negRoot hq hv
  have htree : TreeOk P cls Δ vs (sig.map Prod.snd) (rootBranch q vs) :=
    ⟨hP.ok, hvar, hI, hwm⟩
  constructor
  · intro e
    obtain ⟨Ξ, Y, ht, hY⟩ := hsub.answer hq hv e
    obtain ⟨L, A, V, hpre⟩ := Trav.prefix htree ht
    obtain ⟨a, ha⟩ : ∃ a, a ∈ A := by
      cases hA' : A with
      | nil => rw [hA'] at hpre; exact absurd hpre.answers.symm hY
      | cons a _ => exact ⟨a, List.mem_cons_self⟩
    obtain ⟨r, hn, _⟩ := hpre.answerAt a ha
    have hr : r = vs := by
      obtain ⟨h, hst⟩ := Node.hpath hP.ok hwmH hn
      obtain ⟨us, hpath⟩ := HPath.of_star hst
      have e : r = Term.substL (finSubst us) vs := (theorem5_a hP hI hwmH hpath rfl).2.1
      rw [e]
      exact Term.substL_of_ground (fun x hx => by rw [hv] at hx; cases hx)
    rw [← hr]
    exact atomIn_of_leaf hP hI hS hs hwmH hA hn
  · intro e hm
    have ht := hsub.exhausted hq hv e
    obtain ⟨V, A, hV, hAY, _, _, hleaves⟩ := lemma8_exhausted htree ht
    have hfin : FiniteAt P (rootBranch q vs) [] :=
      ⟨V, fun τ hτ => by rw [List.nil_append] at hτ ⊢; exact hV τ hτ⟩
    obtain ⟨π, r, hn⟩ := leaf_of_atomIn hP hI hvar hS hs hps hqa hwmH hA hfin hm
    have hA0 : A = [] := List.map_eq_nil_iff.1 hAY
    have := (hleaves π).2 ⟨r, hn⟩
    rw [hA0] at this
    exact absurd this List.not_mem_nil

/-! ### Aggregates -/

theorem Ctx.extL_not_mem : ∀ (Γ : Ctx) (zs : List (Var × Ty)) {x : Var},
    x ∉ zs.map Prod.fst → (Γ.extL zs) x = Γ x
  | _, [], _, _ => rfl
  | Γ, z :: zs, x, hx => by
    simp only [List.map_cons, List.mem_cons, not_or] at hx
    show ((Γ.ext z.1 z.2 .u).extL zs) x = Γ x
    rw [Ctx.extL_not_mem _ zs hx.2]
    simp [Ctx.ext, hx.1]

theorem Ctx.extL_mem : ∀ (Γ : Ctx) (zs : List (Var × Ty)), (zs.map Prod.fst).Nodup →
    ∀ {x : Var} {τ : Ty}, (x, τ) ∈ zs → (Γ.extL zs) x = some (τ, .u)
  | _, [], _, _, _, h => absurd h List.not_mem_nil
  | Γ, z :: zs, hnd, x, τ, h => by
    simp only [List.map_cons, List.nodup_cons] at hnd
    show ((Γ.ext z.1 z.2 .u).extL zs) x = some (τ, .u)
    rcases List.mem_cons.1 h with rfl | h
    · rw [Ctx.extL_not_mem _ zs hnd.1]
      simp [Ctx.ext]
    · exact Ctx.extL_mem _ zs hnd.2 h

theorem Ctx.AllU.extL : ∀ {Γ : Ctx} (zs : List (Var × Ty)), Γ.AllU → (Γ.extL zs).AllU
  | _, [], h => h
  | _, z :: zs, h => Ctx.AllU.extL zs (h.ext z.1 z.2)

/-- A variable that was not known ground is ground after `Γ ⊕ g(xs)` only if it is in `xs`. -/
theorem Ctx.mem_of_isG_mark {Γ : Ctx} {xs : List Var} {x : Var} {τ : Ty}
    (hΓ : Γ x = some (τ, .u)) (h : (Γ.mark xs).isG x = true) : x ∈ xs := by
  apply Classical.byContradiction
  intro hx
  simp [Ctx.isG, Ctx.mark, hΓ, hx] at h

theorem Ctx.isG_mark_of_mem {Γ : Ctx} {xs : List Var} {x : Var} {τ : Ty} {m : Mode}
    (hΓ : Γ x = some (τ, m)) (hx : x ∈ xs) : (Γ.mark xs).isG x = true := by
  simp [Ctx.isG, Ctx.mark, hΓ, hx]

theorem Subst.zip_app_get : ∀ (ys : List Var) (ū : List Term), ys.Nodup →
    ∀ (i : Nat) (h₁ : i < ys.length) (h₂ : i < ū.length),
      (Subst.zip ys ū).app ys[i] = ū[i]
  | [], _, _, _, h₁, _ => absurd h₁ (Nat.not_lt_zero _)
  | _ :: _, [], _, _, _, h₂ => absurd h₂ (Nat.not_lt_zero _)
  | y :: ys, u :: ū, _, 0, _, _ => by
    simp [Subst.zip, Subst.app, Subst.upd]
  | y :: ys, u :: ū, hnd, i + 1, h₁, h₂ => by
    simp only [List.getElem_cons_succ]
    have hne : ys[i]'(by simpa using h₁) ≠ y := fun e =>
      (List.nodup_cons.1 hnd).1 (e ▸ List.getElem_mem _)
    rw [show Subst.zip (y :: ys) (u :: ū) = (Subst.zip ys ū).upd y u from rfl,
      Subst.app_upd_ne _ hne]
    exact Subst.zip_app_get ys ū (List.nodup_cons.1 hnd).2 i _ _

/-- The atom of an aggregate with its tuple variables numbered, at the tuple `w̄`, is the atom
with the tuple variables replaced by `w̄`. -/
theorem aggInst_canon {xs : List Var} {ū w : List Term} (hnd : xs.Nodup)
    (hl : w.length = xs.length) (hv : ∀ x, x ∈ Term.varsL ū → x ∈ xs) :
    aggInst (canonAtom xs ū) w = Term.substL (Subst.zip xs w) ū := by
  unfold aggInst canonAtom tuplePositions
  rw [Term.substL_comp]
  refine Term.substL_congr ū (fun x hx => ?_)
  rw [Subst.app_comp]
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem (hv x hx)
  rw [Subst.zip_app_get xs _ hnd i hi (by simpa using hi), Subst.zip_app_get xs w hnd i hi (by omega)]
  simp only [List.getElem_map, List.getElem_range, Term.subst]
  have := Subst.zip_app_get (List.range w.length) w List.nodup_range i (by simpa [hl] using hi)
    (by omega)
  simpa using this

/-- **The sub-search of a well-typed aggregate at a node is a realized query**: the atom as it
stands, its tuple variables of the declared types and unknown, every one of them made ground
by the query, so every one occurs in the atom. -/
theorem aggRoot {D : Decls} {Δ : NCtx} {Γ Γ₁ : Ctx} {zs : List (Var × Ty)} {q : PredSym}
    {ū : List Term} (hq : Query D Δ (Γ.extL zs) q ū Γ₁) (hnd : (zs.map Prod.fst).Nodup)
    (hfr : ∀ z, z ∈ zs → Γ z.1 = none) (htg : ∀ z, z ∈ zs → Γ₁.isG z.1 = true)
    (hz : ∀ x, x ∈ Term.varsL ū → x ∈ zs.map Prod.fst) :
    ∃ sig, HasPredSig D q sig ∧ QArgs D Δ (Ctx.empty.extL zs) sig ū ∧
      WellModedH D Δ (sig.map Prod.snd) (ū, [], .call q ū .nil) ∧
      WellModed D Δ ū (sig.map Prod.snd) (rootBranch q ū) ∧
      ∀ x, x ∈ zs.map Prod.fst → x ∈ Term.varsL ū := by
  obtain ⟨sig, hps, hqa, rfl⟩ := hq
  have hctx : (Γ.extL zs).restrictL (zs.map Prod.fst) = Ctx.empty.extL zs := by
    rw [Ctx.restrictL_extL zs (fun z hz => List.mem_map_of_mem hz)]
    congr 1
    funext x
    unfold Ctx.restrictL
    split
    · rename_i hx
      obtain ⟨z, hz, rfl⟩ := List.mem_map.1 hx
      exact hfr z hz
    · rfl
  have hqa' : QArgs D Δ (Ctx.empty.extL zs) sig ū := hctx ▸ hqa.restrictL hz
  -- every tuple variable is made ground by the query, so it is in an output
  have hout : ∀ x, x ∈ zs.map Prod.fst → x ∈ Term.varsL (qOuts sig ū) := by
    intro x hx
    obtain ⟨z, hz', rfl⟩ := List.mem_map.1 hx
    exact Ctx.mem_of_isG_mark (Ctx.extL_mem Γ zs hnd hz') (htg z hz')
  have hocc : ∀ x, x ∈ zs.map Prod.fst → x ∈ Term.varsL ū := by
    intro x hx
    obtain ⟨t, ht, hxt⟩ := Term.mem_varsL.1 (hout x hx)
    exact Term.mem_varsL.2 ⟨t, qOuts_sub sig ū t ht, hxt⟩
  have hwm : WM D Δ ū (sig.map Prod.snd) (.call q ū .nil) := by
    refine ⟨fun x => x ∈ zs.map Prod.fst, Ctx.empty.extL zs, Ctx.AllU.extL zs Ctx.allU_empty,
      .call ⟨sig, hps, hqa', rfl⟩ (.nil fun x hx => ?_), hqa'.tyL, fun x hx => hz x hx⟩
    obtain ⟨z, hz', rfl⟩ := List.mem_map.1 hx
    exact Ctx.isG_mark_of_mem (Ctx.extL_mem Ctx.empty zs hnd hz') (hout _ hx)
  refine ⟨sig, hps, hqa', ?_, ⟨hwm, Subst.empty, (Term.substL_empty _).symm⟩, hocc⟩
  show WM D Δ (ū ++ ([] : List (Term × Ty)).map Prod.fst)
    (sig.map Prod.snd ++ ([] : List (Term × Ty)).map Prod.snd) (.call q ū .nil)
  simpa using hwm

/-- **An aggregate's outcome agrees with the perfect model**, if it does in the tree of its
sub-search: the tuples listed are exactly those at which the atom is in the model. -/
theorem agg_agree (hP : P.OkC cls) (hI : P.InterpGround)
    (hvar : ∀ p cs, P.predVariants p cs ↔ clauseVariants P.D cls p cs) (hS : P.AggSet)
    {ℓ : Sym → Nat} (hs : Stratified cls ℓ) {Δ : NCtx} (hsub : P.SubSearchOk Δ)
    {Γ Γ₁ : Ctx} {zs : List (Var × Ty)} {q : PredSym} {ū : List Term} {S : List (List Term)}
    (hq : Query P.D Δ (Γ.extL zs) q ū Γ₁) (hnd : (zs.map Prod.fst).Nodup)
    (hfr : ∀ z, z ∈ zs → Γ z.1 = none) (htg : ∀ z, z ∈ zs → Γ₁.isG z.1 = true)
    (hz : ∀ x, x ∈ Term.varsL ū → x ∈ zs.map Prod.fst)
    (hA : P.AgreeAt Δ (PerfectModel P cls Δ ℓ) (ū, [], .call q ū .nil))
    (hc : P.collects q (canonAtom (zs.map Prod.fst) ū) zs.length = .exhausted S) :
    ∀ w, w ∈ S ↔ P.TupleIn (PerfectModel P cls Δ ℓ) q (canonAtom (zs.map Prod.fst) ū)
      zs.length w := by
  obtain ⟨Y, ht, rfl⟩ := hsub.collects hq hnd hfr htg hz hc
  obtain ⟨sig, hps, hqa, hwmH, hwm, hocc⟩ := aggRoot hq hnd hfr htg hz
  have htree : TreeOk P cls Δ ū (sig.map Prod.snd) (rootBranch q ū) := ⟨hP.ok, hvar, hI, hwm⟩
  obtain ⟨V, A, hV, hAY, hans, _, hleaves⟩ := lemma8_exhausted htree ht
  have hfin : FiniteAt P (rootBranch q ū) [] :=
    ⟨V, fun τ hτ => by rw [List.nil_append] at hτ ⊢; exact hV τ hτ⟩
  have hlen : (zs.map Prod.fst).length = zs.length := List.length_map _
  intro w
  constructor
  · -- a tuple of an answer is a tuple of the model
    intro hw
    obtain ⟨η, hηY, rfl⟩ := List.mem_map.1 hw
    rw [← hAY] at hηY
    obtain ⟨e, he, rfl⟩ := List.mem_map.1 hηY
    obtain ⟨r, hn, hη⟩ := hans e he
    refine ⟨by rw [List.length_map, hlen], ?_⟩
    have hrg : ∀ x, x ∉ Term.varsL r := by
      obtain ⟨h, hst⟩ := Node.hpath hP.ok hwmH hn
      obtain ⟨us, hpath⟩ := HPath.of_star hst
      exact (theorem5_a hP hI hwmH hpath rfl).1
    have e₁ : aggInst (canonAtom (zs.map Prod.fst) ū) ((zs.map Prod.fst).map e.2.app) = r := by
      rw [aggInst_canon hnd (List.length_map _) hz]
      calc Term.substL (Subst.zip (zs.map Prod.fst) ((zs.map Prod.fst).map e.2.app)) ū
          = Term.substL e.2 ū := Term.substL_congr ū (fun x hx => by
            simp only [Subst.app, Subst.zip_map_app e.2 (hz x hx), Option.getD_some])
        _ = Term.substL e.2 r := hη.unif
        _ = r := Term.substL_of_ground hrg
    rw [e₁]
    exact atomIn_of_leaf hP hI hS hs hwmH hA hn
  · -- a tuple of the model is the tuple of an answer
    rintro ⟨hl, hm⟩
    have hl' : w.length = (zs.map Prod.fst).length := by rw [hl, hlen]
    rw [aggInst_canon hnd hl' hz] at hm
    have hd : Derives (P.withModel (PerfectModel P cls Δ ℓ)) cls (WVal P Δ)
        (Subst.zip (zs.map Prod.fst) w) (.call q ū .nil) := by
      cases q with
      | user p => exact ((PerfectModel.fixpoint hs p _).1 hm).query
      | builtin b =>
        obtain ⟨sch, hsch, σ, _, rfl⟩ := hps
        refine .builtin hsch ⟨_, hm, ?_, rfl, rfl⟩ .nil
        rw [Term.length_substL, ← hqa.length_eq]
        simp [Schema.inst]
    obtain ⟨b', hst, hnil, hr⟩ := theorem5_b_perfect_finite hP hI hvar hA hS hwmH hfin hd
    obtain ⟨us, hpath⟩ := HPath.of_star hst
    have hrg : ∀ x, x ∉ Term.varsL b'.1 := (theorem5_a hP hI hwmH hpath hnil).1
    rw [hr] at hrg
    obtain ⟨π, hn⟩ := Star.node hst
    rw [hnil, hr] at hn
    obtain ⟨η, hη⟩ := exists_mgu (ts := ū) (us := Term.substL (Subst.zip (zs.map Prod.fst) w) ū)
      ⟨Subst.zip (zs.map Prod.fst) w, by rw [Term.substL_of_ground hrg]⟩
    obtain ⟨e, he, hπ⟩ := List.mem_map.1 ((hleaves π).2 ⟨_, hn⟩)
    have heq : e.2 = η := AnswerAt.unique htree (hπ ▸ hans e he) ⟨_, hn, hη⟩
    have hηu : Term.substL η ū = Term.substL (Subst.zip (zs.map Prod.fst) w) ū := by
      rw [hη.unif, Term.substL_of_ground hrg]
    refine List.mem_map.2 ⟨η, ?_, ?_⟩
    · rw [← hAY, ← heq]; exact List.mem_map_of_mem he
    · rw [← Subst.zip_map_self hl'.symm hnd]
      exact List.map_congr_left (fun x hx => Term.app_eq_of_substL_eq ū hηu x (hocc x hx))

/-! ### By induction on the levels -/

/-- **The outcomes agree with the perfect model below every level**, if they are those of the
traversals. -/
theorem outcomesAgree_below (hP : P.OkC cls) (hI : P.InterpGround)
    (hvar : ∀ p cs, P.predVariants p cs ↔ clauseVariants P.D cls p cs) (hS : P.AggSet)
    {ℓ : Sym → Nat} (hs : Stratified cls ℓ) {Δ : NCtx} (hsub : P.SubSearchOk Δ) :
    ∀ L, P.OutcomesAgreeBelow Δ (PerfectModel P cls Δ ℓ) ℓ L := by
  intro L
  induction L with
  | zero =>
    -- only built-ins: their trees have no negated call and no aggregate
    have hb : ∀ q : PredSym, q.Below ℓ 0 → ∀ ū : List Term,
        P.AgreeAt Δ (PerfectModel P cls Δ ℓ) (ū, [], .call q ū .nil) := by
      intro q hq ū
      cases q with
      | builtin b => exact Program.AgreeAt.of_basic trivial
      | user r => exact absurd hq (Nat.not_lt_zero _)
    exact ⟨fun hq hQ hv => (neg_agree hP hI hvar hS hs hsub hQ hv (hb _ hq _)).1,
      fun hq hQ hv => (neg_agree hP hI hvar hS hs hsub hQ hv (hb _ hq _)).2,
      fun hq hQ hnd hfr htg hz => agg_agree hP hI hvar hS hs hsub hQ hnd hfr htg hz (hb _ hq _)⟩
  | succ L ih =>
    -- the tree of a query of level at most `L` reads the outcomes below `L` only
    have hb : ∀ q : PredSym, q.Below ℓ (L + 1) → ∀ ū : List Term,
        P.AgreeAt Δ (PerfectModel P cls Δ ℓ) (ū, [], .call q ū .nil) := by
      intro q hq ū
      refine ih.at hP.variants hs ?_
      cases q with
      | builtin b => exact trivial
      | user r => exact ⟨Nat.le_of_lt_succ hq, trivial⟩
    exact ⟨fun hq hQ hv => (neg_agree hP hI hvar hS hs hsub hQ hv (hb _ hq _)).1,
      fun hq hQ hv => (neg_agree hP hI hvar hS hs hsub hQ hv (hb _ hq _)).2,
      fun hq hQ hnd hfr htg hz => agg_agree hP hI hvar hS hs hsub hQ hnd hfr htg hz (hb _ hq _)⟩

/-- **The outcomes of the sub-searches agree with the perfect model** (§4.3, "it uses (a) and
(b) for the levels below"): the hypothesis of Theorem 5 for the perfect model holds when the
outcomes are those of the traversals. -/
theorem outcomesAgree_perfect (hP : P.OkC cls) (hI : P.InterpGround)
    (hvar : ∀ p cs, P.predVariants p cs ↔ clauseVariants P.D cls p cs) (hS : P.AggSet)
    {ℓ : Sym → Nat} (hs : Stratified cls ℓ) {Δ : NCtx} (hsub : P.SubSearchOk Δ) :
    P.OutcomesAgree Δ (PerfectModel P cls Δ ℓ) :=
  Program.OutcomesAgree.of_below (outcomesAgree_below hP hI hvar hS hs hsub)

/-! ### Theorem 5(a) and (b) for the perfect model, from the traversals -/

/-- **Theorem 5(a) of v0.12**: every answer of a well-moded query is in the perfect model, at
the instance of the query, when the sub-searches' outcomes are those of the traversals. -/
theorem theorem5_a_v12 (hP : P.OkC cls) (hI : P.InterpGround)
    (hvar : ∀ p cs, P.predVariants p cs ↔ clauseVariants P.D cls p cs) (hS : P.AggSet)
    {ℓ : Sym → Nat} (hs : Stratified cls ℓ) {Δ : NCtx} (hsub : P.SubSearchOk Δ)
    {τs : List Ty} {p : Ref} {ū : List Term} {h₀ : List (Term × Ty)}
    (hroot : WellModedH P.D Δ τs (ū, h₀, .call (.user p) ū .nil)) {us : List Subst}
    {b' : HBranch} (hp : HPath P (ū, h₀, .call (.user p) ū .nil) us b') (hleaf : b'.2.2 = .nil) :
    PerfectModel P cls Δ ℓ p b'.1 :=
  theorem5_a_perfect_model hP hI hs (outcomesAgree_perfect hP hI hvar hS hs hsub) hS hroot hp hleaf

/-- **Theorem 5(b) of v0.12**: an atom of the perfect model is the answer of a success leaf of
the tree of its query, or the tree has a divergent node, when the sub-searches' outcomes are
those of the traversals. -/
theorem theorem5_b_v12 (hP : P.OkC cls) (hI : P.InterpGround)
    (hvar : ∀ p cs, P.predVariants p cs ↔ clauseVariants P.D cls p cs) (hS : P.AggSet)
    {ℓ : Sym → Nat} (hs : Stratified cls ℓ) {Δ : NCtx} (hsub : P.SubSearchOk Δ)
    {τs : List Ty} {p : Ref} {ū : List Term} {h₀ : List (Term × Ty)}
    (hroot : WellModedH P.D Δ τs (ū, h₀, .call (.user p) ū .nil)) {γ : Subst}
    (hγ : PerfectModel P cls Δ ℓ p (Term.substL γ ū)) :
    (∃ b', Star (HChild P) (ū, h₀, .call (.user p) ū .nil) b' ∧ b'.2.2 = .nil ∧
      b'.1 = Term.substL γ ū) ∨
    (∃ b', Star (HChild P) (ū, h₀, .call (.user p) ū .nil) b' ∧ P.Divergent b') :=
  theorem5_b_perfect_model hP hI hvar hs (outcomesAgree_perfect hP hI hvar hS hs hsub) hS hroot hγ

end StreamLog
