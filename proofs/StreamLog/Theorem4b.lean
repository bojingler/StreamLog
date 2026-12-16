/-
StreamLog v0.11, §4.3: **Theorem 4(b) at the level of results**: when the depth-first
search for a query of a GPU-eligible predicate terminates, the set that `all` has
collected is the set that R-TAB-ALL and R-GPU-ALL compute, `A_fix = { tη | ā ∈ ext(p),
η = mgu(ū, ā) }`, with `ext(p)` the least fixpoint of `LeastModel.lean`.

The sketch of §4.3: by Theorem 5 and Lemma 6(c) a terminating `all` ends with
`A = { tη | η ∈ Ans(p(ū)) }`, and an instance `ūγ` is a computed answer iff `p(ūγ)` is in
the model, iff (Lemma 7) `ūγ ∈ ext(p)`. Two things the sketch passes over are made
explicit here:

* `ext(p)` has no instance, a query of the tree has one. The model of an eligible
  predicate is the same at every instance (`ModelAt.inst_inv`): a call's instance matters
  only through the types of the binders of the clauses it reads, which are closed for a
  predicate without type parameters (§1.9; stated as a hypothesis, `BindersClosed`, since
  the well-formedness of written types is not modelled, D8).
* An answer and a row give the same element of the set: two substitutions that map `ū`
  to the same ground row and act only on `vars(ū)` agree on every template
  (`subst_eq_of_agree`).

`theorem4_b_collection`: at exhaustion, the collected set (`SearchInv`, Lemma 6(c)) is
`BulkAns`. With Lemma 6(c) at the action level, R-ALL-DONE and R-TAB-ALL then compare
the destination with the same set value. The weak bisimulation of the full statement,
over executions, is not mechanized (deferred, D13).
-/
import StreamLog.Theorem5Tree
import StreamLog.Levels
import StreamLog.Theorem4

namespace StreamLog

variable {P : Program} {cls : Sym → List (List Var × Goal)}

/-! ### The model of an eligible predicate does not depend on the instance -/

/-- Every binder of the goal has a closed type. -/
def Goal.BindersClosed : Goal → Prop
  | .nil => True
  | .unify _ _ G => G.BindersClosed
  | .call _ _ G => G.BindersClosed
  | .ex _ τ G => τ.Closed ∧ G.BindersClosed
  | .neg _ _ G => G.BindersClosed
  | .agg _ _ zs _ _ G => (∀ z, z ∈ zs → z.2.Closed) ∧ G.BindersClosed

/-- The goal with the instances recorded at its calls forgotten. -/
def Goal.eraseI : Goal → Goal
  | .nil => .nil
  | .unify t₁ t₂ G => .unify t₁ t₂ G.eraseI
  | .call (.user p) ū G => .call (.user (Ref.plain p.sym)) ū G.eraseI
  | .call (.builtin b) ū G => .call (.builtin b) ū G.eraseI
  | .ex x τ G => .ex x τ G.eraseI
  | .neg (.user p) ū G => .neg (.user (Ref.plain p.sym)) ū G.eraseI
  | .neg (.builtin b) ū G => .neg (.builtin b) ū G.eraseI
  | .agg k d zs (.user p) ū G => .agg k d zs (.user (Ref.plain p.sym)) ū G.eraseI
  | .agg k d zs (.builtin b) ū G => .agg k d zs (.builtin b) ū G.eraseI

theorem Goal.eraseI_neg (q : PredSym) (ū : List Term) (G : Goal) :
    (Goal.neg q ū G).eraseI = .neg q.erase ū G.eraseI := by cases q <;> rfl

theorem Goal.eraseI_agg (k : AggKind) (d : Term) (zs : List (Var × Ty)) (p : PredSym)
    (ū : List Term) (G : Goal) :
    (Goal.agg k d zs p ū G).eraseI = .agg k d zs p.erase ū G.eraseI := by cases p <;> rfl

/-- With closed binders, an instance changes only the instances recorded at calls. -/
theorem Goal.eraseI_tsubst (s : Inst) : ∀ {G : Goal}, G.BindersClosed →
    (G.tsubst s).eraseI = G.eraseI
  | .nil, _ => rfl
  | .unify _ _ G, h => by
    simp only [Goal.tsubst, Goal.eraseI, Goal.eraseI_tsubst s (G := G) h]
  | .call (.user _) _ G, h => by
    simp only [Goal.tsubst, PredSym.tsubst, Ref.tsubst, Goal.eraseI,
      Goal.eraseI_tsubst s (G := G) h]
  | .call (.builtin _) _ G, h => by
    simp only [Goal.tsubst, PredSym.tsubst, Goal.eraseI, Goal.eraseI_tsubst s (G := G) h]
  | .ex _ τ G, h => by
    simp only [Goal.tsubst, Goal.eraseI, h.1.isubst_eq, Goal.eraseI_tsubst s (G := G) h.2]
  | .neg (.user _) _ G, h => by
    simp only [Goal.tsubst, PredSym.tsubst, Ref.tsubst, Goal.eraseI,
      Goal.eraseI_tsubst s (G := G) h]
  | .neg (.builtin _) _ G, h => by
    simp only [Goal.tsubst, PredSym.tsubst, Goal.eraseI, Goal.eraseI_tsubst s (G := G) h]
  | .agg _ _ zs (.user _) _ G, h => by
    have hz : (zs.map fun z => (z.1, z.2.isubst s)) = zs :=
      (List.map_congr_left (fun z hz => by rw [(h.1 z hz).isubst_eq])).trans (by simp)
    simp only [Goal.tsubst, PredSym.tsubst, Ref.tsubst, Goal.eraseI, hz,
      Goal.eraseI_tsubst s (G := G) h.2]
  | .agg _ _ zs (.builtin _) _ G, h => by
    have hz : (zs.map fun z => (z.1, z.2.isubst s)) = zs :=
      (List.map_congr_left (fun z hz => by rw [(h.1 z hz).isubst_eq])).trans (by simp)
    simp only [Goal.tsubst, PredSym.tsubst, Goal.eraseI, hz, Goal.eraseI_tsubst s (G := G) h.2]

/-- A derivation depends on the instances recorded at the calls of its goal only through
the clauses they read; where those have closed binders, not at all. `Ok` is a set of
predicates closed under the calls of their clauses, whose clauses have closed binders. -/
theorem Derives.eraseI {W : Ty → Term → Prop} {Ok : Sym → Prop}
    (hcl : ∀ q, Ok q → ∀ c, c ∈ cls q → c.2.BindersClosed ∧ ∀ q', c.2.Calls q' → Ok q')
    {σ : Subst} {G : Goal} (h : Derives P cls W σ G) :
    (∀ q, G.Calls q → Ok q) → ∀ G', G'.eraseI = G.eraseI → Derives P cls W σ G' := by
  induction h with
  | nil =>
    intro _ G' hG
    cases G' with
    | nil => exact .nil
    | unify => simp [Goal.eraseI] at hG
    | call p => cases p <;> simp [Goal.eraseI] at hG
    | ex => simp [Goal.eraseI] at hG
    | neg p => cases p <;> simp [Goal.eraseI] at hG
    | agg _ _ _ p => cases p <;> simp [Goal.eraseI] at hG
  | @unify σ t₁ t₂ G he _ ih =>
    intro hok G' hG
    cases G' with
    | unify t₁' t₂' G₁ =>
      simp only [Goal.eraseI, Goal.unify.injEq] at hG
      obtain ⟨rfl, rfl, hG⟩ := hG
      exact .unify he (ih hok G₁ hG)
    | nil => simp [Goal.eraseI] at hG
    | call p => cases p <;> simp [Goal.eraseI] at hG
    | ex => simp [Goal.eraseI] at hG
    | neg p => cases p <;> simp [Goal.eraseI] at hG
    | agg _ _ _ p => cases p <;> simp [Goal.eraseI] at hG
  | @ex σ x τ G v hv _ ih =>
    intro hok G' hG
    cases G' with
    | ex x' τ' G₁ =>
      simp only [Goal.eraseI, Goal.ex.injEq] at hG
      obtain ⟨rfl, rfl, hG⟩ := hG
      exact .ex v hv (ih hok G₁ hG)
    | nil => simp [Goal.eraseI] at hG
    | unify => simp [Goal.eraseI] at hG
    | call p => cases p <;> simp [Goal.eraseI] at hG
    | neg p => cases p <;> simp [Goal.eraseI] at hG
    | agg _ _ _ p => cases p <;> simp [Goal.eraseI] at hG
  | @builtin σ b ū G sch hb hc _ ih =>
    intro hok G' hG
    cases G' with
    | call p ū' G₁ =>
      cases p with
      | builtin b' =>
        simp only [Goal.eraseI, Goal.call.injEq, PredSym.builtin.injEq] at hG
        obtain ⟨rfl, rfl, hG⟩ := hG
        exact .builtin hb hc (ih (fun q hq => hok q hq) G₁ hG)
      | user => simp [Goal.eraseI] at hG
    | nil => simp [Goal.eraseI] at hG
    | unify => simp [Goal.eraseI] at hG
    | ex => simp [Goal.eraseI] at hG
    | neg p => cases p <;> simp [Goal.eraseI] at hG
    | agg _ _ _ p => cases p <;> simp [Goal.eraseI] at hG
  | @call σ p ū G c σ' hc hlen hpar _ _ ihb ihg =>
    intro hok G' hG
    have hp : Ok p.sym := hok p.sym (Or.inl rfl)
    obtain ⟨hbc, hcalls⟩ := hcl p.sym hp c hc
    cases G' with
    | call p' ū' G₁ =>
      cases p' with
      | user p' =>
        simp only [Goal.eraseI, Goal.call.injEq, PredSym.user.injEq, Ref.plain,
          Ref.mk.injEq] at hG
        obtain ⟨⟨hsym, _⟩, rfl, hG⟩ := hG
        have hc' : c ∈ cls p'.sym := hsym ▸ hc
        refine .call σ' hc' hlen hpar ?_ (ihg (fun q hq => hok q (Or.inr hq)) G₁ hG)
        refine ihb (fun q hq => hcalls q ((Goal.calls_tsubst _ _ q).1 hq)) _ ?_
        rw [Goal.eraseI_tsubst _ hbc, Goal.eraseI_tsubst _ hbc]
      | builtin => simp [Goal.eraseI] at hG
    | nil => simp [Goal.eraseI] at hG
    | unify => simp [Goal.eraseI] at hG
    | ex => simp [Goal.eraseI] at hG
    | neg p => cases p <;> simp [Goal.eraseI] at hG
    | agg _ _ _ p => cases p <;> simp [Goal.eraseI] at hG
  -- The outcomes of the levels below are read with the instance erased.
  | @neg σ q ū G hn _ ih =>
    intro hok G' hG
    have hokG : ∀ q', G.Calls q' → Ok q' := by
      intro q' hq'
      cases q with
      | user r => exact hok q' (Or.inr hq')
      | builtin b => exact hok q' hq'
    rw [Goal.eraseI_neg] at hG
    cases G' with
    | neg q₁ ū₁ G₁ =>
      simp only [Goal.eraseI_neg, Goal.neg.injEq] at hG
      obtain ⟨hq, rfl, hG⟩ := hG
      refine .neg ?_ (ih hokG G₁ hG)
      obtain ⟨h₁, h₂⟩ := hn
      exact ⟨h₁, by rw [hq]; exact h₂⟩
    | nil => simp [Goal.eraseI] at hG
    | unify => simp [Goal.eraseI] at hG
    | call p => cases p <;> simp [Goal.eraseI] at hG
    | ex => simp [Goal.eraseI] at hG
    | agg _ _ _ p => cases p <;> simp [Goal.eraseI] at hG
  | @agg σ k d zs p ū G ha _ ih =>
    intro hok G' hG
    have hokG : ∀ q', G.Calls q' → Ok q' := by
      intro q' hq'
      cases p with
      | user r => exact hok q' (Or.inr hq')
      | builtin b => exact hok q' hq'
    rw [Goal.eraseI_agg] at hG
    cases G' with
    | agg k₁ d₁ zs₁ p₁ ū₁ G₁ =>
      simp only [Goal.eraseI_agg, Goal.agg.injEq] at hG
      obtain ⟨rfl, rfl, rfl, hp, rfl, hG⟩ := hG
      refine .agg ?_ (ih hokG G₁ hG)
      obtain ⟨hgv, S, h₁, h₂⟩ := ha
      exact ⟨hgv, S, by rw [hp]; exact h₁, h₂⟩
    | nil => simp [Goal.eraseI] at hG
    | unify => simp [Goal.eraseI] at hG
    | call p => cases p <;> simp [Goal.eraseI] at hG
    | ex => simp [Goal.eraseI] at hG
    | neg p => cases p <;> simp [Goal.eraseI] at hG

/-- **The model of a predicate reachable from an eligible one is the same at every
instance**, where the clauses reachable have closed binders. -/
theorem ModelAt.inst_inv {root : Sym}
    (hbc : ∀ q, PReach cls root q → ∀ c, c ∈ cls q → c.2.BindersClosed)
    {Δ : NCtx} {q : Sym} (hq : PReach cls root q) {s s' : Inst} {vs : List Term}
    (h : ModelAt P cls Δ ⟨q, s⟩ vs) : ModelAt P cls Δ ⟨q, s'⟩ vs :=
  Derives.eraseI (Ok := PReach cls root)
    (fun q hq c hc => ⟨hbc q hq c hc, fun q' hq' => .step hq hc hq'⟩) h
    (fun q' hq' => by
      simp only [Goal.Calls] at hq'
      rcases hq' with rfl | h
      · exact hq
      · exact absurd h (by simp))
    _ (by simp [Goal.eraseI, Ref.plain])

/-! ### Substitutions that agree on the variables of the query -/

mutual
theorem Term.app_eq_of_subst_eq {θ θ' : Subst} :
    ∀ (t : Term), t.subst θ = t.subst θ' → ∀ x, x ∈ t.vars → θ.app x = θ'.app x
  | .var y, h, x, hx => by
    simp only [Term.vars, List.mem_singleton] at hx
    subst hx
    simpa [Term.subst] using h
  | .const _, _, x, hx => by simp [Term.vars] at hx
  | .con _ args, h, x, hx => by
    simp only [Term.subst, Term.con.injEq, true_and] at h
    exact Term.app_eq_of_substL_eq args h x hx
  | .name _, _, x, hx => by simp [Term.vars] at hx
  | .setv vs, h, x, hx => by
    simp only [Term.subst, Term.setv.injEq] at h
    exact Term.app_eq_of_substL_eq vs h x hx
theorem Term.app_eq_of_substL_eq {θ θ' : Subst} :
    ∀ (ts : List Term), Term.substL θ ts = Term.substL θ' ts →
      ∀ x, x ∈ Term.varsL ts → θ.app x = θ'.app x
  | [], _, x, hx => by simp [Term.varsL] at hx
  | t :: ts, h, x, hx => by
    simp only [Term.substL, List.cons.injEq] at h
    simp only [Term.varsL, List.mem_append] at hx
    rcases hx with hx | hx
    · exact Term.app_eq_of_subst_eq t h.1 x hx
    · exact Term.app_eq_of_substL_eq ts h.2 x hx
end

/-- Two substitutions that act only on `vars(ū)` and map `ū` alike agree on every term. -/
theorem subst_eq_of_agree {η η' : Subst} {ū : List Term}
    (hd : ∀ x, η x ≠ none → x ∈ Term.varsL ū) (hd' : ∀ x, η' x ≠ none → x ∈ Term.varsL ū)
    (he : Term.substL η ū = Term.substL η' ū) (t : Term) : t.subst η = t.subst η' :=
  Term.subst_congr t (fun x _ => by
    by_cases hx : x ∈ Term.varsL ū
    · exact Term.app_eq_of_substL_eq ū he x hx
    · have h1 : η x = none := by
        cases e : η x with
        | none => rfl
        | some _ => exact absurd (hd x (by rw [e]; simp)) hx
      have h2 : η' x = none := by
        cases e : η' x with
        | none => rfl
        | some _ => exact absurd (hd' x (by rw [e]; simp)) hx
      rw [Subst.app_of_none h1, Subst.app_of_none h2])

/-- An mgu of `ū` with a ground row acts only on `vars(ū)`. -/
theorem IsMgu.dom_ground {η : Subst} {ū ā : List Term} (hη : IsMgu η ū ā)
    (hg : ∀ z, z ∉ Term.varsL ā) : ∀ x, η x ≠ none → x ∈ Term.varsL ū := fun x hx =>
  (hη.dom x hx).resolve_right (hg x)

/-- An mgu of `ū` with a ground row maps `ū` to it. -/
theorem IsMgu.ground_row {η : Subst} {ū ā : List Term} (hη : IsMgu η ū ā)
    (hg : ∀ z, z ∉ Term.varsL ā) : Term.substL η ū = ā := by
  rw [hη.unif, Term.substL_of_ground hg]

/-! ### Theorem 4(b), the collected set -/

/-- The rows of `ext(p)` are ground. -/
theorem InExt.ground (hok : P.ClausesOk cls) (hD : P.D.DataWF) {root : Sym}
    (he : Eligible P cls root) {Δ : NCtx} {ā : List Term} (h : InExt P cls root Δ root ā) :
    ∀ z, z ∉ Term.varsL ā := by
  obtain ⟨sig, hsig, _⟩ := he.outs root .refl
  have hrows := (lemma7_rows hok hD he .refl (inExt_model h) hsig).2
  intro z hz
  obtain ⟨v, hv, hzv⟩ := Term.mem_varsL.1 hz
  rw [(hrows v hv).1.vars_nil] at hzv
  cases hzv

/-- **Theorem 4(b), the collected set.** Let `q` be GPU-eligible, with `bulkExt` its
`ext(q)` (the `InExt` of `LeastModel`), and let the depth-first search for `q(ū)` be
exhausted with answers `Y`. Then `{ tη | η ∈ Y }`, the set that `all(t : q(ū))` has
collected (Lemma 6(c)), is `A_fix`, the set of R-TAB-ALL and R-GPU-ALL. -/
theorem theorem4_b_answers {Δ : NCtx} {τs τs' : List Ty} {q : Ref} {ū : List Term}
    {h₀ : List (Term × Ty)} (h : TreeOk P cls Δ ū τs (rootBranch (.user q) ū)) (hP : P.OkC cls)
    (hroot : WellModedH P.D Δ τs' (ū, h₀, .call (.user q) ū .nil))
    (he : Eligible P cls q.sym)
    (hbc : ∀ q', PReach cls q.sym q' → ∀ c, c ∈ cls q' → c.2.BindersClosed)
    (hext : ∀ ā, P.bulkExt q.sym ā ↔ InExt P cls q.sym NCtx.empty q.sym ā)
    {Y : List Subst} (hY : Trav P (.user q) ū ([], Y)) (t : Term) :
    ∀ v, (∃ η, η ∈ Y ∧ v = t.subst η) ↔ BulkAns P t q.sym ū v := by
  obtain ⟨V, A, _, hAY, hans, _, hleaves⟩ := lemma8_exhausted h hY
  -- the query is typed at an instance substitution
  have hinst : InstSubst P.D q.inst := by
    obtain ⟨_, _, _, ht, _, _⟩ := hroot
    cases ht with
    | call hq _ =>
      obtain ⟨_, ⟨_, _, hi, _⟩, _, _⟩ := hq
      exact hi
  intro v
  constructor
  · -- an answer of the search is a row of ext(q)
    rintro ⟨η, hηY, rfl⟩
    rw [← hAY] at hηY
    obtain ⟨e, he', rfl⟩ := List.mem_map.1 hηY
    obtain ⟨r, hn, hη⟩ := hans e he'
    obtain ⟨hg, hd⟩ := theorem5_a_tree hP h.ground hroot hn
    have hm : Model P cls Δ q.sym r := ⟨q.inst, hinst, hd⟩
    have hx : InExt P cls q.sym NCtx.empty q.sym r :=
      (model_inExt hP.clauses hP.dataWF he .refl hm).world
    exact ⟨r, e.2, (hext r).2 hx, hη, rfl⟩
  · -- a row of ext(q) is an answer of the search
    rintro ⟨ā, η', hā, hη', rfl⟩
    have hx := (hext ā).1 hā
    have hg := InExt.ground hP.clauses hP.dataWF he hx
    obtain ⟨s, hs, hm⟩ := inExt_model (Δ := Δ) hx.world
    have hm' : ModelAt P cls Δ q ā := ModelAt.inst_inv hbc .refl hm
    rw [← hη'.ground_row hg] at hm'
    obtain ⟨π, η, ha, hηe⟩ := theorem5_b_tree hP h.ground h.variants hroot hm'.query
    obtain ⟨e, he', hπ⟩ := List.mem_map.1 ((hleaves π).2 (let ⟨r, hn, _⟩ := ha; ⟨r, hn⟩))
    have heq : e.2 = η := AnswerAt.unique h (hπ ▸ hans e he') ha
    refine ⟨η, by rw [← hAY]; exact List.mem_map.2 ⟨e, he', heq⟩, ?_⟩
    obtain ⟨r, hn, hηr⟩ := ha
    have hrg := (theorem5_a_tree hP h.ground hroot hn).1
    exact subst_eq_of_agree (hη'.dom_ground hg) (hηr.dom_ground hrg) hηe.symm t

/-- **Theorem 4(b) at the collection level**: an exhausted `all(t : q(ū))` has collected
exactly `A_fix`. -/
theorem theorem4_b_collection {Δ : NCtx} {τs τs' : List Ty} {q : Ref} {ū : List Term}
    {h₀ : List (Term × Ty)} (h : TreeOk P cls Δ ū τs (rootBranch (.user q) ū)) (hP : P.OkC cls)
    (hroot : WellModedH P.D Δ τs' (ū, h₀, .call (.user q) ū .nil))
    (he : Eligible P cls q.sym)
    (hbc : ∀ q', PReach cls q.sym q' → ∀ c, c ∈ cls q' → c.2.BindersClosed)
    (hext : ∀ ā, P.bulkExt q.sym ā ↔ InExt P cls q.sym NCtx.empty q.sym ā)
    {Y : List Subst} (hY : Trav P (.user q) ū ([], Y)) {d t : Term} {Q : Proc}
    {A : List Term} (hinv : SearchInv P (.act (.all .dfs d t (.user q) ū) Q) [] A) :
    ∀ v, v ∈ A ↔ BulkAns P t q.sym ū v := fun v =>
  (lemma6_c_collection h hY hinv v).trans (theorem4_b_answers h hP hroot he hbc hext hY t v)

end StreamLog
