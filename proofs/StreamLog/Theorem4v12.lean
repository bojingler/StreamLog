/-
StreamLog v0.12.1, §4.3: **Theorem 4(b) of v0.12 at the level of results.** When the
depth-first search of a bulk query terminates, the set that `all` has collected is the set
that R-TAB-ALL and R-GPU-ALL compute from `ext(q)`.

v0.12 changes two things against v0.11's `Theorem4b`:

* the model is the perfect model (`Perfect`), and the search reaches its answers only where
  the outcomes of the sub-searches are those of their traversals (`Program.SubSearchOk`,
  Theorem 5(a)(b) of v0.12 in `Theorem5Levels`);
* `ext(q)` is computed per component with witnesses "values of their types that contain no
  name" (§3.6), that is the values of the empty world: it is the perfect model of the empty
  world, built by levels (`lemma7_v12`, `World12`). An answer of a query whose inputs have
  no names is in the model of the query's world iff it is in that of the empty world.

The reading of the bulk engine (`hext`): a row of the column types, made of values without
names, is in `bulkExt q` iff it is in the perfect model of the empty world at `q`. With
`Program.Ok.bulkTyped` (the rows of `bulkExt` are such rows), this says that `bulkExt q` is
`ext(q)` of §3.6. A divergent node cannot lie in a tree whose traversal is exhausted, so
completeness is unconditional here, as in v0.11.
-/
import StreamLog.World12
import StreamLog.Theorem4Bisim

namespace StreamLog

section Rows

variable {D : Decls} {Δ : NCtx}

/-- Inputs without variables are unchanged by a substitution. -/
theorem InpVW.subst {sig : List (IO × Ty)} {ū : List Term} (h : InpVW D Δ sig ū) (η : Subst) :
    InpVW D Δ sig (Term.substL η ū) := by
  intro e v hev hinp
  rw [Term.substL_eq_map, List.zip_map_right, List.mem_map] at hev
  obtain ⟨⟨e', u⟩, hmem, heq⟩ := hev
  simp only [Prod.map, id, Prod.mk.injEq] at heq
  obtain ⟨rfl, rfl⟩ := heq
  have hu := h e' u hmem hinp
  rw [Term.subst_eq_self (fun z hz => absurd hz (hu.1 z))]
  exact hu

/-- A row typed in `Δ` has values of `Δ` in every column. -/
theorem TyL.allVW : ∀ {sig : List (IO × Ty)} {vs : List Term},
    TyL D Δ Ctx.empty vs (sig.map Prod.snd) → vs.length = sig.length ∧ AllVW D Δ sig vs
  | [], [], _ => ⟨rfl, fun _ _ h => by simp at h⟩
  | (m, τ) :: sig, v :: vs, h => by
    cases h with
    | cons hty hrest =>
      obtain ⟨hl, hall⟩ := TyL.allVW hrest
      refine ⟨by simp [hl], fun e w hew => ?_⟩
      simp only [List.zip_cons_cons, List.mem_cons, Prod.mk.injEq] at hew
      rcases hew with ⟨rfl, rfl⟩ | hew
      · exact ⟨fun z hz => hty.vars_dom z hz rfl, hty⟩
      · exact hall e w hew
  | [], _ :: _, h => by cases h
  | _ :: _, [], h => by cases h

/-- Columns with values of `Δ` make a row typed in `Δ`. -/
theorem AllVW.tyL : ∀ {sig : List (IO × Ty)} {vs : List Term}, vs.length = sig.length →
    AllVW D Δ sig vs → TyL D Δ Ctx.empty vs (sig.map Prod.snd)
  | [], [], _, _ => .nil
  | (m, τ) :: sig, v :: vs, hl, h =>
    .cons (h (m, τ) v List.mem_cons_self).2
      (AllVW.tyL (by simpa using hl) (fun e w hew => h e w (List.mem_cons_of_mem _ hew)))
  | [], _ :: _, hl, _ => by simp at hl
  | _ :: _, [], hl, _ => by simp at hl

/-- The values of a row typed in `Δ` have no variables. -/
theorem TyL.ground_row {sig : List (IO × Ty)} {vs : List Term}
    (h : TyL D Δ Ctx.empty vs (sig.map Prod.snd)) : ∀ z, z ∉ Term.varsL vs := by
  intro z hz
  obtain ⟨v, hv, hzv⟩ := Term.mem_varsL.1 hz
  exact h.ground v hv z hzv

end Rows

variable {P : Program} {cls : Sym → List (List Var × Goal)}

/-- The signature of the root call of a well-moded query has the length of its arguments. -/
theorem WellModedH.call_sig {Δ : NCtx} {τs : List Ty} {q : Ref} {ū : List Term}
    {h₀ : List (Term × Ty)} (hroot : WellModedH P.D Δ τs (ū, h₀, .call (.user q) ū .nil))
    {sig : List (IO × Ty)} (hps : HasPredSig P.D (.user q) sig) : ū.length = sig.length := by
  obtain ⟨_, _, _, ht, _, _⟩ := hroot
  cases ht with
  | call hq _ =>
    obtain ⟨sig', hps', hqa, _⟩ := hq
    rw [HasPredSig.unique_user hps hps']
    exact hqa.length_eq.symm

/-- An exhausted traversal leaves a finite tree. -/
theorem finiteAt_of_exhausted {Δ : NCtx} {ū : List Term} {τs : List Ty} {p : PredSym}
    (h : TreeOk P cls Δ ū τs (rootBranch p ū)) {Y : List Subst} (hY : Trav P p ū ([], Y)) :
    FiniteAt P (rootBranch p ū) [] := by
  obtain ⟨V, _, hV, _⟩ := lemma8_exhausted h hY
  exact ⟨V, fun τ hτ => hV _ hτ⟩

/-- **Theorem 4(b) of v0.12, the answers.** Let the depth-first search for `q(ū)` be
exhausted with answers `Y`, the inputs of `ū` be values without names (relation values of
row types), and `bulkExt q` be `ext(q)` of §3.6: on rows of the column types made of values
without names, the perfect model of the empty world. Then `{ tη | η ∈ Y }` is `A_fix`, the
set of R-TAB-ALL and R-GPU-ALL; every answer is a row of `ext(q)` and every row that
unifies with `ū` is an answer. -/
theorem theorem4_b_answers_v12 (hP : P.OkC cls) (hS : P.AggSet) (hAV : P.AggValues)
    {ℓ : Sym → Nat} (hs : Stratified cls ℓ) {Δ : NCtx} (hsub : P.SubSearchOk Δ)
    {τs τs' : List Ty} {q : Ref} {ū : List Term} {h₀ : List (Term × Ty)}
    (h : TreeOk P cls Δ ū τs (rootBranch (.user q) ū))
    (hroot : WellModedH P.D Δ τs' (ū, h₀, .call (.user q) ū .nil))
    {sig : List (IO × Ty)} (hps : HasPredSig P.D (.user q) sig)
    (hinp : InpVW P.D NCtx.empty sig ū)
    (hext : ∀ ā, TyL P.D NCtx.empty Ctx.empty ā (sig.map Prod.snd) →
      (P.bulkExt q.sym ā ↔ PerfectModel P cls NCtx.empty ℓ q ā))
    {Y : List Subst} (hY : Trav P (.user q) ū ([], Y)) (t : Term) :
    ∀ v, (∃ η, η ∈ Y ∧ v = t.subst η) ↔ BulkAns P t q.sym ū v := by
  obtain ⟨V, A, _, hAY, hans, _, hleaves⟩ := lemma8_exhausted h hY
  have hlen := hroot.call_sig hps
  have hB : BuiltinsOk P := hP.ok.builtins
  intro v
  constructor
  · -- an answer of the search is a row of ext(q)
    rintro ⟨η, hηY, rfl⟩
    rw [← hAY] at hηY
    obtain ⟨e, he', rfl⟩ := List.mem_map.1 hηY
    obtain ⟨r, hn, hη⟩ := hans e he'
    have hg := (theorem5_a_tree hP h.ground hroot hn).1
    obtain ⟨hh, hp⟩ := Node.hpath h.ok hroot hn
    obtain ⟨us, hpath⟩ := HPath.of_star hp
    have hm : PerfectModel P cls Δ ℓ q r :=
      theorem5_a_v12 hP h.ground h.variants hS hs hsub hroot hpath rfl
    have hr : Term.substL e.2 ū = r := hη.ground_row hg
    have hin : InpVW P.D NCtx.empty sig r := hr ▸ hinp.subst e.2
    have hrl : r.length = sig.length := by rw [← hr, Term.length_substL, hlen]
    obtain ⟨hiff, hall⟩ := lemma7_v12 hP.clauses hP.dataWF hB hAV hs Δ hps hrl hin
    have hm₀ := hiff.1 hm
    have hrow := AllVW.tyL hrl (hall hm₀)
    exact ⟨r, e.2, (hext r hrow).2 hm₀, hη, rfl⟩
  · -- a row of ext(q) that unifies with the query is an answer
    rintro ⟨ā, η', hā, hη', rfl⟩
    have hrow := hP.bulkTyped q sig ā hps hā
    have hm₀ := (hext ā hrow).1 hā
    have hg := hrow.ground_row
    obtain ⟨hal, hall⟩ := hrow.allVW
    obtain ⟨hiff, _⟩ := lemma7_v12 hP.clauses hP.dataWF hB hAV hs Δ hps hal
      (fun e w hew _ => hall e w hew)
    have hm := hiff.2 hm₀
    have hr : Term.substL η' ū = ā := hη'.ground_row hg
    rw [← hr] at hm
    rcases theorem5_b_v12 hP h.ground h.variants hS hs hsub hroot hm with
      ⟨b', hb, hnil, hb'⟩ | ⟨b', hb, hd⟩
    · obtain ⟨π, hn⟩ := Star.node hb
      rw [hnil, hb', hr] at hn
      obtain ⟨e, he', hπ⟩ := List.mem_map.1 ((hleaves π).2 ⟨ā, hn⟩)
      obtain ⟨r, hn', hηr⟩ := hπ ▸ hans e he'
      refine ⟨e.2, by rw [← hAY]; exact List.mem_map.2 ⟨e, he', rfl⟩, ?_⟩
      have hrg := (theorem5_a_tree hP h.ground hroot hn').1
      have he₁ : Term.substL e.2 ū = Term.substL η' ū := by
        rw [hηr.ground_row hrg, hr]
        obtain ⟨ρ, e₂⟩ := Node.variant h hn' hn
        simp only [Branch.ren, Prod.mk.injEq] at e₂
        rw [e₂.1]
        exact (Term.map_ren_fixed ρ (fun y hy => absurd hy (hrg y))).symm
      exact subst_eq_of_agree (hη'.dom_ground hg) (hηr.dom_ground hrg) he₁.symm t
    · exact absurd (finiteAt_of_exhausted h hY) (hd.not_finite hb)

/-- **Theorem 4(b) of v0.12 at the collection level**: an exhausted `all(t : q(ū))` has
collected exactly `A_fix`. -/
theorem theorem4_b_collection_v12 (hP : P.OkC cls) (hS : P.AggSet) (hAV : P.AggValues)
    {ℓ : Sym → Nat} (hs : Stratified cls ℓ) {Δ : NCtx} (hsub : P.SubSearchOk Δ)
    {τs τs' : List Ty} {q : Ref} {ū : List Term} {h₀ : List (Term × Ty)}
    (h : TreeOk P cls Δ ū τs (rootBranch (.user q) ū))
    (hroot : WellModedH P.D Δ τs' (ū, h₀, .call (.user q) ū .nil))
    {sig : List (IO × Ty)} (hps : HasPredSig P.D (.user q) sig)
    (hinp : InpVW P.D NCtx.empty sig ū)
    (hext : ∀ ā, TyL P.D NCtx.empty Ctx.empty ā (sig.map Prod.snd) →
      (P.bulkExt q.sym ā ↔ PerfectModel P cls NCtx.empty ℓ q ā))
    {Y : List Subst} (hY : Trav P (.user q) ū ([], Y)) {d t : Term} {Q : Proc}
    {A : List Term} (hinv : SearchInv P (.act (.all .dfs d t (.user q) ū) Q) [] A) :
    ∀ v, v ∈ A ↔ BulkAns P t q.sym ū v := fun v =>
  (lemma6_c_collection h hY hinv v).trans
    (theorem4_b_answers_v12 hP hS hAV hs hsub h hroot hps hinp hext hY t v)

/-! ### Theorem 4(b) of v0.12 as a weak bisimulation -/

section Bisim12

variable {Δ : NCtx} {τs τs' : List Ty} {q : Ref} {ū : List Term} {h₀ : List (Term × Ty)}
  {d t : Term} {Q : Proc} {ℓ : Sym → Nat} {sig : List (IO × Ty)}

/-- `CollectsBulk` for v0.12: on the empty stack the search has collected exactly the bulk
answers, `bulkExt` being the perfect model of the empty world. -/
theorem collectsBulk_v12 (hP : P.OkC cls) (hS : P.AggSet) (hAV : P.AggValues)
    (hs : Stratified cls ℓ) (hsub : P.SubSearchOk Δ)
    (h : TreeOk P cls Δ ū τs (rootBranch (.user q) ū))
    (hroot : WellModedH P.D Δ τs' (ū, h₀, .call (.user q) ū .nil))
    (hps : HasPredSig P.D (.user q) sig) (hinp : InpVW P.D NCtx.empty sig ū)
    (hext : ∀ ā, TyL P.D NCtx.empty Ctx.empty ā (sig.map Prod.snd) →
      (P.bulkExt q.sym ā ↔ PerfectModel P cls NCtx.empty ℓ q ā)) :
    CollectsBulk P d t q ū Q := by
  intro A hA
  obtain ⟨Y, hY, rfl⟩ := theorem5_d_all.1 hA
  intro v
  rw [← theorem4_b_answers_v12 hP hS hAV hs hsub h hroot hps hinp hext hY t v]
  constructor
  · intro hv
    obtain ⟨η, hη, rfl⟩ := List.mem_map.1 hv
    exact ⟨η, hη, rfl⟩
  · rintro ⟨η, hη, rfl⟩
    exact List.mem_map.2 ⟨η, hη, rfl⟩

/-- **Theorem 4(b) of v0.12, traces.** If the depth-first search terminates, a state with a
task at `all(t : q(ū))` before its query and the same state with the task at `tabled all` or
`@gpu all` have the same traces; `bulkExt` is the perfect model of the empty world. -/
theorem theorem4_b_traces_v12 (hP : P.OkC cls) (hS : P.AggSet) (hAV : P.AggValues)
    (hs : Stratified cls ℓ) (hsub : P.SubSearchOk Δ) {kd : AllKind} (hk : kd ≠ .dfs)
    (h : TreeOk P cls Δ ū τs (rootBranch (.user q) ū))
    (hroot : WellModedH P.D Δ τs' (ū, h₀, .call (.user q) ū .nil))
    (hps : HasPredSig P.D (.user q) sig) (hinp : InpVW P.D NCtx.empty sig ū)
    (hext : ∀ ā, TyL P.D NCtx.empty Ctx.empty ā (sig.map Prod.snd) →
      (P.bulkExt q.sym ā ↔ PerfectModel P cls NCtx.empty ℓ q ā))
    (hfin : FiniteAt P (rootBranch (.user q) ū) [])
    {i : Ident} {S S' : State} (hR : AllBulk P i kd d t q ū Q S S') (w : List Label) :
    WTrace P S w ↔ WTrace P S' w :=
  theorem4_b_traces hk h (collectsBulk_v12 hP hS hAV hs hsub h hroot hps hinp hext) hfin hR w

/-- **Theorem 4(b) of v0.12, completed traces.** If the depth-first search terminates, the
`all` side and the bulk side have the same completed traces, outcome labels included. -/
theorem theorem4_b_completed_v12 (hP : P.OkC cls) (hS : P.AggSet) (hAV : P.AggValues)
    (hs : Stratified cls ℓ) (hsub : P.SubSearchOk Δ) {kd : AllKind} (hk : kd ≠ .dfs)
    (h : TreeOk P cls Δ ū τs (rootBranch (.user q) ū))
    (hroot : WellModedH P.D Δ τs' (ū, h₀, .call (.user q) ū .nil))
    (hps : HasPredSig P.D (.user q) sig) (hinp : InpVW P.D NCtx.empty sig ū)
    (hext : ∀ ā, TyL P.D NCtx.empty Ctx.empty ā (sig.map Prod.snd) →
      (P.bulkExt q.sym ā ↔ PerfectModel P cls NCtx.empty ℓ q ā))
    (hfin : FiniteAt P (rootBranch (.user q) ū) [])
    {i : Ident} {S S' : State} (hR : AllBulk P i kd d t q ū Q S S') (w : List Label)
    (o : Label) : WCompleted P S w o ↔ WCompleted P S' w o :=
  theorem4_b_completed hk h (collectsBulk_v12 hP hS hAV hs hsub h hroot hps hinp hext) hfin hR w o

end Bisim12

end StreamLog
