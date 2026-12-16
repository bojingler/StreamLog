/-
Theorem 4(b) as a weak bisimulation (§4.3): if the depth-first search of a GPU-eligible
query terminates, a state with a task at `all(t : q(ū))` and the same state with that task
at `tabled all` or `@gpu all` are weakly bisimilar.

The witness is the sketch's `𝓡` (`AllBulk`): the task is at `all` before its query or at a
search configuration reached from the root, the other is at the bulk form, and everything
else is the same. The transfer conditions:

* `theorem4_b_forth`: a step of the `all` side is a `τ` step of the search (R-QUERY,
  R-SEARCH, R-ALL-ANS), after which the pair is still in `𝓡`, or it is matched by the same
  step of the bulk side: a step of another task (the task at the query has the same binders
  on both sides), or R-ALL-DONE / R-ALL-FAIL by R-TAB-ALL / R-TAB-FAIL with the same set
  value, since the search has collected exactly the bulk answers (5(d) and 4(b) at the level
  of results), into the same state.
* `theorem4_b_back`: a step of the bulk side is matched by finitely many `τ` steps of the
  search and the same step: a step of another task directly; R-TAB-ALL / R-TAB-FAIL by the
  rest of the search, which is finite because the tree is (`trav_finish`: from every
  configuration of the traversal of a finite tree the traversal reaches the empty stack),
  followed by R-ALL-DONE / R-ALL-FAIL, into the same state.

With `Id`, `𝓡 ∪ 𝓡⁻¹ ∪ Id` is the weak bisimulation of the sketch; the two keywords are
alike by Theorem 4(a) (`theorem4_a_bisim`).
-/
import StreamLog.Theorem4b
import StreamLog.Consumers
import StreamLog.Leftmost

namespace StreamLog

variable {P : Program} {cls : Sym → List (List Var × Goal)}

/-! ### Tasks in states -/

theorem setAt_self (T : Tasks) (i : Ident) (o : Option Task) : setAt T i o i = o := by
  unfold setAt
  simp

theorem setAt_of_eq (T : Tasks) (i : Ident) : setAt T i (T i) = T := by
  funext k
  unfold setAt
  by_cases hk : k = i
  · subst hk
    simp
  · simp [hk]

/-- The binders the other tasks see are the same in two states that agree but at `i`, where
the two tasks have the same binders. -/
theorem others_eq_of {S S' : State} {i a : Ident} {t₀ t₀' : Task}
    (hj : ∀ j, j ≠ i → S'.T j = S.T j) (hi : S.T i = some t₀) (hi' : S'.T i = some t₀')
    (hbn : t₀'.proc.bn = t₀.proc.bn) :
    (fun c => ∃ j tj, j ≠ a ∧ S'.T j = some tj ∧ c ∈ tj.proc.bn) =
      (fun c => ∃ j tj, j ≠ a ∧ S.T j = some tj ∧ c ∈ tj.proc.bn) := by
  funext c
  apply propext
  constructor
  · rintro ⟨j, tj, hja, hTj, hc⟩
    by_cases hji : j = i
    · subst hji
      rw [hi'] at hTj
      cases hTj
      exact ⟨j, t₀, hja, hi, hbn ▸ hc⟩
    · exact ⟨j, tj, hja, by rw [← hj j hji]; exact hTj, hc⟩
  · rintro ⟨j, tj, hja, hTj, hc⟩
    by_cases hji : j = i
    · subst hji
      rw [hi] at hTj
      cases hTj
      exact ⟨j, t₀', hja, hi', hbn.symm ▸ hc⟩
    · exact ⟨j, tj, hja, by rw [hj j hji]; exact hTj, hc⟩

/-- A step of a task other than `i` is a step, with the same label, in every state that agrees
with this one but at `i`, where the task has the same binders; the two results agree but at
`i` again, where the tasks are unchanged. -/
theorem TStep.transport {S S' : State} {i a : Ident} {ℓ : Label} {S₁ : State} {t₀ t₀' : Task}
    (hs : TStep P S ℓ a S₁) (hai : a ≠ i) (hΦ : S'.Φ = S.Φ) (hM : S'.M = S.M)
    (hj : ∀ j, j ≠ i → S'.T j = S.T j) (hi : S.T i = some t₀) (hi' : S'.T i = some t₀')
    (hbn : t₀'.proc.bn = t₀.proc.bn) :
    ∃ S₁', TStep P S' ℓ a S₁' ∧ S₁'.Φ = S₁.Φ ∧ S₁'.M = S₁.M ∧ S₁.T i = some t₀ ∧
      S₁'.T i = some t₀' ∧ ∀ j, j ≠ i → S₁'.T j = S₁.T j := by
  have hoth := others_eq_of (a := a) hj hi hi' hbn
  have hTa : S'.T a = S.T a := hj a hai
  have hne : ∀ j, S.T j = none → j ≠ i := fun j hj' e => by
    subst e
    rw [hi] at hj'
    cases hj'
  cases hs with
  | «local» ht hl =>
    refine ⟨_, TStep.local (hTa ▸ ht) (by rw [hoth, hΦ, hM]; exact hl), rfl, rfl, ?_, ?_,
      setAt_agree hj a _⟩
    · show setAt S.T a _ i = _
      rw [setAt_ne_apply hai]
      exact hi
    · show setAt S'.T a _ i = _
      rw [setAt_ne_apply hai]
      exact hi'
  | done ht =>
    refine ⟨_, TStep.done (hTa ▸ ht), hΦ, hM, ?_, ?_, setAt_agree hj a _⟩
    · show setAt S.T a _ i = _
      rw [setAt_ne_apply hai]
      exact hi
    · show setAt S'.T a _ i = _
      rw [setAt_ne_apply hai]
      exact hi'
  | par ht hj₁ hk₁ hjk =>
    rename_i j₁ k₁ Q₁ Q₂
    have h₁ : j₁ ≠ i := hne j₁ hj₁
    have h₂ : k₁ ≠ i := hne k₁ hk₁
    refine ⟨_, TStep.par (hTa ▸ ht) (by rw [hj j₁ h₁]; exact hj₁) (by rw [hj k₁ h₂]; exact hk₁)
      hjk, hΦ, hM, ?_, ?_, setAt_agree (setAt_agree (setAt_agree hj a _) j₁ _) k₁ _⟩
    · show setAt (setAt (setAt S.T a none) j₁ _) k₁ _ i = _
      rw [setAt_ne_apply h₂, setAt_ne_apply h₁, setAt_ne_apply hai]
      exact hi
    · show setAt (setAt (setAt S'.T a none) j₁ _) k₁ _ i = _
      rw [setAt_ne_apply h₂, setAt_ne_apply h₁, setAt_ne_apply hai]
      exact hi'
  | spawn ht hj₁ =>
    rename_i j₁ _ _ _
    have h₁ : j₁ ≠ i := hne j₁ hj₁
    refine ⟨_, TStep.spawn (hTa ▸ ht) (by rw [hj j₁ h₁]; exact hj₁), hΦ, hM, ?_, ?_,
      setAt_agree (setAt_agree hj a _) j₁ _⟩
    · show setAt (setAt S.T a _) j₁ _ i = _
      rw [setAt_ne_apply h₁, setAt_ne_apply hai]
      exact hi
    · show setAt (setAt S'.T a _) j₁ _ i = _
      rw [setAt_ne_apply h₁, setAt_ne_apply hai]
      exact hi'
  | error ht hr =>
    refine ⟨_, TStep.error (hTa ▸ ht) (hΦ ▸ hr), ?_, hM, ?_, ?_, setAt_agree hj a _⟩
    · show poison S'.Φ _ _ = poison S.Φ _ _
      rw [hΦ]
    · show setAt S.T a _ i = _
      rw [setAt_ne_apply hai]
      exact hi
    · show setAt S'.T a _ i = _
      rw [setAt_ne_apply hai]
      exact hi'

/-- The search steps of task `i` are `τ` steps of the state that change only that task. -/
theorem search_lift {H : Proc} {i : Ident} {c c' : Stack × List Term}
    (hc : Star (SearchStep P H) c c') :
    ∀ S : State, S.T i = some ⟨H, .srch c.1 c.2⟩ →
      Star (fun X Y => TStep P X .tau i Y) S
        ⟨S.Φ, S.M, setAt S.T i (some ⟨H, .srch c'.1 c'.2⟩)⟩ := by
  induction hc with
  | refl =>
    intro S hS
    rw [← hS, setAt_of_eq]
    exact Star.refl
  | @tail b₁ c₁ _ hd ih =>
    intro S hS
    refine (ih S hS).tail ?_
    obtain ⟨_, _, _, hl⟩ := hd
    obtain ⟨-, -, -, hall⟩ := theorem5_e_local hl
    have hstep : TStep P ⟨S.Φ, S.M, setAt S.T i (some ⟨H, .srch b₁.1 b₁.2⟩)⟩ .tau i
        ⟨S.Φ, S.M, setAt (setAt S.T i (some ⟨H, .srch b₁.1 b₁.2⟩)) i
          (some ⟨H, .srch c₁.1 c₁.2⟩)⟩ :=
      TStep.local (setAt_self _ _ _) (hall _ _ _)
    rw [setAt_setAt] at hstep
    exact hstep

/-- The traversal of a finite tree reaches the empty stack from every configuration it
reaches: the entries of the stack are nodes with finite subtrees, in left-to-right order
(I2), and are traversed one after the other. -/
theorem trav_finish {Δ : NCtx} {ū : List Term} {τs : List Ty} {p : PredSym}
    (h : TreeOk P cls Δ ū τs (rootBranch p ū)) (hfin : FiniteAt P (rootBranch p ū) [])
    {c : IterCfg} (ht : Trav P p ū c) : ∃ Y', Star (DStep P ū) c ([], Y') := by
  obtain ⟨L, hL, hnodes, hord⟩ := lemma8_I2 h ht
  have hf : ∀ k, k ∈ L → FiniteAt P (rootBranch p ū) k.1 := fun k _ => by
    have := hfin.append k.1
    simpa using this
  obtain ⟨n, hn⟩ := finite_bound L hf
  obtain ⟨A, hs, _⟩ := traverse_list (traverse_finite h n) L hord hnodes hn [] c.2
  refine ⟨c.2 ++ A.map Prod.snd, ?_⟩
  rw [List.append_nil, hL] at hs
  exact hs

/-- The traversal from any configuration, followed by the task `all(t : p(ū))`. -/
theorem dstar_search {d t : Term} {p : PredSym} {ū : List Term} {Q : Proc} {c c' : IterCfg}
    (hc : Star (DStep P ū) c c') :
    Star (SearchStep P (.act (.all .dfs d t p ū) Q)) (c.1, c.2.map (fun η => t.subst η))
      (c'.1, c'.2.map (fun η => t.subst η)) := by
  induction hc with
  | refl => exact Star.refl
  | tail _ hd ih =>
    refine ih.tail ?_
    cases hd with
    | step hs => exact ⟨fun _ => False, fun _ => none, fun _ => none, .search QForm.all hs⟩
    | yield hη =>
      refine ⟨fun _ => False, fun _ => none, fun _ => none, ?_⟩
      rw [List.map_append]
      exact .allAns hη

/-! ### The relation and the transfer conditions -/

/-- `𝓡` of the sketch: task `i` is at `all(t : q(ū))` in `S`, before its query or at a search
configuration reached from the root, and at the bulk form with keyword `kd` in `S'`;
everything else is the same. -/
def AllBulk (P : Program) (i : Ident) (kd : AllKind) (d t : Term) (q : Ref) (ū : List Term)
    (Q : Proc) (S S' : State) : Prop :=
  S'.Φ = S.Φ ∧ S'.M = S.M ∧ (∀ j, j ≠ i → S'.T j = S.T j) ∧
    S'.T i = some ⟨.act (.all kd d t (.user q) ū) Q, .run⟩ ∧
    (S.T i = some ⟨.act (.all .dfs d t (.user q) ū) Q, .run⟩ ∨
      ∃ Ξ A, S.T i = some ⟨.act (.all .dfs d t (.user q) ū) Q, .srch Ξ A⟩ ∧
        Star (SearchStep P (.act (.all .dfs d t (.user q) ū) Q)) ([rootBranch (.user q) ū], [])
          (Ξ, A))

section Bisim

variable {Δ : NCtx} {τs τs' : List Ty} {q : Ref} {ū : List Term} {h₀ : List (Term × Ty)}
  {d t : Term} {Q : Proc}

/-- On the empty stack the search has collected exactly the bulk answers (5(d), and 4(b) at
the level of results). -/
theorem collected_bulk (h : TreeOk P cls Δ ū τs (rootBranch (.user q) ū)) (hP : P.OkC cls)
    (hroot : WellModedH P.D Δ τs' (ū, h₀, .call (.user q) ū .nil))
    (he : Eligible P cls q.sym)
    (hbc : ∀ q', PReach cls q.sym q' → ∀ c, c ∈ cls q' → c.2.BindersClosed)
    (hext : ∀ ā, P.bulkExt q.sym ā ↔ InExt P cls q.sym NCtx.empty q.sym ā) {A : List Term}
    (hA : Star (SearchStep P (.act (.all .dfs d t (.user q) ū) Q)) ([rootBranch (.user q) ū], [])
      ([], A)) :
    ∀ v, v ∈ A ↔ BulkAns P t q.sym ū v := by
  obtain ⟨Y, hY, rfl⟩ := theorem5_d_all.1 hA
  intro v
  rw [← theorem4_b_answers h hP hroot he hbc hext hY t v]
  constructor
  · intro hv
    obtain ⟨η, hη, rfl⟩ := List.mem_map.1 hv
    exact ⟨η, hη, rfl⟩
  · rintro ⟨η, hη, rfl⟩
    exact List.mem_map.2 ⟨η, hη, rfl⟩

/-- **Theorem 4(b), forth.** A step of the `all` side is a `τ` step of its search after which
the pair is still in `𝓡`, or it is matched by the same step of the bulk side, into the same
state or a pair in `𝓡`. -/
theorem theorem4_b_forth {kd : AllKind} (hk : kd ≠ .dfs)
    (h : TreeOk P cls Δ ū τs (rootBranch (.user q) ū)) (hP : P.OkC cls)
    (hroot : WellModedH P.D Δ τs' (ū, h₀, .call (.user q) ū .nil))
    (he : Eligible P cls q.sym)
    (hbc : ∀ q', PReach cls q.sym q' → ∀ c, c ∈ cls q' → c.2.BindersClosed)
    (hext : ∀ ā, P.bulkExt q.sym ā ↔ InExt P cls q.sym NCtx.empty q.sym ā)
    {i : Ident} {S S' : State} (hR : AllBulk P i kd d t q ū Q S S') {ℓ : Label} {a : Ident}
    {S₁ : State} (hs : TStep P S ℓ a S₁) :
    (ℓ = .tau ∧ a = i ∧ AllBulk P i kd d t q ū Q S₁ S') ∨
      ∃ S₁', TStep P S' ℓ a S₁' ∧ (S₁' = S₁ ∨ AllBulk P i kd d t q ū Q S₁ S₁') := by
  obtain ⟨hΦ, hM, hj, hi', hst⟩ := hR
  obtain ⟨st, hi, hst'⟩ : ∃ st, S.T i = some ⟨.act (.all .dfs d t (.user q) ū) Q, st⟩ ∧
      (st = .run ∨ ∃ Ξ A, st = .srch Ξ A ∧
        Star (SearchStep P (.act (.all .dfs d t (.user q) ū) Q)) ([rootBranch (.user q) ū], [])
          (Ξ, A)) := by
    rcases hst with hi | ⟨Ξ, A, hi, hp⟩
    · exact ⟨_, hi, Or.inl rfl⟩
    · exact ⟨_, hi, Or.inr ⟨Ξ, A, rfl, hp⟩⟩
  by_cases hai : a = i
  · subst hai
    have hoff : ∀ (o : Option Task) j, j ≠ a → S'.T j = setAt S.T a o j := fun o j hja => by
      rw [setAt_ne_apply (fun e => hja e.symm)]
      exact hj j hja
    cases hs with
    | «local» ht hl =>
      rw [hi] at ht
      cases ht
      rcases hst' with rfl | ⟨Ξ, A, rfl, hp⟩
      · cases hl with
        | query hq =>
          cases hq
          exact Or.inl ⟨rfl, rfl, hΦ, hM, hoff _, hi', Or.inr ⟨_, _, setAt_self _ _ _, Star.refl⟩⟩
        | bulkAll hk₀ _ _ => exact absurd rfl hk₀
      · cases hl with
        | search hq hs' =>
          exact Or.inl ⟨rfl, rfl, hΦ, hM, hoff _, hi',
            Or.inr ⟨_, _, setAt_self _ _ _, hp.tail ⟨fun _ => False, fun _ => none, fun _ => none, .search hq hs'⟩⟩⟩
        | allAns hη =>
          exact Or.inl ⟨rfl, rfl, hΦ, hM, hoff _, hi',
            Or.inr ⟨_, _, setAt_self _ _ _, hp.tail ⟨fun _ => False, fun _ => none, fun _ => none, .allAns hη⟩⟩⟩
        | allDone hset hθ =>
          refine Or.inr ⟨_, TStep.local hi'
            (.bulkAll hk (SetOf.congr (collected_bulk h hP hroot he hbc hext hp) hset) hθ),
            Or.inl ?_⟩
          rw [hΦ, hM, setAt_eq_of_agree hj]
    | done ht => rw [hi] at ht; cases ht
    | par ht _ _ _ => rw [hi] at ht; cases ht
    | spawn ht _ => rw [hi] at ht; cases ht
    | error ht hr =>
      rw [hi] at ht
      cases ht
      rcases hst' with rfl | ⟨Ξ, A, rfl, hp⟩
      · cases hr with
        | bulkFail hk₀ _ _ => exact absurd rfl hk₀
      · cases hr with
        | allFail hset hu =>
          refine Or.inr ⟨_, TStep.error hi'
            (.bulkFail hk (SetOf.congr (collected_bulk h hP hroot he hbc hext hp) hset) hu),
            Or.inl ?_⟩
          rw [hΦ, hM, setAt_eq_of_agree hj]
          rfl
  · obtain ⟨S₁', hs', hΦ₁, hM₁, hi₁, hi₁', hj₁⟩ := TStep.transport hs hai hΦ hM hj hi hi' rfl
    refine Or.inr ⟨S₁', hs', Or.inr ⟨hΦ₁, hM₁, hj₁, hi₁', ?_⟩⟩
    rcases hst' with rfl | ⟨Ξ, A, rfl, hp⟩
    · exact Or.inl hi₁
    · exact Or.inr ⟨Ξ, A, hi₁, hp⟩

/-- From a pair in `𝓡`, the `all` side finishes its search by `τ` steps of its own. -/
theorem reach_exhausted (h : TreeOk P cls Δ ū τs (rootBranch (.user q) ū))
    (hfin : FiniteAt P (rootBranch (.user q) ū) []) {kd : AllKind} {i : Ident} {S S' : State}
    (hR : AllBulk P i kd d t q ū Q S S') :
    ∃ A, Star (SearchStep P (.act (.all .dfs d t (.user q) ū) Q)) ([rootBranch (.user q) ū], [])
        ([], A) ∧
      Star (fun X Y => TStep P X .tau i Y) S
        ⟨S.Φ, S.M, setAt S.T i (some ⟨.act (.all .dfs d t (.user q) ū) Q, .srch [] A⟩)⟩ := by
  obtain ⟨_, _, _, _, hst⟩ := hR
  rcases hst with hi | ⟨Ξ, A, hi, hp⟩
  · obtain ⟨A', ht, _⟩ := lemma8_finite_root h hfin
    have hpath := (theorem5_d_all (d := d) (t := t) (Q := Q)).2 ⟨_, ht, rfl⟩
    refine ⟨_, hpath, ?_⟩
    have hq : TStep P S .tau i ⟨S.Φ, S.M,
        setAt S.T i (some ⟨.act (.all .dfs d t (.user q) ū) Q, .srch [rootBranch (.user q) ū] []⟩)⟩ :=
      TStep.local hi (.query QForm.all)
    have hrest := search_lift hpath ⟨S.Φ, S.M,
        setAt S.T i (some ⟨.act (.all .dfs d t (.user q) ū) Q, .srch [rootBranch (.user q) ū] []⟩)⟩
      (setAt_self _ _ _)
    dsimp only at hrest
    rw [setAt_setAt] at hrest
    exact (Star.single hq).trans hrest
  · obtain ⟨Y, hY, rfl⟩ := theorem5_d_all.1 hp
    obtain ⟨Y', hY'⟩ := trav_finish h hfin hY
    have hcont := dstar_search (d := d) (t := t) (p := .user q) (Q := Q) hY'
    exact ⟨_, hp.trans hcont, search_lift hcont S hi⟩

/-- **Theorem 4(b), back.** A step of the bulk side is matched by finitely many `τ` steps of
the search on the `all` side and the same step, into the same state or a pair in `𝓡`. -/
theorem theorem4_b_back {kd : AllKind} (hk : kd ≠ .dfs)
    (h : TreeOk P cls Δ ū τs (rootBranch (.user q) ū)) (hP : P.OkC cls)
    (hroot : WellModedH P.D Δ τs' (ū, h₀, .call (.user q) ū .nil))
    (he : Eligible P cls q.sym)
    (hbc : ∀ q', PReach cls q.sym q' → ∀ c, c ∈ cls q' → c.2.BindersClosed)
    (hext : ∀ ā, P.bulkExt q.sym ā ↔ InExt P cls q.sym NCtx.empty q.sym ā)
    (hfin : FiniteAt P (rootBranch (.user q) ū) [])
    {i : Ident} {S S' : State} (hR : AllBulk P i kd d t q ū Q S S') {ℓ : Label} {a : Ident}
    {S₁' : State} (hs' : TStep P S' ℓ a S₁') :
    ∃ S₂ S₁, Star (fun X Y => TStep P X .tau i Y) S S₂ ∧ TStep P S₂ ℓ a S₁ ∧
      (S₁ = S₁' ∨ AllBulk P i kd d t q ū Q S₁ S₁') := by
  obtain ⟨hΦ, hM, hj, hi', hst⟩ := hR
  have hR : AllBulk P i kd d t q ū Q S S' := ⟨hΦ, hM, hj, hi', hst⟩
  by_cases hai : a = i
  · subst hai
    obtain ⟨A, hpath, hτ⟩ := reach_exhausted h hfin hR
    have hS₂ : (⟨S.Φ, S.M, setAt S.T a (some ⟨.act (.all .dfs d t (.user q) ū) Q, .srch [] A⟩)⟩ :
        State).T a = some ⟨.act (.all .dfs d t (.user q) ū) Q, .srch [] A⟩ := setAt_self _ _ _
    have hcol := collected_bulk h hP hroot he hbc hext hpath
    cases hs' with
    | «local» ht hl =>
      rw [hi'] at ht
      cases ht
      obtain ⟨q', s, θ, hq, hset, hθ, rfl, rfl, rfl, rfl⟩ := LStep.bulk_inv hk hl
      cases hq
      refine ⟨_, _, hτ, TStep.local hS₂
        (.allDone (SetOf.congr (fun v => (hcol v).symm) hset) hθ), Or.inl ?_⟩
      show (⟨S.Φ, S.M, setAt (setAt S.T a _) a _⟩ : State) = ⟨S'.Φ, S'.M, setAt S'.T a _⟩
      rw [setAt_setAt, hΦ, hM, setAt_eq_of_agree hj]
    | done ht => rw [hi'] at ht; cases ht
    | par ht _ _ _ => rw [hi'] at ht; cases ht
    | spawn ht _ => rw [hi'] at ht; cases ht
    | error ht hr =>
      rw [hi'] at ht
      cases ht
      obtain ⟨q', s, hq, _, hset, hu, rfl⟩ := Raises.bulk_inv hr
      cases hq
      refine ⟨_, _, hτ, TStep.error hS₂
        (.allFail (SetOf.congr (fun v => (hcol v).symm) hset) hu), Or.inl ?_⟩
      show (⟨poison S.Φ _ _, S.M, setAt (setAt S.T a _) a none⟩ : State) =
        ⟨poison S'.Φ _ _, S'.M, setAt S'.T a none⟩
      rw [setAt_setAt, hΦ, hM, setAt_eq_of_agree hj]
      rfl
  · obtain ⟨st, hi, hst'⟩ : ∃ st, S.T i = some ⟨.act (.all .dfs d t (.user q) ū) Q, st⟩ ∧
        (st = .run ∨ ∃ Ξ A, st = .srch Ξ A ∧
          Star (SearchStep P (.act (.all .dfs d t (.user q) ū) Q)) ([rootBranch (.user q) ū], [])
            (Ξ, A)) := by
      rcases hst with hi | ⟨Ξ, A, hi, hp⟩
      · exact ⟨_, hi, Or.inl rfl⟩
      · exact ⟨_, hi, Or.inr ⟨Ξ, A, rfl, hp⟩⟩
    obtain ⟨S₁, hs, hΦ₁, hM₁, hi₁', hi₁, hj₁⟩ := TStep.transport hs' hai hΦ.symm hM.symm
      (fun j hji => (hj j hji).symm) hi' hi rfl
    refine ⟨S, S₁, Star.refl, hs, Or.inr ⟨hΦ₁.symm, hM₁.symm, fun j hji => (hj₁ j hji).symm,
      hi₁', ?_⟩⟩
    rcases hst' with rfl | ⟨Ξ, A, rfl, hp⟩
    · exact Or.inl hi₁
    · exact Or.inr ⟨Ξ, A, hi₁, hp⟩

end Bisim

/-! ### Traces -/

/-- A finite execution with its visible labels: `τ` steps are hidden, every other label of a
task's step is recorded (§3.2). -/
inductive WExec (P : Program) : State → List Label → State → Prop where
  | refl {S : State} : WExec P S [] S
  | tau {S S₁ S₂ : State} {w : List Label} {a : Ident} :
      TStep P S .tau a S₁ → WExec P S₁ w S₂ → WExec P S w S₂
  | vis {S S₁ S₂ : State} {w : List Label} {ℓ : Label} {a : Ident} :
      TStep P S ℓ a S₁ → ℓ ≠ .tau → WExec P S₁ w S₂ → WExec P S (ℓ :: w) S₂

/-- `w` is a trace of `S`: the visible labels of a finite execution from it. -/
def WTrace (P : Program) (S : State) (w : List Label) : Prop := ∃ S', WExec P S w S'

theorem WExec.trans {S S₁ S₂ : State} {w₁ w₂ : List Label} (h₁ : WExec P S w₁ S₁)
    (h₂ : WExec P S₁ w₂ S₂) : WExec P S (w₁ ++ w₂) S₂ := by
  induction h₁ with
  | refl => exact h₂
  | tau hs _ ih => exact .tau hs (ih h₂)
  | vis hs hne _ ih => exact .vis hs hne (ih h₂)

theorem WExec.of_taus {S S₁ : State} {i : Ident}
    (h : Star (fun X Y => TStep P X .tau i Y) S S₁) : WExec P S [] S₁ := by
  induction h with
  | refl => exact .refl
  | tail _ hs ih => exact ih.trans (.tau hs .refl)

section Traces

variable {Δ : NCtx} {τs τs' : List Ty} {q : Ref} {ū : List Term} {h₀ : List (Term × Ty)}
  {d t : Term} {Q : Proc}

/-- **Theorem 4(b), forth, for executions.** Every finite execution of the `all` side is
matched by one of the bulk side with the same visible labels. This direction does not need
the tree to be finite. -/
theorem theorem4_b_exec_forth {kd : AllKind} (hk : kd ≠ .dfs)
    (h : TreeOk P cls Δ ū τs (rootBranch (.user q) ū)) (hP : P.OkC cls)
    (hroot : WellModedH P.D Δ τs' (ū, h₀, .call (.user q) ū .nil))
    (he : Eligible P cls q.sym)
    (hbc : ∀ q', PReach cls q.sym q' → ∀ c, c ∈ cls q' → c.2.BindersClosed)
    (hext : ∀ ā, P.bulkExt q.sym ā ↔ InExt P cls q.sym NCtx.empty q.sym ā)
    {i : Ident} {S S' : State} (hR : AllBulk P i kd d t q ū Q S S') {w : List Label}
    {S₂ : State} (hx : WExec P S w S₂) :
    ∃ S₂', WExec P S' w S₂' ∧ (S₂' = S₂ ∨ AllBulk P i kd d t q ū Q S₂ S₂') := by
  induction hx generalizing S' with
  | refl => exact ⟨S', .refl, Or.inr hR⟩
  | tau hs hrest ih =>
    rcases theorem4_b_forth hk h hP hroot he hbc hext hR hs with
      ⟨_, _, hR₁⟩ | ⟨S₁', hs', e | hR₁⟩
    · exact ih hR₁
    · subst e
      exact ⟨_, .tau hs' hrest, Or.inl rfl⟩
    · obtain ⟨S₂', hx', hend⟩ := ih hR₁
      exact ⟨S₂', .tau hs' hx', hend⟩
  | vis hs hne hrest ih =>
    rcases theorem4_b_forth hk h hP hroot he hbc hext hR hs with
      ⟨hτ, _, _⟩ | ⟨S₁', hs', e | hR₁⟩
    · exact absurd hτ hne
    · subst e
      exact ⟨_, .vis hs' hne hrest, Or.inl rfl⟩
    · obtain ⟨S₂', hx', hend⟩ := ih hR₁
      exact ⟨S₂', .vis hs' hne hx', hend⟩

/-- **Theorem 4(b), back, for executions.** If the tree is finite, every finite execution of
the bulk side is matched by one of the `all` side with the same visible labels. -/
theorem theorem4_b_exec_back {kd : AllKind} (hk : kd ≠ .dfs)
    (h : TreeOk P cls Δ ū τs (rootBranch (.user q) ū)) (hP : P.OkC cls)
    (hroot : WellModedH P.D Δ τs' (ū, h₀, .call (.user q) ū .nil))
    (he : Eligible P cls q.sym)
    (hbc : ∀ q', PReach cls q.sym q' → ∀ c, c ∈ cls q' → c.2.BindersClosed)
    (hext : ∀ ā, P.bulkExt q.sym ā ↔ InExt P cls q.sym NCtx.empty q.sym ā)
    (hfin : FiniteAt P (rootBranch (.user q) ū) [])
    {i : Ident} {S S' : State} (hR : AllBulk P i kd d t q ū Q S S') {w : List Label}
    {S₂' : State} (hx : WExec P S' w S₂') :
    ∃ S₂, WExec P S w S₂ ∧ (S₂ = S₂' ∨ AllBulk P i kd d t q ū Q S₂ S₂') := by
  induction hx generalizing S with
  | refl => exact ⟨S, .refl, Or.inr hR⟩
  | tau hs' hrest ih =>
    obtain ⟨S₃, S₁, hτ, hs, e | hR₁⟩ := theorem4_b_back hk h hP hroot he hbc hext hfin hR hs'
    · subst e
      exact ⟨_, (WExec.of_taus hτ).trans (.tau hs hrest), Or.inl rfl⟩
    · obtain ⟨S₂, hx₂, hend⟩ := ih hR₁
      exact ⟨S₂, (WExec.of_taus hτ).trans (.tau hs hx₂), hend⟩
  | vis hs' hne hrest ih =>
    obtain ⟨S₃, S₁, hτ, hs, e | hR₁⟩ := theorem4_b_back hk h hP hroot he hbc hext hfin hR hs'
    · subst e
      exact ⟨_, (WExec.of_taus hτ).trans (.vis hs hne hrest), Or.inl rfl⟩
    · obtain ⟨S₂, hx₂, hend⟩ := ih hR₁
      exact ⟨S₂, (WExec.of_taus hτ).trans (.vis hs hne hx₂), hend⟩

/-- **Theorem 4(b), traces.** If the depth-first search terminates, a state with a task at
`all(t : q(ū))` before its query and the same state with the task at `tabled all` or
`@gpu all` have the same traces. -/
theorem theorem4_b_traces {kd : AllKind} (hk : kd ≠ .dfs)
    (h : TreeOk P cls Δ ū τs (rootBranch (.user q) ū)) (hP : P.OkC cls)
    (hroot : WellModedH P.D Δ τs' (ū, h₀, .call (.user q) ū .nil))
    (he : Eligible P cls q.sym)
    (hbc : ∀ q', PReach cls q.sym q' → ∀ c, c ∈ cls q' → c.2.BindersClosed)
    (hext : ∀ ā, P.bulkExt q.sym ā ↔ InExt P cls q.sym NCtx.empty q.sym ā)
    (hfin : FiniteAt P (rootBranch (.user q) ū) [])
    {i : Ident} {S S' : State} (hR : AllBulk P i kd d t q ū Q S S') (w : List Label) :
    WTrace P S w ↔ WTrace P S' w :=
  ⟨fun ⟨_, hx⟩ => let ⟨S₂', hx', _⟩ := theorem4_b_exec_forth hk h hP hroot he hbc hext hR hx
      ⟨S₂', hx'⟩,
    fun ⟨_, hx⟩ => let ⟨S₂, hx₂, _⟩ := theorem4_b_exec_back hk h hP hroot he hbc hext hfin hR hx
      ⟨S₂, hx₂⟩⟩

/-! ### Theorem 4(c) -/

/-- **Theorem 4(c), a step.** If the search diverges, every step of the `all` side keeps the
pair in `𝓡`: a step of the designated task is a `τ` step of its search, which never reaches
the empty stack, so the task never reaches its continuation and never fails; a step of
another task is matched by the same step of the bulk side. -/
theorem theorem4_c_step {kd : AllKind} (h : TreeOk P cls Δ ū τs (rootBranch (.user q) ū))
    (hinf : ¬ FiniteAt P (rootBranch (.user q) ū) [])
    {i : Ident} {S S' : State} (hR : AllBulk P i kd d t q ū Q S S') {ℓ : Label} {a : Ident}
    {S₁ : State} (hs : TStep P S ℓ a S₁) :
    (ℓ = .tau ∧ a = i ∧ AllBulk P i kd d t q ū Q S₁ S') ∨
      ∃ S₁', TStep P S' ℓ a S₁' ∧ AllBulk P i kd d t q ū Q S₁ S₁' := by
  obtain ⟨hΦ, hM, hj, hi', hst⟩ := hR
  obtain ⟨st, hi, hst'⟩ : ∃ st, S.T i = some ⟨.act (.all .dfs d t (.user q) ū) Q, st⟩ ∧
      (st = .run ∨ ∃ Ξ A, st = .srch Ξ A ∧
        Star (SearchStep P (.act (.all .dfs d t (.user q) ū) Q)) ([rootBranch (.user q) ū], [])
          (Ξ, A)) := by
    rcases hst with hi | ⟨Ξ, A, hi, hp⟩
    · exact ⟨_, hi, Or.inl rfl⟩
    · exact ⟨_, hi, Or.inr ⟨Ξ, A, rfl, hp⟩⟩
  have hexh : ∀ A, ¬ Star (SearchStep P (.act (.all .dfs d t (.user q) ū) Q))
      ([rootBranch (.user q) ū], []) ([], A) := fun A hp =>
    hinf ((theorem5_d_all_exhausted h).1 ⟨A, hp⟩)
  by_cases hai : a = i
  · subst hai
    have hoff : ∀ (o : Option Task) j, j ≠ a → S'.T j = setAt S.T a o j := fun o j hja => by
      rw [setAt_ne_apply (fun e => hja e.symm)]
      exact hj j hja
    cases hs with
    | «local» ht hl =>
      rw [hi] at ht
      cases ht
      rcases hst' with rfl | ⟨Ξ, A, rfl, hp⟩
      · cases hl with
        | query hq =>
          cases hq
          exact Or.inl ⟨rfl, rfl, hΦ, hM, hoff _, hi', Or.inr ⟨_, _, setAt_self _ _ _, Star.refl⟩⟩
        | bulkAll hk₀ _ _ => exact absurd rfl hk₀
      · cases hl with
        | search hq hs' =>
          exact Or.inl ⟨rfl, rfl, hΦ, hM, hoff _, hi',
            Or.inr ⟨_, _, setAt_self _ _ _,
              hp.tail ⟨fun _ => False, fun _ => none, fun _ => none, .search hq hs'⟩⟩⟩
        | allAns hη =>
          exact Or.inl ⟨rfl, rfl, hΦ, hM, hoff _, hi',
            Or.inr ⟨_, _, setAt_self _ _ _,
              hp.tail ⟨fun _ => False, fun _ => none, fun _ => none, .allAns hη⟩⟩⟩
        | allDone _ _ => exact absurd hp (hexh _)
    | done ht => rw [hi] at ht; cases ht
    | par ht _ _ _ => rw [hi] at ht; cases ht
    | spawn ht _ => rw [hi] at ht; cases ht
    | error ht hr =>
      rw [hi] at ht
      cases ht
      rcases hst' with rfl | ⟨Ξ, A, rfl, hp⟩
      · cases hr with
        | bulkFail hk₀ _ _ => exact absurd rfl hk₀
      · cases hr with
        | allFail _ _ => exact absurd hp (hexh _)
  · obtain ⟨S₁', hs', hΦ₁, hM₁, hi₁, hi₁', hj₁⟩ := TStep.transport hs hai hΦ hM hj hi hi' rfl
    refine Or.inr ⟨S₁', hs', hΦ₁, hM₁, hj₁, hi₁', ?_⟩
    rcases hst' with rfl | ⟨Ξ, A, rfl, hp⟩
    · exact Or.inl hi₁
    · exact Or.inr ⟨Ξ, A, hi₁, hp⟩

/-- If the search diverges, the designated task always has a step: R-QUERY before the query,
then a step of the traversal, which never ends (5(c)). -/
theorem theorem4_c_live {kd : AllKind} (h : TreeOk P cls Δ ū τs (rootBranch (.user q) ū))
    (hinf : ¬ FiniteAt P (rootBranch (.user q) ū) [])
    {i : Ident} {S S' : State} (hR : AllBulk P i kd d t q ū Q S S') :
    ∃ S₁, TStep P S .tau i S₁ := by
  obtain ⟨_, _, _, _, hst⟩ := hR
  rcases hst with hi | ⟨Ξ, A, hi, hp⟩
  · exact ⟨_, TStep.local hi (.query QForm.all)⟩
  · obtain ⟨Y, hY, rfl⟩ := theorem5_d_all.1 hp
    obtain ⟨_, _, hnext, _, _⟩ := theorem5_c_infinite h hinf
    obtain ⟨_, c', hd⟩ := hnext _ hY
    cases hd with
    | step hs => exact ⟨_, TStep.local hi (.search QForm.all hs)⟩
    | yield hη => exact ⟨_, TStep.local hi (.allAns hη)⟩

/-- If the search diverges, the `all` side never halts: the designated task is always there
and always has a step, so neither `✓` nor `δ`. -/
theorem theorem4_c_no_halt {kd : AllKind} (h : TreeOk P cls Δ ū τs (rootBranch (.user q) ū))
    (hinf : ¬ FiniteAt P (rootBranch (.user q) ū) [])
    {i : Ident} {S S' : State} (hR : AllBulk P i kd d t q ū Q S S') {ℓ : Label} :
    ¬ Step P S ℓ none := by
  intro hstep
  have hpres : S.T i ≠ none := by
    obtain ⟨_, _, _, _, hst⟩ := hR
    rcases hst with hi | ⟨_, _, hi, _⟩ <;> simp [hi]
  cases hstep with
  | haltOk hall => exact hpres (hall i)
  | haltDead _ hno =>
    obtain ⟨S₁, hs⟩ := theorem4_c_live h hinf hR
    exact hno ⟨_, _, _, hs⟩

/-- **Theorem 4(c).** If the depth-first search diverges, every finite execution of the `all`
side is matched by one of the bulk side with the same visible labels, the designated task
stays at its query throughout (it never reaches its continuation and never fails), and no
state the `all` side reaches halts. So `Tr(S_all) ⊆ Tr(S_tab)`, and `S_all` has no completed
trace: it behaves as the specification's `S_Ω`, whose designated task only loops. -/
theorem theorem4_c {kd : AllKind} (h : TreeOk P cls Δ ū τs (rootBranch (.user q) ū))
    (hinf : ¬ FiniteAt P (rootBranch (.user q) ū) [])
    {i : Ident} {S S' : State} (hR : AllBulk P i kd d t q ū Q S S') {w : List Label}
    {S₂ : State} (hx : WExec P S w S₂) :
    ∃ S₂', WExec P S' w S₂' ∧ AllBulk P i kd d t q ū Q S₂ S₂' ∧ ∀ ℓ, ¬ Step P S₂ ℓ none := by
  induction hx generalizing S' with
  | refl => exact ⟨S', .refl, hR, fun _ => theorem4_c_no_halt h hinf hR⟩
  | tau hs hrest ih =>
    rcases theorem4_c_step h hinf hR hs with ⟨_, _, hR₁⟩ | ⟨S₁', hs', hR₁⟩
    · exact ih hR₁
    · obtain ⟨S₂', hx', hR₂, hno⟩ := ih hR₁
      exact ⟨S₂', .tau hs' hx', hR₂, hno⟩
  | vis hs hne hrest ih =>
    rcases theorem4_c_step h hinf hR hs with ⟨hτ, _, _⟩ | ⟨S₁', hs', hR₁⟩
    · exact absurd hτ hne
    · obtain ⟨S₂', hx', hR₂, hno⟩ := ih hR₁
      exact ⟨S₂', .vis hs' hne hx', hR₂, hno⟩

end Traces

/-! ### Theorem 4(b), the outcome labels -/

/-- The traversal of a configuration with a nonempty stack has a next step. -/
theorem trav_next {Δ : NCtx} {ū : List Term} {τs : List Ty} {p : PredSym}
    (h : TreeOk P cls Δ ū τs (rootBranch p ū)) {b : Branch} {Ξ : Stack} {Y : List Subst}
    (ht : Trav P p ū (b :: Ξ, Y)) : ∃ c', DStep P ū (b :: Ξ, Y) c' := by
  obtain ⟨L, hL, hnodes, _⟩ := lemma8_I2 h ht
  cases L with
  | nil => cases hL
  | cons e L =>
    obtain ⟨he, -⟩ := List.cons.inj hL
    have hn := hnodes e List.mem_cons_self
    rw [he] at hn
    obtain ⟨r, G⟩ := b
    by_cases hG : G = .nil
    · subst hG
      obtain ⟨η, hη⟩ := answer_exists h hn
      exact ⟨_, DStep.yield hη⟩
    · obtain ⟨Ξ', hs⟩ := lemma5_b_progress' (variantsExist_of_clauses h.variants) h.ok.aggTyped Ξ
        (lemma5_c' h.ok h.root hn) hG
      exact ⟨_, DStep.step hs⟩

section Outcomes

variable {Δ : NCtx} {τs τs' : List Ty} {q : Ref} {ū : List Term} {h₀ : List (Term × Ty)}
  {d t : Term} {Q : Proc}

/-- Given a set value of the bulk answers, the task at `all` has a step: R-QUERY before the
query, a step of the search while the stack is not empty, and R-ALL-DONE or R-ALL-FAIL on the
empty stack, whose collection has that set value. -/
theorem all_moves (h : TreeOk P cls Δ ū τs (rootBranch (.user q) ū)) (hP : P.OkC cls)
    (hroot : WellModedH P.D Δ τs' (ū, h₀, .call (.user q) ū .nil))
    (he : Eligible P cls q.sym)
    (hbc : ∀ q', PReach cls q.sym q' → ∀ c, c ∈ cls q' → c.2.BindersClosed)
    (hext : ∀ ā, P.bulkExt q.sym ā ↔ InExt P cls q.sym NCtx.empty q.sym ā)
    {kd : AllKind} {i : Ident} {S S' : State} (hR : AllBulk P i kd d t q ū Q S S') {s : Term}
    (hset : SetOf P (BulkAns P t q.sym ū) s) : ∃ ℓ S₁, TStep P S ℓ i S₁ := by
  obtain ⟨_, _, _, _, hst⟩ := hR
  rcases hst with hi | ⟨Ξ, A, hi, hp⟩
  · exact ⟨_, _, TStep.local hi (.query QForm.all)⟩
  · cases Ξ with
    | nil =>
      have hset' := SetOf.congr (fun v => (collected_bulk h hP hroot he hbc hext hp v).symm) hset
      by_cases hu : Unifiable [d] [s]
      · obtain ⟨θ, hθ⟩ := exists_mgu hu
        exact ⟨_, _, TStep.local hi (.allDone hset' hθ)⟩
      · exact ⟨_, _, TStep.error hi (.allFail hset' hu)⟩
    | cons b Ξ =>
      obtain ⟨Y, hY, hA⟩ := theorem5_d_all.1 hp
      obtain ⟨c', hd⟩ := trav_next h hY
      cases hd with
      | step hs => exact ⟨_, _, TStep.local hi (.search QForm.all hs)⟩
      | yield hη => exact ⟨_, _, TStep.local hi (.allAns hη)⟩

/-- Given a set value of what the search collected on the empty stack, the task at the bulk
form has a step: R-TAB-ALL / R-GPU-ALL or the failing rule, with that set value. -/
theorem bulk_moves (h : TreeOk P cls Δ ū τs (rootBranch (.user q) ū)) (hP : P.OkC cls)
    (hroot : WellModedH P.D Δ τs' (ū, h₀, .call (.user q) ū .nil))
    (he : Eligible P cls q.sym)
    (hbc : ∀ q', PReach cls q.sym q' → ∀ c, c ∈ cls q' → c.2.BindersClosed)
    (hext : ∀ ā, P.bulkExt q.sym ā ↔ InExt P cls q.sym NCtx.empty q.sym ā)
    {kd : AllKind} (hk : kd ≠ .dfs) {i : Ident} {S' : State}
    (hi' : S'.T i = some ⟨.act (.all kd d t (.user q) ū) Q, .run⟩) {A : List Term}
    (hp : Star (SearchStep P (.act (.all .dfs d t (.user q) ū) Q)) ([rootBranch (.user q) ū], [])
      ([], A)) {s : Term} (hset : SetOf P (fun v => v ∈ A) s) :
    ∃ ℓ S₁', TStep P S' ℓ i S₁' := by
  have hset' := SetOf.congr (collected_bulk h hP hroot he hbc hext hp) hset
  by_cases hu : Unifiable [d] [s]
  · obtain ⟨θ, hθ⟩ := exists_mgu hu
    exact ⟨_, _, TStep.local hi' (.bulkAll hk hset' hθ)⟩
  · exact ⟨_, _, TStep.error hi' (.bulkFail hk hset' hu)⟩

/-- **Theorem 4(b), halting forth.** If the `all` side halts, so does the bulk side, with the
same outcome: never `✓` (the designated task is there), and `δ` only when neither the search
nor the other tasks can move, where the bulk task cannot either. -/
theorem theorem4_b_halt_forth {kd : AllKind} (hk : kd ≠ .dfs)
    (h : TreeOk P cls Δ ū τs (rootBranch (.user q) ū)) (hP : P.OkC cls)
    (hroot : WellModedH P.D Δ τs' (ū, h₀, .call (.user q) ū .nil))
    (he : Eligible P cls q.sym)
    (hbc : ∀ q', PReach cls q.sym q' → ∀ c, c ∈ cls q' → c.2.BindersClosed)
    (hext : ∀ ā, P.bulkExt q.sym ā ↔ InExt P cls q.sym NCtx.empty q.sym ā)
    {i : Ident} {S S' : State} (hR : AllBulk P i kd d t q ū Q S S') {ℓ : Label}
    (hS : Step P S ℓ none) : Step P S' ℓ none := by
  obtain ⟨hΦ, hM, hj, hi', hst⟩ := hR
  have hR : AllBulk P i kd d t q ū Q S S' := ⟨hΦ, hM, hj, hi', hst⟩
  obtain ⟨st, hi, _⟩ : ∃ st, S.T i = some ⟨.act (.all .dfs d t (.user q) ū) Q, st⟩ ∧ True := by
    rcases hst with hi | ⟨Ξ, A, hi, _⟩
    · exact ⟨_, hi, trivial⟩
    · exact ⟨_, hi, trivial⟩
  cases hS with
  | haltOk hall => exact absurd (hall i) (by rw [hi]; simp)
  | haltDead _ hno =>
    refine .haltDead ⟨i, by rw [hi']; simp⟩ ?_
    rintro ⟨ℓ₁, a, S₁', hs'⟩
    by_cases hai : a = i
    · subst hai
      have hset : ∃ s, SetOf P (BulkAns P t q.sym ū) s := by
        cases hs' with
        | «local» ht hl =>
          rw [hi'] at ht
          cases ht
          obtain ⟨_, s, _, hq, hset, _⟩ := LStep.bulk_inv hk hl
          cases hq
          exact ⟨s, hset⟩
        | done ht => rw [hi'] at ht; cases ht
        | par ht _ _ _ => rw [hi'] at ht; cases ht
        | spawn ht _ => rw [hi'] at ht; cases ht
        | error ht hr =>
          rw [hi'] at ht
          cases ht
          obtain ⟨_, s, hq, _, hset, _⟩ := Raises.bulk_inv hr
          cases hq
          exact ⟨s, hset⟩
      obtain ⟨s, hset⟩ := hset
      obtain ⟨ℓ₂, S₁, hs⟩ := all_moves h hP hroot he hbc hext hR hset
      exact hno ⟨ℓ₂, a, S₁, hs⟩
    · obtain ⟨S₁, hs, _⟩ := TStep.transport hs' hai hΦ.symm hM.symm
        (fun j hji => (hj j hji).symm) hi' hi rfl
      exact hno ⟨ℓ₁, a, S₁, hs⟩

/-- **Theorem 4(b), halting back.** If the bulk side halts and the tree is finite, the `all`
side halts with the same outcome after the rest of its search, a sequence of `τ` steps. -/
theorem theorem4_b_halt_back {kd : AllKind} (hk : kd ≠ .dfs)
    (h : TreeOk P cls Δ ū τs (rootBranch (.user q) ū)) (hP : P.OkC cls)
    (hroot : WellModedH P.D Δ τs' (ū, h₀, .call (.user q) ū .nil))
    (he : Eligible P cls q.sym)
    (hbc : ∀ q', PReach cls q.sym q' → ∀ c, c ∈ cls q' → c.2.BindersClosed)
    (hext : ∀ ā, P.bulkExt q.sym ā ↔ InExt P cls q.sym NCtx.empty q.sym ā)
    (hfin : FiniteAt P (rootBranch (.user q) ū) [])
    {i : Ident} {S S' : State} (hR : AllBulk P i kd d t q ū Q S S') {ℓ : Label}
    (hS' : Step P S' ℓ none) :
    ∃ S₂, Star (fun X Y => TStep P X .tau i Y) S S₂ ∧ Step P S₂ ℓ none := by
  obtain ⟨A, hpath, hτ⟩ := reach_exhausted h hfin hR
  obtain ⟨hΦ, hM, hj, hi', _⟩ := hR
  cases hS' with
  | haltOk hall => exact absurd (hall i) (by rw [hi']; simp)
  | haltDead _ hno =>
    refine ⟨_, hτ, .haltDead ⟨i, by simp [setAt_self]⟩ ?_⟩
    rintro ⟨ℓ₁, a, S₃, hs⟩
    have hi₂ : (⟨S.Φ, S.M, setAt S.T i (some ⟨.act (.all .dfs d t (.user q) ū) Q, .srch [] A⟩)⟩ :
        State).T i = some ⟨.act (.all .dfs d t (.user q) ū) Q, .srch [] A⟩ := setAt_self _ _ _
    by_cases hai : a = i
    · subst hai
      have hset : ∃ s, SetOf P (fun v => v ∈ A) s := by
        cases hs with
        | «local» ht hl =>
          rw [hi₂] at ht
          cases ht
          cases hl with
          | search _ hs₀ => cases hs₀
          | allDone hset _ => exact ⟨_, hset⟩
        | done ht => rw [hi₂] at ht; cases ht
        | par ht _ _ _ => rw [hi₂] at ht; cases ht
        | spawn ht _ => rw [hi₂] at ht; cases ht
        | error ht hr =>
          rw [hi₂] at ht
          cases ht
          cases hr with
          | allFail hset _ => exact ⟨_, hset⟩
      obtain ⟨s, hset⟩ := hset
      obtain ⟨ℓ₂, S₁', hs'⟩ := bulk_moves h hP hroot he hbc hext hk hi' hpath hset
      exact hno ⟨ℓ₂, a, S₁', hs'⟩
    · have hj₂ : ∀ j, j ≠ i → S'.T j =
          (⟨S.Φ, S.M, setAt S.T i (some ⟨.act (.all .dfs d t (.user q) ū) Q, .srch [] A⟩)⟩ :
            State).T j := fun j hji => by
        show S'.T j = setAt S.T i _ j
        rw [setAt_ne_apply (fun e => hji e.symm)]
        exact hj j hji
      obtain ⟨S₁', hs', _⟩ := TStep.transport hs hai hΦ hM hj₂ hi₂ hi' rfl
      exact hno ⟨ℓ₁, a, S₁', hs'⟩

/-- A completed trace: the visible labels of a finite execution that ends in a halt, and its
outcome label `✓` or `δ`. -/
def WCompleted (P : Program) (S : State) (w : List Label) (ℓ : Label) : Prop :=
  ∃ S', WExec P S w S' ∧ Step P S' ℓ none

/-- **Theorem 4(b), completed traces.** If the depth-first search terminates, the `all` side and
the bulk side have the same completed traces, outcome labels included: with
`theorem4_b_traces`, `S_all ≈ₜᵣ S_tab`. -/
theorem theorem4_b_completed {kd : AllKind} (hk : kd ≠ .dfs)
    (h : TreeOk P cls Δ ū τs (rootBranch (.user q) ū)) (hP : P.OkC cls)
    (hroot : WellModedH P.D Δ τs' (ū, h₀, .call (.user q) ū .nil))
    (he : Eligible P cls q.sym)
    (hbc : ∀ q', PReach cls q.sym q' → ∀ c, c ∈ cls q' → c.2.BindersClosed)
    (hext : ∀ ā, P.bulkExt q.sym ā ↔ InExt P cls q.sym NCtx.empty q.sym ā)
    (hfin : FiniteAt P (rootBranch (.user q) ū) [])
    {i : Ident} {S S' : State} (hR : AllBulk P i kd d t q ū Q S S') (w : List Label)
    (ℓ : Label) : WCompleted P S w ℓ ↔ WCompleted P S' w ℓ := by
  constructor
  · rintro ⟨S₂, hx, hh⟩
    obtain ⟨S₂', hx', e | hR₂⟩ := theorem4_b_exec_forth hk h hP hroot he hbc hext hR hx
    · subst e
      exact ⟨_, hx', hh⟩
    · exact ⟨S₂', hx', theorem4_b_halt_forth hk h hP hroot he hbc hext hR₂ hh⟩
  · rintro ⟨S₂', hx', hh'⟩
    obtain ⟨S₂, hx, e | hR₂⟩ := theorem4_b_exec_back hk h hP hroot he hbc hext hfin hR hx'
    · subst e
      exact ⟨_, hx, hh'⟩
    · obtain ⟨S₃, hτ, hh₃⟩ := theorem4_b_halt_back hk h hP hroot he hbc hext hfin hR₂ hh'
      have hx₃ := hx.trans (WExec.of_taus hτ)
      rw [List.append_nil] at hx₃
      exact ⟨S₃, hx₃, hh₃⟩

end Outcomes

end StreamLog
