import StreamLog.Theorem3
import StreamLog.Completeness
import StreamLog.SearchProgress
import StreamLog.RegressionProgress

/-!
# Theorem 2 (§4.3): progress

If `Δ ⊢ S` and a task is in status `run` or `srch`, that task has a transition with a
program label (`theorem2`). Hence R-HALT-δ applies only when every task is suspended
(`theorem2_dead`).

## Readings and hypotheses

The sketch of §4.3 takes several facts for granted that the mechanization has to state:

* `State.BindersApart`: the `ν`-binders of distinct tasks are distinct. R-NEWC and
  R-NEWF take the binder's own name and require it to be unallocated (typing gives that:
  (newc) and (newf) ask `Δ c = none`) and not a binder of another task. The specification
  renames binders (processes up to α-conversion), the mechanization does not; two tasks
  with the same pending binder would both be stuck here and not in the specification
  (`RegressionProgress`).
* `ProcVariantsExist`: R-PROC has a variant with fresh variables and fresh bound names
  (beside `VariantsExist` for S-CALL).
* `SetValuesExist`: a finite set of values has a set value (§1.2: `≺` is a strict total
  order; `Program.lt` has no assumed properties) — for R-ALL-DONE and R-ALL-FAIL.
* `BulkSetsExist`: the answers of a bulk query form a set value (Lemma 7(a), the finiteness
  of `ext(p)`, is outside Lean) — for R-TAB-ALL, R-GPU-ALL and their failures.
* `ExtInhabited`: an external payload type has a value (§3.2) — for R-IN.
* `State.V12`: the processes of the tasks are in the fragment of v0.12 (`Proc.V12`). The
  typing of this development covers v0.13 too, its step relations only v0.12: a typed
  task whose head is a construct of v0.13 has no step here. Progress for v0.13 is the
  theorem of its own dynamics.

Fresh identities (R-PAR, R-SPAWN), variables (R-EXISTS) and names come from finiteness;
mgus from `mguExists` and `exists_mgu`; the search from Lemma 5 (`lemma5_trav`,
`lemma5_b_progress'`).
-/

namespace StreamLog

/-! ### Hypotheses -/

/-- The `ν`-binders of distinct tasks are distinct. -/
def State.BindersApart (S : State) : Prop :=
  ∀ i j ti tj, i ≠ j → S.T i = some ti → S.T j = some tj → ∀ c, c ∈ ti.proc.bn → c ∉ tj.proc.bn

/-- R-PROC has a variant of the clause of every declared procedure, at every instance,
whose variables avoid a given finite set and whose bound names avoid another. -/
def ProcVariantsExist (P : Program) : Prop :=
  ∀ (q : Ref) (sig : List ParamTy), P.D.HasProcSig q sig → ∀ (vs : List Var) (ns : List Name),
    ∃ ys B, P.procVariant q ys B ∧ (∀ z, z ∈ ys ++ B.vars → z ∉ vs) ∧ (∀ c, c ∈ B.bn → c ∉ ns)

/-- A finite set of values has a set value (its canonical listing). -/
def SetValuesExist (P : Program) : Prop := ∀ A : List Term, ∃ s, SetOf P (fun v => v ∈ A) s

/-- The answers of a bulk query have a set value (Lemma 7(a)). -/
def BulkSetsExist (P : Program) : Prop :=
  ∀ (t : Term) (p : Sym) (ū : List Term), ∃ s, SetOf P (BulkAns P t p ū) s

/-- The tasks of `S` are processes of v0.12. -/
def State.V12 (S : State) : Prop := ∀ i t, S.T i = some t → t.proc.V12

/-- Every external payload type has a value in the empty world (§3.2). -/
def ExtInhabited (P : Program) : Prop :=
  ∀ c τ, P.D.ext c = some (.ch τ) → ∃ v, HasTy P.D NCtx.empty Ctx.empty v τ

/-! ### Helpers -/

/-- A variable-free term keeps its type in the empty context. -/
theorem HasTy.to_empty {D : Decls} {Δ : NCtx} {Γ : Ctx} {t : Term} {τ : Ty}
    (h : HasTy D Δ Γ t τ) (hc : t.vars = []) : HasTy D Δ Ctx.empty t τ :=
  h.congr_ctx (fun x hx _ _ => by rw [hc] at hx; cases hx)

/-- A fresh identity, also outside a given list. -/
theorem fresh_ident {S : State} (h : ∃ l : List Ident, ∀ i, S.T i ≠ none → i ∈ l)
    (extra : List Ident) : ∃ j, S.T j = none ∧ j ∉ extra := by
  obtain ⟨l, hl⟩ := h
  obtain ⟨j, hj⟩ := exists_fresh (l ++ extra)
  refine ⟨j, ?_, fun h => hj (List.mem_append_right _ h)⟩
  apply Classical.byContradiction
  intro hne
  exact hj (List.mem_append_left _ (hl j hne))

/-- A name outside `dom Δ` is unallocated. -/
theorem WTW.unalloc_of_dom {P : Program} {Δ : NCtx} {S : State} {Pis : Ident → PCtx}
    (hw : WTW P Δ S Pis) {c : Name} (h : Δ c = none) : Unalloc P S.Φ S.M c := by
  have h' : ¬ (S.Φ c ≠ none ∨ S.M c ≠ none ∨ P.D.ext c ≠ none) := fun h' => (hw.dom c).2 h' h
  exact ⟨Classical.byContradiction fun hn => h' (Or.inl hn),
    Classical.byContradiction fun hn => h' (Or.inr (Or.inl hn)),
    Classical.byContradiction fun hn => h' (Or.inr (Or.inr hn))⟩

/-- The allocated names are finitely many. -/
theorem WTW.unalloc_of_fresh {P : Program} (hP : P.Ok) {Δ : NCtx} {S : State}
    {Pis : Ident → PCtx} (hw : WTW P Δ S Pis) :
    ∃ l : List Name, ∀ c, c ∉ l → Unalloc P S.Φ S.M c := by
  obtain ⟨l₁, h₁⟩ := hw.finΦ
  obtain ⟨l₂, h₂⟩ := hw.finM
  obtain ⟨l₃, h₃⟩ := hP.extFin
  refine ⟨l₁ ++ l₂ ++ l₃, fun c hc => ⟨?_, ?_, ?_⟩⟩
  · exact Classical.byContradiction fun h =>
      hc (List.mem_append_left _ (List.mem_append_left _ (h₁ c h)))
  · exact Classical.byContradiction fun h =>
      hc (List.mem_append_left _ (List.mem_append_right _ (h₂ c h)))
  · exact Classical.byContradiction fun h => hc (List.mem_append_right _ (h₃ c h))

/-- A channel position of a task in a well-typed state is a channel with a mailbox, or an
environment channel (Lemma 9 and closedness). -/
theorem WTW.chan_pos {P : Program} {Δ : NCtx} {S : State} {Pis : Ident → PCtx}
    (hw : WTW P Δ S Pis) {Γ : Ctx} (hU : Γ.AllU) {k : Term} {τ : Ty}
    (hk : HasTy P.D Δ Γ k (.ch τ)) (hg : Γ.gr k) :
    ∃ c, k = .name c ∧
      ((∃ q κ, S.M c = some (q, κ) ∧ q.length ≤ κ) ∨ P.D.ext c ≠ none) := by
  obtain ⟨c, rfl, hΔ⟩ := lemma9_ch (hk.to_empty (hU.gr_closed hg))
  refine ⟨c, rfl, ?_⟩
  rcases (hw.dom c).1 (by rw [hΔ]; exact Option.some_ne_none _) with hΦ | hM | hE
  · exfalso
    cases h : S.Φ c with
    | none => exact hΦ h
    | some f =>
      obtain ⟨τ', hΔ', _⟩ := hw.store c f h
      rw [hΔ] at hΔ'
      cases hΔ'
  · left
    cases h : S.M c with
    | none => exact absurd h hM
    | some qk =>
      obtain ⟨q, κ⟩ := qk
      obtain ⟨_, _, hle, _⟩ := hw.mbox c q κ h
      exact ⟨q, κ, rfl, hle⟩
  · exact Or.inr hE

/-- A future position of a task in a well-typed state is an allocated future (Lemma 9 and
closedness; `Ext` consists of channels). -/
theorem WTW.fut_pos {P : Program} (hP : P.Ok) {Δ : NCtx} {S : State} {Pis : Ident → PCtx}
    (hw : WTW P Δ S Pis) {Γ : Ctx} (hU : Γ.AllU) {k : Term} {τ : Ty}
    (hk : HasTy P.D Δ Γ k (.fut τ)) (hg : Γ.gr k) :
    ∃ φ f, k = .name φ ∧ S.Φ φ = some f := by
  obtain ⟨φ, rfl, hΔ⟩ := lemma9_fut (hk.to_empty (hU.gr_closed hg))
  rcases (hw.dom φ).1 (by rw [hΔ]; exact Option.some_ne_none _) with hΦ | hM | hE
  · cases h : S.Φ φ with
    | none => exact absurd h hΦ
    | some f => exact ⟨φ, f, rfl, h⟩
  · exfalso
    cases h : S.M φ with
    | none => exact hM h
    | some qk =>
      obtain ⟨q, κ⟩ := qk
      obtain ⟨_, hΔ', _⟩ := hw.mbox φ q κ h
      rw [hΔ] at hΔ'
      cases hΔ'
  · exfalso
    cases h : P.D.ext φ with
    | none => exact hE h
    | some σ =>
      obtain ⟨τ', rfl⟩ := hP.extCh φ σ h
      have h' := hw.agree φ _ h
      rw [hΔ] at h'
      cases h'

/-! ### Progress -/

/-- The binders that a task's own steps may take: those of no other task. -/
abbrev Others (S : State) (i : Ident) : Name → Prop :=
  fun c => ∃ j tj, j ≠ i ∧ S.T j = some tj ∧ c ∈ tj.proc.bn

/-- Theorem 2 for a task in status `run`, by cases on the head of its process. -/
theorem progress_run {P : Program} (hP : P.Ok) (hpv : ProcVariantsExist P)
    (hbulk : BulkSetsExist P) (hinh : ExtInhabited P) {Δ : NCtx} {S : State}
    {Pis : Ident → PCtx} (hw : WTW P Δ S Pis) (hap : S.BindersApart) {i : Ident} {Q : Proc}
    (hi : S.T i = some ⟨Q, .run⟩) (h12 : Q.V12) {Γ : Ctx} (hU : Γ.AllU)
    (hty : Typed P.D VSet.empty Γ Δ (Pis i) Q) :
    ∃ ℓ S', TStep P S ℓ i S' := by
  have hnot : ∀ c, c ∈ Q.bn → ¬ Others S i c := by
    rintro c hc ⟨j, tj, hji, hj, hcj⟩
    exact hap i j _ tj (Ne.symm hji) hi hj c hc hcj
  have loc : ∀ {ℓ : Label} {Φ' : FStore} {M' : MBoxes} {t' : Task},
      LStep P (Others S i) S.Φ S.M ⟨Q, .run⟩ ℓ Φ' M' t' → ∃ ℓ S', TStep P S ℓ i S' :=
    fun h => ⟨_, _, TStep.local hi h⟩
  generalize Pis i = Pi at hty
  cases Q with
  | nil => exact ⟨_, _, TStep.done hi⟩
  | par Q₁ Q₂ =>
    obtain ⟨j, hj, -⟩ := fresh_ident hw.finT []
    obtain ⟨k, hk, hkj⟩ := fresh_ident hw.finT [j]
    exact ⟨_, _, TStep.par hi hj hk (fun h => by subst h; exact hkj (List.mem_singleton_self _))⟩
  | newc c τ κ Q' =>
    cases hty with
    | newc hc _ => exact loc (LStep.newc (hw.unalloc_of_dom hc) (hnot c (by simp [Proc.bn])))
  | newf φ τ Q' =>
    cases hty with
    | newf hφ _ _ => exact loc (LStep.newf (hw.unalloc_of_dom hφ) (hnot φ (by simp [Proc.bn])))
  | ex x τ Q' =>
    obtain ⟨x', hx'⟩ := exists_fresh (x :: Q'.vars)
    exact loc (LStep.ex (x' := x') (fun h => hx' (by simp [h])) (fun h => hx' (by simp [h])))
  | ite p ū Q₁ Q₂ => exact loc (LStep.query QForm.ite)
  | recvc _ _ _ _ => exact (h12 : False).elim
  | on _ _ _ _ _ => exact (h12 : False).elim
  | newce _ _ _ _ _ _ => exact (h12 : False).elim
  | act a Q' =>
    cases a with
    | sendc _ _ _ => exact (h12.1 : False).elim
    | group _ _ _ => exact (h12.1 : False).elim
    | send k u =>
      cases hty with
      | send hk hgk _ hgu _ =>
        have hu0 := hU.gr_closed hgu
        obtain ⟨c, rfl, hcase⟩ := hw.chan_pos hU hk hgk
        rcases hcase with ⟨q, κ, hM, hle⟩ | hE
        · rcases Nat.lt_or_eq_of_le hle with hlt | heq
          · exact loc (LStep.send hM hlt hu0)
          · exact loc (LStep.sendBlk hM heq)
        · exact loc (LStep.out hE hu0)
    | recv k x =>
      cases hty with
      | recv hk hgk _ _ _ _ =>
        obtain ⟨c, rfl, hcase⟩ := hw.chan_pos hU hk hgk
        rcases hcase with ⟨q, κ, hM, _⟩ | hE
        · cases q with
          | nil => exact loc (LStep.recvEmpty hM)
          | cons v q => exact loc (LStep.recv hM)
        · cases hext : P.D.ext c with
          | none => exact absurd hext hE
          | some σ =>
            obtain ⟨τ', rfl⟩ := hP.extCh c σ hext
            obtain ⟨v, hv⟩ := hinh c τ' hext
            exact loc (LStep.inp hext hv)
    | unify t₁ t₂ =>
      by_cases hu : Unifiable [t₁] [t₂]
      · obtain ⟨θ, hθ⟩ := mguExists t₁ t₂ hu
        exact loc (LStep.unify hθ)
      · exact ⟨_, _, TStep.error hi (Raises.unifyFail hu)⟩
    | bind w u =>
      cases hty with
      | bind _ _ hgu _ =>
        obtain ⟨φ, _, rfl, _, hΦ⟩ := theorem3_a hw hi rfl
        exact loc (LStep.bind hΦ (hU.gr_closed hgu))
    | wait k x =>
      cases hty with
      | wait hk hgk _ _ _ =>
        obtain ⟨φ, f, rfl, hf⟩ := hw.fut_pos hP hU hk hgk
        cases f with
        | unbound => exact loc (LStep.waitSusp hf)
        | val v => exact loc (LStep.waitReady hf)
        | err e => exact ⟨_, _, TStep.error hi (Raises.waitErr hf)⟩
    | call q es =>
      cases hty with
      | call hsig _ _ _ _ =>
        obtain ⟨l, hl⟩ := hw.unalloc_of_fresh hP
        obtain ⟨ys, B, hv, hfv, hfn⟩ :=
          hpv q _ hsig (Proc.act (.call q es) Q').vars (l ++ Q'.bn)
        exact loc (LStep.proc hv hfv (fun c hc =>
          ⟨hl c (fun h => hfn c hc (List.mem_append_left _ h)),
            fun h => hfn c hc (List.mem_append_right _ h)⟩))
    | spawn q es =>
      obtain ⟨j, hj, -⟩ := fresh_ident hw.finT []
      exact ⟨_, _, TStep.spawn hi hj⟩
    | once p ū => exact loc (LStep.query QForm.once)
    | all kd d u p ū =>
      cases kd with
      | dfs => exact loc (LStep.query QForm.all)
      | tabled =>
        cases hty with
        | all _ _ _ _ _ hgpu _ =>
          have he := hgpu (by decide)
          cases p with
          | builtin b => simp [GpuEligible] at he
          | user r =>
            obtain ⟨s, hs⟩ := hbulk u r.sym ū
            by_cases hu : Unifiable [d] [s]
            · obtain ⟨θ, hθ⟩ := mguExists d s hu
              exact loc (LStep.bulkAll (by decide) hs hθ)
            · exact ⟨_, _, TStep.error hi (Raises.bulkFail (by decide) hs hu)⟩
      | gpu =>
        cases hty with
        | all _ _ _ _ _ hgpu _ =>
          have he := hgpu (by decide)
          cases p with
          | builtin b => simp [GpuEligible] at he
          | user r =>
            obtain ⟨s, hs⟩ := hbulk u r.sym ū
            by_cases hu : Unifiable [d] [s]
            · obtain ⟨θ, hθ⟩ := mguExists d s hu
              exact loc (LStep.bulkAll (by decide) hs hθ)
            · exact ⟨_, _, TStep.error hi (Raises.bulkFail (by decide) hs hu)⟩

/-- Theorem 2 for a task in status `srch`: an exhausted search ends by R-ONCE-NO,
R-IF-NO, R-ALL-DONE or R-ALL-FAIL; an answer at the top is taken by R-ONCE-YES, R-IF-YES
or R-ALL-ANS (it is a ground instance of the query's arguments, Lemma 5(c)(d)); any
other branch steps by an S-rule (Lemma 5(b)). -/
theorem progress_srch {P : Program} (hP : P.Ok) (hvar : VariantsExist P)
    (hset : SetValuesExist P) {Δ : NCtx} {S : State} {Pis : Ident → PCtx}
    {i : Ident} {Q : Proc} {Ξ : Stack} {A : List Term}
    (hi : S.T i = some ⟨Q, .srch Ξ A⟩) {Γ : Ctx} (hU : Γ.AllU)
    (hty : Typed P.D VSet.empty Γ Δ (Pis i) Q) (hinv : SearchInv P Q Ξ A) :
    ∃ ℓ S', TStep P S ℓ i S' := by
  have loc : ∀ {t : Task} {ℓ : Label} {Φ' : FStore} {M' : MBoxes} {t' : Task},
      S.T i = some t → LStep P (Others S i) S.Φ S.M t ℓ Φ' M' t' → ∃ ℓ S', TStep P S ℓ i S' :=
    fun hi h => ⟨_, _, TStep.local hi h⟩
  obtain ⟨p, ū, ot, Y, hq, htrav, _⟩ := hinv
  have hr : Realized P.D Δ p ū := by
    generalize Pis i = Pi at hty
    cases hq with
    | once => cases hty with | once hqq _ => exact ⟨Γ, _, hU, hqq⟩
    | ite => cases hty with | ite hqq _ _ => exact ⟨Γ, _, hU, hqq⟩
    | all => cases hty with | all hqq _ _ _ _ _ _ => exact ⟨Γ, _, hU, hqq⟩
  obtain ⟨sig, _, hwm, _⟩ := lemma5_trav hP (mguTyped P.D) hr htrav
  cases Ξ with
  | nil =>
    cases hq with
    | once => exact ⟨_, _, TStep.error hi Raises.onceNo⟩
    | ite => exact loc hi LStep.ifNo
    | @all d u _ _ Q' =>
      obtain ⟨s, hs⟩ := hset A
      by_cases hu : Unifiable [d] [s]
      · obtain ⟨θ, hθ⟩ := mguExists d s hu
        exact loc hi (LStep.allDone hs hθ)
      · exact ⟨_, _, TStep.error hi (Raises.allFail hs hu)⟩
  | cons b Ξ' =>
    have hb := hwm b (List.mem_cons_self ..)
    obtain ⟨r, G⟩ := b
    by_cases hG : G = .nil
    · subst hG
      obtain ⟨σ, hσ⟩ := hb.2
      have hground := (lemma5_d_answer hb).1
      have hunif : Unifiable ū r := ⟨σ, by rw [Term.substL_of_ground hground]; exact hσ.symm⟩
      obtain ⟨θ, hθ⟩ := exists_mgu hunif
      cases hq with
      | once => exact loc hi (LStep.onceYes hθ)
      | ite => exact loc hi (LStep.ifYes hθ)
      | all => exact loc hi (LStep.allAns hθ)
    · obtain ⟨Ξ'', hs⟩ := lemma5_b_progress' hvar hP.aggTyped Ξ' hb hG
      exact loc hi (LStep.search hq hs)

/-- **Theorem 2 (Progress).** In a well-typed state of v0.12 whose tasks have their
binders apart, a task in status `run` or `srch` has a transition with a program label. -/
theorem theorem2 {P : Program} (hP : P.Ok) (hvar : VariantsExist P) (hpv : ProcVariantsExist P)
    (hset : SetValuesExist P) (hbulk : BulkSetsExist P) (hinh : ExtInhabited P)
    {Δ : NCtx} {S : State} {Pis : Ident → PCtx} (hw : WTW P Δ S Pis) (hap : S.BindersApart)
    (h12 : S.V12) {i : Ident} {t : Task} (hi : S.T i = some t)
    (hst : t.st = .run ∨ ∃ Ξ A, t.st = .srch Ξ A) :
    ∃ ℓ S', TStep P S ℓ i S' := by
  obtain ⟨⟨Γ, hU, hty⟩, _, hinv⟩ := hw.tasks i t hi
  obtain ⟨Q, s⟩ := t
  rcases hst with hrun | ⟨Ξ, A, hsrch⟩
  · simp only at hrun
    subst hrun
    exact progress_run hP hpv hbulk hinh hw hap hi (h12 i _ hi) hU hty
  · simp only at hsrch
    subst hsrch
    exact progress_srch hP hvar hset hi hU hty (hinv Ξ A rfl)

/-- R-HALT-δ applies only when every task is suspended: in a state as in Theorem 2, a
halt with `δ` leaves no task in status `run` or `srch`. -/
theorem theorem2_dead {P : Program} (hP : P.Ok) (hvar : VariantsExist P)
    (hpv : ProcVariantsExist P) (hset : SetValuesExist P) (hbulk : BulkSetsExist P)
    (hinh : ExtInhabited P) {Δ : NCtx} {S : State} {Pis : Ident → PCtx}
    (hw : WTW P Δ S Pis) (hap : S.BindersApart) (h12 : S.V12) (hdead : Step P S .dead none)
    {i : Ident} {t : Task} (hi : S.T i = some t) :
    t.st ≠ .run ∧ ∀ Ξ A, t.st ≠ .srch Ξ A := by
  cases hdead with
  | haltDead _ hno =>
    refine ⟨fun h => ?_, fun Ξ A h => ?_⟩
    · obtain ⟨ℓ, S', hs⟩ := theorem2 hP hvar hpv hset hbulk hinh hw hap h12 hi (Or.inl h)
      exact hno ⟨ℓ, i, S', hs⟩
    · obtain ⟨ℓ, S', hs⟩ := theorem2 hP hvar hpv hset hbulk hinh hw hap h12 hi (Or.inr ⟨Ξ, A, h⟩)
      exact hno ⟨ℓ, i, S', hs⟩

end StreamLog
