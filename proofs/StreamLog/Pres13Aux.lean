/-
StreamLog v0.13.2, Theorem 1: the bookkeeping of the well-typed state under the rules.

Each lemma describes the effect of a kind of rule on `Δ ⊢ S` (`WTW13U`), with its three
kinds of owner:

* `frameT`: only the tasks and their promise contexts change (R-END, R-PAR, R-SPAWN, the
  rules that rewrite one task in place);
* `upd_task`, `split_task`: one task is rewritten; a task gives part of its capabilities
  to a new task.
-/
import StreamLog.Settle13

namespace StreamLog

section Congr

variable {S S' : State13}

theorem Anc.congr (hG : S'.G = S.G) {g h : GName} (ha : Anc S g h) : Anc S' g h := by
  induction ha with
  | refl => exact .refl _
  | up hG' hp _ ih => exact .up (by rw [hG]; exact hG') hp ih

/-- `Anc.congr` with the path first, so that it fixes the state it is about. -/
theorem Anc.congr' {g h : GName} (ha : Anc S g h) (hG : S'.G = S.G) : Anc S' g h :=
  Anc.congr hG ha

theorem ReachTop.congr' {g : GName} (ht : ReachTop S g) (hG : S'.G = S.G) : ReachTop S' g := by
  induction ht with
  | top hG' hp => exact .top (by rw [hG]; exact hG') hp
  | up hG' hp _ ih => exact .up (by rw [hG]; exact hG') hp ih

theorem ReachTop.congr (hG : S'.G = S.G) {g : GName} (ht : ReachTop S g) : ReachTop S' g := by
  induction ht with
  | top hG' hp => exact .top (by rw [hG]; exact hG') hp
  | up hG' hp _ ih => exact .up (by rw [hG]; exact hG') hp ih

theorem MsgOwns.congr (hM : S'.M = S.M) {φ : Name} (h : MsgOwns S φ) : MsgOwns S' φ := by
  obtain ⟨c, mb, m, h₁, h₂, h₃⟩ := h
  exact ⟨c, mb, m, by rw [hM]; exact h₁, h₂, h₃⟩

theorem GrpOwns.congr (hG : S'.G = S.G) {φ : Name} (h : GrpOwns S φ) : GrpOwns S' φ := by
  obtain ⟨g, ge, h₁, h₂⟩ := h
  exact ⟨g, ge, by rw [hG]; exact h₁, h₂⟩

theorem IsEnd.congr (hM : S'.M = S.M) {n : Name} (h : S.IsEnd n) : S'.IsEnd n := by
  obtain ⟨c, mb, h₁, h₂⟩ := h
  exact ⟨c, mb, by rw [hM]; exact h₁, h₂⟩

theorem TaskTyped13.congr {P : Program} {Δ : NCtx} {Pi : PCtx} {t : Task} (hM : S'.M = S.M)
    (h : TaskTyped13 P Δ S Pi t) : TaskTyped13 P Δ S' Pi t :=
  ⟨h.proc, h.coh.mono_ends (fun c mb hc => ⟨mb, by rw [hM]; exact hc, rfl⟩), h.inv⟩

end Congr

/-- `Π` of one task updated. -/
def updPis (Pis : Ident → PCtx) (i : Ident) (Pi : PCtx) : Ident → PCtx :=
  fun j => if j = i then Pi else Pis j

theorem updPis_same (Pis : Ident → PCtx) (i : Ident) (Pi : PCtx) : updPis Pis i Pi i = Pi := by
  simp [updPis]

theorem updPis_other (Pis : Ident → PCtx) {i j : Ident} (Pi : PCtx) (h : j ≠ i) :
    updPis Pis i Pi j = Pis j := by
  simp [updPis, h]

section Frame

variable {P : Program} {Δ : NCtx} {S : State13} {Pis : Ident → PCtx}

/-- **Frame**: the store, the mailboxes and the groups stay; the tasks and their promise
contexts change, with the obligations about them stated anew. -/
theorem WTW13U.frameT (h : WTW13U P Δ S Pis) {S' : State13} {Pis' : Ident → PCtx}
    (hΦ : S'.Φ = S.Φ) (hM : S'.M = S.M) (hG : S'.G = S.G)
    (hfinT : ∃ l : List Ident, ∀ i, S'.T i ≠ none → i ∈ l)
    (hgrp : ∀ i t g, S'.T i = some t → S'.grp i = some g → S.G g ≠ none)
    (htasks : ∀ i t, S'.T i = some t → TaskTyped13 P Δ S (Pis' i) t)
    (hempty : ∀ i, S'.T i = none → ∀ w, Pis' i w = none)
    (hpvar : ∀ i y, Pis' i (.pvar y) = none)
    (htaskOwn : ∀ i φ τ, Pis' i (.fut φ) = some τ →
      S.Φ φ = some .unbound ∧ Δ φ = some (.fut τ))
    (howned : ∀ φ, S.Φ φ = some .unbound →
      (∃ i, Pis' i (.fut φ) ≠ none) ∨ MsgOwns S φ ∨ GrpOwns S φ)
    (htt : ∀ i j w, i ≠ j → Pis' i w ≠ none → Pis' j w = none)
    (htm : ∀ i φ, Pis' i (.fut φ) ≠ none → ¬ MsgOwns S φ)
    (htg : ∀ i φ, Pis' i (.fut φ) ≠ none → ¬ GrpOwns S φ) :
    WTW13U P Δ S' Pis' where
  finΦ := by rw [hΦ]; exact h.finΦ
  finM := by rw [hM]; exact h.finM
  finT := hfinT
  finG := by rw [hG]; exact h.finG
  dom := fun n => by
    rw [hΦ, hM]
    have e : S'.IsEnd n ↔ S.IsEnd n := ⟨IsEnd.congr hM.symm, IsEnd.congr hM⟩
    rw [e]
    exact h.dom n
  disj := fun n hn => h.disj n (by rw [← hM]; exact hn)
  agree := h.agree
  store := by rw [hΦ]; exact h.store
  mbox := by rw [hM]; exact h.mbox
  grpTop := fun g ge hg => ReachTop.congr hG (h.grpTop g ge (by rw [← hG]; exact hg))
  grpCap := fun g ge hg => h.grpCap g ge (by rw [← hG]; exact hg)
  grpOfTask := fun i t g hT hg => by rw [hG]; exact hgrp i t g hT hg
  grpMarked := fun g k ge ge' ha hk hm hg =>
    h.grpMarked g k ge ge' (Anc.congr hG.symm ha) (by rw [← hG]; exact hk) hm (by rw [← hG]; exact hg)
  tasks := fun i t hT => (htasks i t hT).congr hM
  empty := hempty
  pvar := hpvar
  taskOwn := fun i φ τ hp => by rw [hΦ]; exact htaskOwn i φ τ hp
  msgOwn := fun φ hφ => by rw [hΦ]; exact h.msgOwn φ (MsgOwns.congr hM.symm hφ)
  grpOwn := fun φ hφ => by rw [hΦ]; exact h.grpOwn φ (GrpOwns.congr hG.symm hφ)
  owned := fun φ hφ => by
    rw [hΦ] at hφ
    rcases howned φ hφ with h' | h' | h'
    · exact Or.inl h'
    · exact Or.inr (Or.inl (MsgOwns.congr hM h'))
    · exact Or.inr (Or.inr (GrpOwns.congr hG h'))
  tt := htt
  tm := fun i φ hp hm => htm i φ hp (MsgOwns.congr hM.symm hm)
  tg := fun i φ hp hg => htg i φ hp (GrpOwns.congr hG.symm hg)
  mg := fun φ hm hg => h.mg φ (MsgOwns.congr hM.symm hm) (GrpOwns.congr hG.symm hg)
  mm := by rw [hM]; exact h.mm
  gg := by rw [hG]; exact h.gg

theorem finT_setAt {T : Tasks} (hfin : ∃ l : List Ident, ∀ i, T i ≠ none → i ∈ l) (i : Ident)
    (o : Option Task) : ∃ l : List Ident, ∀ j, setAt T i o j ≠ none → j ∈ l := by
  obtain ⟨l, hl⟩ := hfin
  refine ⟨i :: l, fun j hj => ?_⟩
  by_cases e : j = i
  · exact e ▸ List.mem_cons_self
  · rw [setAt_other _ _ e] at hj
    exact List.mem_cons_of_mem _ (hl j hj)

/-- One task is rewritten (or ends, if it owns nothing), with the same promise context. -/
theorem WTW13U.upd_task (h : WTW13U P Δ S Pis) {i : Ident} {t₀ : Task} (hi : S.T i = some t₀)
    (o' : Option Task) (hsome : ∀ t', o' = some t' → TaskTyped13 P Δ S (Pis i) t')
    (hnone : o' = none → ∀ w, Pis i w = none) :
    WTW13U P Δ { S with T := setAt S.T i o' } Pis := by
  refine h.frameT rfl rfl rfl (finT_setAt h.finT i o') ?_ ?_ ?_ h.pvar h.taskOwn h.owned h.tt
    h.tm h.tg
  · intro j t g hT hg
    have hT' : setAt S.T i o' j = some t := hT
    by_cases e : j = i
    · subst e; exact h.grpOfTask j t₀ g hi hg
    · rw [setAt_other _ _ e] at hT'
      exact h.grpOfTask j t g hT' hg
  · intro j t hT
    have hT' : setAt S.T i o' j = some t := hT
    by_cases e : j = i
    · subst e
      rw [setAt_same] at hT'
      exact hsome t hT'
    · rw [setAt_other _ _ e] at hT'
      exact h.tasks j t hT'
  · intro j hT
    have hT' : setAt S.T i o' j = none := hT
    by_cases e : j = i
    · subst e
      rw [setAt_same] at hT'
      exact hnone hT'
    · rw [setAt_other _ _ e] at hT'
      exact h.empty j hT'

/-- Task `i` keeps the part `Pi₁` of its capabilities (or ends, if `Pi₁` is empty) and a new
task `j` in group `g` gets the rest. -/
theorem WTW13U.split_task (h : WTW13U P Δ S Pis) {i j : Ident} {t₀ : Task}
    (hi : S.T i = some t₀) (hj : S.T j = none) {Pi₁ Pi₂ : PCtx} (hs : (Pis i).Split Pi₁ Pi₂)
    (o₁ : Option Task) (h₁ : ∀ t₁, o₁ = some t₁ → TaskTyped13 P Δ S Pi₁ t₁)
    (h₁' : o₁ = none → ∀ w, Pi₁ w = none) {t₂ : Task} (h₂ : TaskTyped13 P Δ S Pi₂ t₂)
    (g : Option GName) (hg : ∀ g', g = some g' → S.G g' ≠ none) :
    WTW13U P Δ { S with T := setAt (setAt S.T i o₁) j (some t₂), grp := setAt S.grp j g }
      (updPis (updPis Pis i Pi₁) j Pi₂) := by
  have hij : i ≠ j := fun e => by rw [e, hj] at hi; cases hi
  have vj : updPis (updPis Pis i Pi₁) j Pi₂ j = Pi₂ := updPis_same _ _ _
  have vi : updPis (updPis Pis i Pi₁) j Pi₂ i = Pi₁ := by
    rw [updPis_other _ _ hij, updPis_same]
  have vo : ∀ n, n ≠ j → n ≠ i → updPis (updPis Pis i Pi₁) j Pi₂ n = Pis n := by
    intro n hnj hni
    rw [updPis_other _ _ hnj, updPis_other _ _ hni]
  have p₁ : ∀ w, Pi₁ w ≠ none → Pis i w ≠ none ∧ Pi₂ w = none := by
    intro w hw
    rcases hs w with ⟨e, _⟩ | ⟨e₂, e⟩
    · exact absurd e hw
    · exact ⟨by rw [← e]; exact hw, e₂⟩
  have p₂ : ∀ w, Pi₂ w ≠ none → Pis i w ≠ none ∧ Pi₁ w = none := by
    intro w hw
    rcases hs w with ⟨e₁, e⟩ | ⟨e, _⟩
    · exact ⟨by rw [← e]; exact hw, e₁⟩
    · exact absurd e hw
  have s₁ : ∀ w τ, Pi₁ w = some τ → Pis i w = some τ := by
    intro w τ hw
    rcases hs w with ⟨e, _⟩ | ⟨_, e⟩
    · rw [e] at hw; cases hw
    · rw [← e]; exact hw
  have s₂ : ∀ w τ, Pi₂ w = some τ → Pis i w = some τ := by
    intro w τ hw
    rcases hs w with ⟨_, e⟩ | ⟨e, _⟩
    · rw [← e]; exact hw
    · rw [e] at hw; cases hw
  -- every capability of the new contexts is one of task `i`'s, or of an untouched task
  have back : ∀ n w, updPis (updPis Pis i Pi₁) j Pi₂ n w ≠ none →
      (n = i ∨ n = j) ∧ Pis i w ≠ none ∨ (n ≠ i ∧ n ≠ j ∧ Pis n w ≠ none) := by
    intro n w hw
    by_cases e₁ : n = j
    · subst e₁; rw [vj] at hw; exact Or.inl ⟨Or.inr rfl, (p₂ w hw).1⟩
    by_cases e₂ : n = i
    · subst e₂; rw [vi] at hw; exact Or.inl ⟨Or.inl rfl, (p₁ w hw).1⟩
    rw [vo n e₁ e₂] at hw
    exact Or.inr ⟨e₂, e₁, hw⟩
  have hTj : ∀ n, setAt (setAt S.T i o₁) j (some t₂) n =
      if n = j then some t₂ else if n = i then o₁ else S.T n := by
    intro n
    by_cases e₁ : n = j
    · subst e₁; simp [setAt_same]
    · rw [setAt_other _ _ e₁]
      by_cases e₂ : n = i
      · subst e₂; simp [setAt_same, e₁]
      · rw [setAt_other _ _ e₂]; simp [e₁, e₂]
  refine h.frameT rfl rfl rfl ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · obtain ⟨l, hl⟩ := h.finT
    refine ⟨j :: i :: l, fun n hn => ?_⟩
    have hn' : setAt (setAt S.T i o₁) j (some t₂) n ≠ none := hn
    rw [hTj] at hn'
    by_cases e₁ : n = j
    · exact e₁ ▸ List.mem_cons_self
    by_cases e₂ : n = i
    · exact e₂ ▸ List.mem_cons_of_mem _ List.mem_cons_self
    simp only [e₁, e₂, ite_false] at hn'
    exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (hl n hn'))
  · intro n t g' hT hg'
    have hT' : setAt (setAt S.T i o₁) j (some t₂) n = some t := hT
    have hg'' : setAt S.grp j g n = some g' := hg'
    rw [hTj] at hT'
    by_cases e₁ : n = j
    · subst e₁; rw [setAt_same] at hg''; exact hg g' hg''
    · rw [setAt_other _ _ e₁] at hg''
      by_cases e₂ : n = i
      · subst e₂; exact h.grpOfTask n t₀ g' hi hg''
      · simp only [e₁, e₂, ite_false] at hT'
        exact h.grpOfTask n t g' hT' hg''
  · intro n t hT
    have hT' : setAt (setAt S.T i o₁) j (some t₂) n = some t := hT
    rw [hTj] at hT'
    by_cases e₁ : n = j
    · subst e₁; simp only [ite_true] at hT'; cases hT'; rw [vj]; exact h₂
    by_cases e₂ : n = i
    · subst e₂; simp only [e₁, ite_true, ite_false] at hT'; rw [vi]; exact h₁ t hT'
    simp only [e₁, e₂, ite_false] at hT'
    rw [vo n e₁ e₂]
    exact h.tasks n t hT'
  · intro n hT w
    have hT' : setAt (setAt S.T i o₁) j (some t₂) n = none := hT
    rw [hTj] at hT'
    by_cases e₁ : n = j
    · subst e₁; simp at hT'
    by_cases e₂ : n = i
    · subst e₂; simp only [e₁, ite_true, ite_false] at hT'; rw [vi]; exact h₁' hT' w
    simp only [e₁, e₂, ite_false] at hT'
    rw [vo n e₁ e₂]
    exact h.empty n hT' w
  · intro n y
    by_cases e₁ : n = j
    · subst e₁; rw [vj]
      cases hp : Pi₂ (.pvar y) with
      | none => rfl
      | some τ => exact absurd (s₂ _ _ hp) (by rw [h.pvar i y]; simp)
    by_cases e₂ : n = i
    · subst e₂; rw [vi]
      cases hp : Pi₁ (.pvar y) with
      | none => rfl
      | some τ => exact absurd (s₁ _ _ hp) (by rw [h.pvar n y]; simp)
    rw [vo n e₁ e₂]; exact h.pvar n y
  · intro n φ τ hp
    by_cases e₁ : n = j
    · subst e₁; rw [vj] at hp; exact h.taskOwn i φ τ (s₂ _ _ hp)
    by_cases e₂ : n = i
    · subst e₂; rw [vi] at hp; exact h.taskOwn n φ τ (s₁ _ _ hp)
    rw [vo n e₁ e₂] at hp; exact h.taskOwn n φ τ hp
  · intro φ hφ
    rcases h.owned φ hφ with ⟨n, hn⟩ | h' | h'
    · by_cases e : n = i
      · subst e
        rcases hs (.fut φ) with ⟨e₁, e₂⟩ | ⟨e₁, e₂⟩
        · refine Or.inl ⟨j, ?_⟩; rw [vj, e₂]; exact hn
        · refine Or.inl ⟨n, ?_⟩; rw [vi, e₂]; exact hn
      · have hnj : n ≠ j := fun e' => by rw [e', h.empty j hj] at hn; exact hn rfl
        exact Or.inl ⟨n, by rw [vo n hnj e]; exact hn⟩
    · exact Or.inr (Or.inl h')
    · exact Or.inr (Or.inr h')
  · intro n m w hnm hn
    cases hm : updPis (updPis Pis i Pi₁) j Pi₂ m w with
    | none => rfl
    | some τ =>
      exfalso
      have hm' : updPis (updPis Pis i Pi₁) j Pi₂ m w ≠ none := by rw [hm]; simp
      rcases back n w hn with ⟨hn₁, hn₂⟩ | ⟨hn₁, hn₂, hn₃⟩ <;>
        rcases back m w hm' with ⟨hm₁, hm₂⟩ | ⟨hm₁, hm₂, hm₃⟩
      · -- both among `i`, `j`: the two halves are disjoint
        rcases hn₁ with rfl | rfl <;> rcases hm₁ with rfl | rfl
        · exact hnm rfl
        · rw [vi] at hn; rw [vj] at hm'; exact hm' (p₁ w hn).2
        · rw [vj] at hn; rw [vi] at hm'; exact hm' (p₂ w hn).2
        · exact hnm rfl
      · exact hn₂ (h.tt m i w hm₁ hm₃)
      · exact hm₂ (h.tt n i w hn₁ hn₃)
      · exact hm₃ (h.tt n m w hnm hn₃)
  · intro n φ hn
    rcases back n (.fut φ) hn with ⟨_, h'⟩ | ⟨_, _, h'⟩
    · exact h.tm i φ h'
    · exact h.tm n φ h'
  · intro n φ hn
    rcases back n (.fut φ) hn with ⟨_, h'⟩ | ⟨_, _, h'⟩
    · exact h.tg i φ h'
    · exact h.tg n φ h'

end Frame

end StreamLog

namespace StreamLog

section FrameAll

variable {P : Program} {Δ : NCtx} {S : State13} {Pis : Ident → PCtx}

theorem Anc.congr_par {S' : State13}
    (hpar : ∀ g, (S'.G g).map GEntry.parent = (S.G g).map GEntry.parent) {g h : GName}
    (ha : Anc S g h) : Anc S' g h := by
  induction ha with
  | refl => exact .refl _
  | @up g g' h ge hG hp _ ih =>
    have e := hpar g
    rw [hG] at e
    cases hG' : S'.G g with
    | none => rw [hG'] at e; cases e
    | some ge' =>
      rw [hG'] at e
      have e' : ge'.parent = ge.parent := Option.some.inj e
      exact .up hG' (e'.trans hp) ih

theorem ReachTop.congr_par {S' : State13}
    (hpar : ∀ g, (S'.G g).map GEntry.parent = (S.G g).map GEntry.parent) {g : GName}
    (ht : ReachTop S g) : ReachTop S' g := by
  induction ht with
  | @top g ge hG hp =>
    have e := hpar g
    rw [hG] at e
    cases hG' : S'.G g with
    | none => rw [hG'] at e; cases e
    | some ge' => rw [hG'] at e; exact .top hG' ((Option.some.inj e).trans hp)
  | @up g g' ge hG hp _ ih =>
    have e := hpar g
    rw [hG] at e
    cases hG' : S'.G g with
    | none => rw [hG'] at e; cases e
    | some ge' => rw [hG'] at e; exact .up hG' ((Option.some.inj e).trans hp) ih

theorem GrpOwns.congr_cap {S' : State13}
    (hcap : ∀ g, (S'.G g).map GEntry.cap = (S.G g).map GEntry.cap) {φ : Name}
    (h : GrpOwns S φ) : GrpOwns S' φ := by
  obtain ⟨g, ge, hG, hc⟩ := h
  have e := hcap g
  rw [hG] at e
  cases hG' : S'.G g with
  | none => rw [hG'] at e; cases e
  | some ge' => rw [hG'] at e; exact ⟨g, ge', hG', (Option.some.inj e).trans hc⟩

/-- **Frame with marks**: the store may change (its domain stays), the mailboxes keep
their queues, capacities and ends (their marks may change), the groups their parents and
capabilities (their marks may change). -/
theorem WTW13U.frameAll (h : WTW13U P Δ S Pis) {S' : State13} {Pis' : Ident → PCtx}
    (hΦdom : ∀ n, S'.Φ n ≠ none ↔ S.Φ n ≠ none)
    (hM : ∀ c mb', S'.M c = some mb' →
      ∃ mb, S.M c = some mb ∧ mb'.q = mb.q ∧ mb'.κ = mb.κ ∧ mb'.ends = mb.ends)
    (hM' : ∀ c mb, S.M c = some mb →
      ∃ mb', S'.M c = some mb' ∧ mb'.q = mb.q ∧ mb'.κ = mb.κ ∧ mb'.ends = mb.ends)
    (hpar : ∀ g, (S'.G g).map GEntry.parent = (S.G g).map GEntry.parent)
    (hcap : ∀ g, (S'.G g).map GEntry.cap = (S.G g).map GEntry.cap)
    (hmarked : ∀ h g ge ge', Anc S' h g → S'.G g = some ge → ge.mark ≠ none →
      S'.G h = some ge' → ge'.mark ≠ none)
    (hstore : ∀ φ f, S'.Φ φ = some f →
      ∃ τ, Δ φ = some (.fut τ) ∧ ∀ v, f = .val v → HasTy P.D Δ Ctx.empty v τ)
    (hfinT : ∃ l : List Ident, ∀ i, S'.T i ≠ none → i ∈ l)
    (hgrp : ∀ i t g, S'.T i = some t → S'.grp i = some g → S.G g ≠ none)
    (htasks : ∀ i t, S'.T i = some t → TaskTyped13 P Δ S (Pis' i) t)
    (hempty : ∀ i, S'.T i = none → ∀ w, Pis' i w = none)
    (hpvar : ∀ i y, Pis' i (.pvar y) = none)
    (htaskOwn : ∀ i φ τ, Pis' i (.fut φ) = some τ →
      S'.Φ φ = some .unbound ∧ Δ φ = some (.fut τ))
    (hmsgOwn : ∀ φ, MsgOwns S φ → S'.Φ φ = some .unbound)
    (hgrpOwn : ∀ φ, GrpOwns S φ → S'.Φ φ = some .unbound)
    (howned : ∀ φ, S'.Φ φ = some .unbound →
      (∃ i, Pis' i (.fut φ) ≠ none) ∨ MsgOwns S φ ∨ GrpOwns S φ)
    (htt : ∀ i j w, i ≠ j → Pis' i w ≠ none → Pis' j w = none)
    (htm : ∀ i φ, Pis' i (.fut φ) ≠ none → ¬ MsgOwns S φ)
    (htg : ∀ i φ, Pis' i (.fut φ) ≠ none → ¬ GrpOwns S φ) :
    WTW13U P Δ S' Pis' := by
  have hcap' : ∀ g, (S.G g).map GEntry.cap = (S'.G g).map GEntry.cap := fun g => (hcap g).symm
  have hGdom : ∀ g, S'.G g ≠ none ↔ S.G g ≠ none := by
    intro g
    have e := hpar g
    constructor
    · intro h' h''; rw [h''] at e; cases hG : S'.G g with
      | none => exact h' hG
      | some _ => rw [hG] at e; cases e
    · intro h' h''; rw [h''] at e; cases hG : S.G g with
      | none => exact h' hG
      | some _ => rw [hG] at e; cases e
  have hMdom : ∀ c, S'.M c ≠ none ↔ S.M c ≠ none := by
    intro c
    constructor
    · intro h'
      cases hc : S'.M c with
      | none => exact absurd hc h'
      | some mb' => obtain ⟨mb, h₀, _⟩ := hM c mb' hc; rw [h₀]; exact fun e => by cases e
    · intro h'
      cases hc : S.M c with
      | none => exact absurd hc h'
      | some mb => obtain ⟨mb', h₀, _⟩ := hM' c mb hc; rw [h₀]; exact fun e => by cases e
  have hend : ∀ n, S'.IsEnd n ↔ S.IsEnd n := by
    intro n
    constructor
    · rintro ⟨c, mb', hc, hn⟩
      obtain ⟨mb, h₀, _, _, he⟩ := hM c mb' hc
      exact ⟨c, mb, h₀, by unfold MBox.HasEnd at hn ⊢; rw [← he]; exact hn⟩
    · rintro ⟨c, mb, hc, hn⟩
      obtain ⟨mb', h₀, _, _, he⟩ := hM' c mb hc
      exact ⟨c, mb', h₀, by unfold MBox.HasEnd at hn ⊢; rw [he]; exact hn⟩
  have msg_back : ∀ φ, MsgOwns S' φ → MsgOwns S φ := by
    rintro φ ⟨c, mb', m, hc, hm, hφ⟩
    obtain ⟨mb, h₀, hq, _⟩ := hM c mb' hc
    exact ⟨c, mb, m, h₀, hq ▸ hm, hφ⟩
  have msg_fwd : ∀ φ, MsgOwns S φ → MsgOwns S' φ := by
    rintro φ ⟨c, mb, m, hc, hm, hφ⟩
    obtain ⟨mb', h₀, hq, _⟩ := hM' c mb hc
    exact ⟨c, mb', m, h₀, hq ▸ hm, hφ⟩
  have hpar' : ∀ g, (S.G g).map GEntry.parent = (S'.G g).map GEntry.parent :=
    fun g => (hpar g).symm
  exact
  { finΦ := by
      obtain ⟨l, hl⟩ := h.finΦ
      exact ⟨l, fun n hn => hl n ((hΦdom n).mp hn)⟩
    finM := by
      obtain ⟨l, hl⟩ := h.finM
      exact ⟨l, fun n hn => hl n ((hMdom n).mp hn)⟩
    finT := hfinT
    finG := by
      obtain ⟨l, hl⟩ := h.finG
      exact ⟨l, fun n hn => hl n ((hGdom n).mp hn)⟩
    dom := fun n => by rw [hΦdom, hMdom, hend]; exact h.dom n
    disj := fun n hn => h.disj n ((hMdom n).mp hn)
    agree := h.agree
    store := hstore
    mbox := fun c mb' hc => by
      obtain ⟨mb, h₀, hq, hk, he⟩ := hM c mb' hc
      obtain ⟨τ, σs, hΔ, hlen, hends, hmsgs⟩ := h.mbox c mb h₀
      refine ⟨τ, σs, hΔ, by rw [hq, hk]; exact hlen, fun cp cm e => hends cp cm (he ▸ e),
        fun m hm => hmsgs m (hq ▸ hm)⟩
    grpTop := fun g ge hg => by
      cases hG : S.G g with
      | none => exact absurd hG ((hGdom g).mp (by rw [hg]; exact fun e => by cases e))
      | some ge₀ => exact ReachTop.congr_par hpar (h.grpTop g ge₀ hG)
    grpCap := fun g ge hg => by
      have e := hcap g
      rw [hg] at e
      cases hG : S.G g with
      | none => rw [hG] at e; cases e
      | some ge₀ =>
        rw [hG] at e
        rw [show ge.cap = ge₀.cap from Option.some.inj e]
        exact h.grpCap g ge₀ hG
    grpOfTask := fun i t g hT hg => (hGdom g).mpr (hgrp i t g hT hg)
    grpMarked := hmarked
    tasks := fun i t hT => by
      have ht := htasks i t hT
      exact ⟨ht.proc, ht.coh.mono_ends (fun c mb hc => by
        obtain ⟨mb', h₀, _, _, he⟩ := hM' c mb hc
        exact ⟨mb', h₀, he⟩), ht.inv⟩
    empty := hempty
    pvar := hpvar
    taskOwn := htaskOwn
    msgOwn := fun φ hφ => hmsgOwn φ (msg_back φ hφ)
    grpOwn := fun φ hφ => hgrpOwn φ (GrpOwns.congr_cap hcap' hφ)
    owned := fun φ hφ => by
      rcases howned φ hφ with h' | h' | h'
      · exact Or.inl h'
      · exact Or.inr (Or.inl (msg_fwd φ h'))
      · exact Or.inr (Or.inr (GrpOwns.congr_cap hcap h'))
    tt := htt
    tm := fun i φ hp hm => htm i φ hp (msg_back φ hm)
    tg := fun i φ hp hg => htg i φ hp (GrpOwns.congr_cap hcap' hg)
    mg := fun φ hm hg => h.mg φ (msg_back φ hm) (GrpOwns.congr_cap hcap' hg)
    mm := fun c₁ c₂ mb₁ mb₂ k₁ k₂ m₁ m₂ φ h₁ hk₁ hφ₁ h₂ hk₂ hφ₂ => by
      obtain ⟨mb₁₀, h₁₀, hq₁, _⟩ := hM c₁ mb₁ h₁
      obtain ⟨mb₂₀, h₂₀, hq₂, _⟩ := hM c₂ mb₂ h₂
      rw [hq₁] at hk₁; rw [hq₂] at hk₂
      exact h.mm c₁ c₂ mb₁₀ mb₂₀ k₁ k₂ m₁ m₂ φ h₁₀ hk₁ hφ₁ h₂₀ hk₂ hφ₂
    gg := fun g₁ g₂ ge₁ ge₂ h₁ h₂ e => by
      have e₁ := hcap g₁
      have e₂ := hcap g₂
      rw [h₁] at e₁; rw [h₂] at e₂
      cases hG₁ : S.G g₁ with
      | none => rw [hG₁] at e₁; cases e₁
      | some ge₁₀ =>
        cases hG₂ : S.G g₂ with
        | none => rw [hG₂] at e₂; cases e₂
        | some ge₂₀ =>
          rw [hG₁] at e₁; rw [hG₂] at e₂
          exact h.gg g₁ g₂ ge₁₀ ge₂₀ hG₁ hG₂
            ((Option.some.inj e₁).symm.trans (e.trans (Option.some.inj e₂))) }

end FrameAll

end StreamLog

namespace StreamLog

section Effects

variable {P : Program} {Δ : NCtx} {S : State13} {Pis : Ident → PCtx}

theorem poison_eq {Φ : FStore} {Q : Proc} {e : Err} {φ : Name} :
    poison Φ Q e φ = if Cap.fut φ ∈ Q.fcaps then some (.err e) else Φ φ := rfl

open Classical in
theorem markM_eq {M : Name → Option MBox} {Q : Proc} {e : Err} {c : Name} :
    markM M Q e c = (M c).map (fun mb =>
      if mb.mark = none ∧ (c ∈ Q.fn ∨ ∃ cp cm, mb.ends = some (cp, cm) ∧ cp ∈ Q.fn) then
        { mb with mark := some e } else mb) := rfl

theorem markM_back {M : Name → Option MBox} {Q : Proc} {e : Err} {c : Name} {mb' : MBox}
    (h : markM M Q e c = some mb') :
    ∃ mb, M c = some mb ∧ mb'.q = mb.q ∧ mb'.κ = mb.κ ∧ mb'.ends = mb.ends := by
  classical
  rw [markM_eq] at h
  cases hc : M c with
  | none => rw [hc] at h; cases h
  | some mb =>
    rw [hc] at h
    refine ⟨mb, rfl, ?_⟩
    have h' := Option.some.inj h
    dsimp only at h'
    split at h' <;> (subst h'; exact ⟨rfl, rfl, rfl⟩)

theorem markM_fwd {M : Name → Option MBox} (Q : Proc) (e : Err) {c : Name} {mb : MBox}
    (h : M c = some mb) :
    ∃ mb', markM M Q e c = some mb' ∧ mb'.q = mb.q ∧ mb'.κ = mb.κ ∧ mb'.ends = mb.ends := by
  classical
  rw [markM_eq, h]
  refine ⟨_, rfl, ?_⟩
  dsimp only
  split <;> exact ⟨rfl, rfl, rfl⟩

open Classical in
theorem markG_eq {g : GName} {e : Err} {h : GName} : markG S g e h = (S.G h).map (fun ge =>
    if h = g then { ge with mark := some e }
    else if Anc S h g ∧ ge.mark = none then { ge with mark := some .aborted } else ge) := rfl

theorem markG_par (g : GName) (e : Err) (h : GName) :
    (markG S g e h).map GEntry.parent = (S.G h).map GEntry.parent := by
  classical
  rw [markG_eq]
  cases S.G h with
  | none => rfl
  | some ge => simp only [Option.map]; split <;> (try split) <;> rfl

theorem markG_cap (g : GName) (e : Err) (h : GName) :
    (markG S g e h).map GEntry.cap = (S.G h).map GEntry.cap := by
  classical
  rw [markG_eq]
  cases S.G h with
  | none => rfl
  | some ge => simp only [Option.map]; split <;> (try split) <;> rfl

/-- The marks of R-ERROR keep "every group below a marked group is marked". -/
theorem WTW13U.markG_marked (h : WTW13U P Δ S Pis) {S' : State13} (g : GName) (e : Err)
    (hG' : S'.G = markG S g e) :
    ∀ h₀ g₀ ge ge', Anc S' h₀ g₀ → S'.G g₀ = some ge → ge.mark ≠ none →
      S'.G h₀ = some ge' → ge'.mark ≠ none := by
  classical
  intro h₀ g₀ ge ge' ha hg₀ hm hh₀
  have hpar : ∀ x, (S.G x).map GEntry.parent = (S'.G x).map GEntry.parent := by
    intro x; rw [hG']; exact (markG_par g e x).symm
  have ha' : Anc S h₀ g₀ := Anc.congr_par hpar ha
  rw [hG', markG_eq] at hh₀ hg₀
  cases hS₀ : S.G h₀ with
  | none => rw [hS₀] at hh₀; cases hh₀
  | some ge₀ =>
    rw [hS₀] at hh₀
    have hh₀' := Option.some.inj hh₀
    dsimp only at hh₀'
    split at hh₀'
    · subst hh₀'; exact fun e' => by cases e'
    · split at hh₀'
      · subst hh₀'; exact fun e' => by cases e'
      · rename_i e₁ e₂
        subst hh₀'
        by_cases hb : Anc S h₀ g
        · -- below the failed group, and already marked
          intro hn; exact e₂ ⟨hb, hn⟩
        -- elsewhere: `g₀` is not the failed group or below it, so its mark is old
        cases hS₁ : S.G g₀ with
        | none => rw [hS₁] at hg₀; cases hg₀
        | some ge₁ =>
          rw [hS₁] at hg₀
          have hg₀' := Option.some.inj hg₀
          dsimp only at hg₀'
          have hng : g₀ ≠ g := fun e' => hb (e' ▸ ha')
          have hnb : ¬ Anc S g₀ g := fun hb' => hb (ha'.trans hb')
          split at hg₀'
          · rename_i e'; exact absurd e' hng
          · split at hg₀'
            · rename_i e'; exact absurd e'.1 hnb
            · subst hg₀'
              exact h.grpMarked h₀ g₀ ge₁ ge₀ ha' hS₁ hm hS₀

theorem WTW13U.taskOwn' (h : WTW13U P Δ S Pis) {i : Ident} {φ : Name}
    (hp : Pis i (.fut φ) ≠ none) : S.Φ φ = some .unbound := by
  cases hq : Pis i (.fut φ) with
  | none => exact absurd hq hp
  | some τ => exact (h.taskOwn i φ τ hq).1

/-- The state after R-ERROR or R-KILL of task `i` with process `Q` and error `e`, with the
groups `G'`. -/
noncomputable def removed (S : State13) (i : Ident) (Q : Proc) (e : Err)
    (G' : GName → Option GEntry) : State13 :=
  { S with Φ := poison S.Φ Q e, M := markM S.M Q e, T := setAt S.T i none, G := G' }

/-- (R-ERROR), (R-KILL): the task `i` is removed; the futures it owns are poisoned, its
channels marked; the groups keep their parents and capabilities. -/
theorem WTW13U.remove (h : WTW13U P Δ S Pis) {i : Ident} {t : Task} (hi : S.T i = some t)
    (hfc : ∀ w, w ∈ t.proc.fcaps ↔ Pis i w ≠ none) (e : Err) {G' : GName → Option GEntry}
    (hpar : ∀ g, (G' g).map GEntry.parent = (S.G g).map GEntry.parent)
    (hcap : ∀ g, (G' g).map GEntry.cap = (S.G g).map GEntry.cap)
    (hmarked : ∀ h₀ g₀ (ge₁ ge₂ : GEntry), Anc (removed S i t.proc e G') h₀ g₀ →
      G' g₀ = some ge₁ → ge₁.mark ≠ none → G' h₀ = some ge₂ → ge₂.mark ≠ none) :
    WTW13U P Δ (removed S i t.proc e G') (updPis Pis i PCtx.empty) := by
  have own_i : ∀ φ, Cap.fut φ ∈ t.proc.fcaps ↔ Pis i (.fut φ) ≠ none := fun φ => hfc _
  have keep : ∀ φ, Pis i (.fut φ) = none → poison S.Φ t.proc e φ = S.Φ φ := by
    intro φ hp
    rw [poison_eq]
    split
    · next hm => exact absurd hp ((own_i φ).mp hm)
    · rfl
  have hPi : ∀ j, j ≠ i → updPis Pis i PCtx.empty j = Pis j := fun j hj => updPis_other _ _ hj
  refine h.frameAll ?_ (fun c mb' hc => markM_back hc)
    (fun c mb hc => markM_fwd _ _ hc) hpar hcap hmarked ?_ (finT_setAt h.finT i none) ?_ ?_ ?_
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro n
    show poison S.Φ t.proc e n ≠ none ↔ S.Φ n ≠ none
    rw [poison_eq]
    split
    · next hm =>
      rw [h.taskOwn' ((own_i n).mp hm)]
      exact ⟨fun _ => Option.some_ne_none _, fun _ => Option.some_ne_none _⟩
    · exact Iff.rfl
  · intro φ f hf
    have hf' : poison S.Φ t.proc e φ = some f := hf
    rw [poison_eq] at hf'
    split at hf'
    · next hm =>
      cases hf'
      obtain ⟨τ, hτ, _⟩ := h.store φ .unbound (h.taskOwn' ((own_i φ).mp hm))
      exact ⟨τ, hτ, fun v e => by cases e⟩
    · exact h.store φ f hf'
  · intro j t' g hT hg
    have hT' : setAt S.T i none j = some t' := hT
    by_cases ej : j = i
    · subst ej; rw [setAt_same] at hT'; cases hT'
    · rw [setAt_other _ _ ej] at hT'; exact h.grpOfTask j t' g hT' hg
  · intro j t' hT
    have hT' : setAt S.T i none j = some t' := hT
    by_cases ej : j = i
    · subst ej; rw [setAt_same] at hT'; cases hT'
    · rw [setAt_other _ _ ej] at hT'; rw [hPi j ej]; exact h.tasks j t' hT'
  · intro j hT w
    by_cases ej : j = i
    · subst ej; rw [updPis_same]; rfl
    · have hT' : setAt S.T i none j = none := hT
      rw [setAt_other _ _ ej] at hT'; rw [hPi j ej]; exact h.empty j hT' w
  · intro j y
    by_cases ej : j = i
    · subst ej; rw [updPis_same]; rfl
    · rw [hPi j ej]; exact h.pvar j y
  · intro j φ τ hp
    by_cases ej : j = i
    · subst ej; rw [updPis_same] at hp; cases hp
    rw [hPi j ej] at hp
    have hpi : Pis i (.fut φ) = none :=
      h.tt j i _ ej (by rw [hp]; exact fun e => by cases e)
    show poison S.Φ t.proc e φ = _ ∧ _
    rw [keep φ hpi]
    exact h.taskOwn j φ τ hp
  · intro φ hm
    show poison S.Φ t.proc e φ = _
    have hpi : Pis i (.fut φ) = none := by
      cases hp : Pis i (.fut φ) with
      | none => rfl
      | some τ => exact absurd hm (h.tm i φ (by rw [hp]; exact fun e => by cases e))
    rw [keep φ hpi]
    exact h.msgOwn φ hm
  · intro φ hg
    show poison S.Φ t.proc e φ = _
    have hpi : Pis i (.fut φ) = none := by
      cases hp : Pis i (.fut φ) with
      | none => rfl
      | some τ => exact absurd hg (h.tg i φ (by rw [hp]; exact fun e => by cases e))
    rw [keep φ hpi]
    exact h.grpOwn φ hg
  · intro φ hφ
    have hφ' : poison S.Φ t.proc e φ = some .unbound := hφ
    rw [poison_eq] at hφ'
    split at hφ'
    · cases hφ'
    · next hm =>
      rcases h.owned φ hφ' with ⟨j, hj⟩ | h' | h'
      · by_cases ej : j = i
        · subst ej; exact absurd ((own_i φ).mpr hj) hm
        · exact Or.inl ⟨j, by rw [hPi j ej]; exact hj⟩
      · exact Or.inr (Or.inl h')
      · exact Or.inr (Or.inr h')
  · intro j k w hjk hj
    by_cases ej : j = i
    · subst ej; rw [updPis_same] at hj; exact absurd rfl hj
    by_cases ek : k = i
    · subst ek; rw [updPis_same]; rfl
    rw [hPi j ej] at hj; rw [hPi k ek]; exact h.tt j k w hjk hj
  · intro j φ hj
    by_cases ej : j = i
    · subst ej; rw [updPis_same] at hj; exact absurd rfl hj
    rw [hPi j ej] at hj; exact h.tm j φ hj
  · intro j φ hj
    by_cases ej : j = i
    · subst ej; rw [updPis_same] at hj; exact absurd rfl hj
    rw [hPi j ej] at hj; exact h.tg j φ hj

end Effects

end StreamLog

namespace StreamLog

section Bind

variable {P : Program} {Δ : NCtx} {S : State13} {Pis : Ident → PCtx}

/-- The owner obligations when task `i` keeps part of its context and nobody else changes. -/
theorem WTW13U.sub_owners (h : WTW13U P Δ S Pis) {i : Ident} {Pi' : PCtx}
    (hsub : ∀ w, Pi' w ≠ none → Pis i w ≠ none) :
    (∀ j y, updPis Pis i Pi' j (.pvar y) = none) ∧
    (∀ j k w, j ≠ k → updPis Pis i Pi' j w ≠ none → updPis Pis i Pi' k w = none) ∧
    (∀ j φ, updPis Pis i Pi' j (.fut φ) ≠ none → ¬ MsgOwns S φ) ∧
    (∀ j φ, updPis Pis i Pi' j (.fut φ) ≠ none → ¬ GrpOwns S φ) := by
  have back : ∀ j w, updPis Pis i Pi' j w ≠ none → Pis j w ≠ none := by
    intro j w hw
    by_cases e : j = i
    · subst e; rw [updPis_same] at hw; exact hsub w hw
    · rw [updPis_other _ _ e] at hw; exact hw
  refine ⟨fun j y => ?_, fun j k w hjk hj => ?_, fun j φ hj => h.tm j φ (back j _ hj),
    fun j φ hj => h.tg j φ (back j _ hj)⟩
  · cases hp : updPis Pis i Pi' j (.pvar y) with
    | none => rfl
    | some τ => exact absurd (h.pvar j y) (back j _ (by rw [hp]; exact Option.some_ne_none _))
  · cases hp : updPis Pis i Pi' k w with
    | none => rfl
    | some τ =>
      exact absurd (h.tt j k w hjk (back j w hj)) (back k w (by rw [hp]; exact Option.some_ne_none _))

/-- (R-BIND): `φ!` leaves the binder's `Π`, and `Φ(φ)` becomes `Some(v)`. -/
theorem WTW13U.bind (h : WTW13U P Δ S Pis) {i : Ident} {t₀ t' : Task} (hi : S.T i = some t₀)
    {φ : Name} {τ : Ty} {v : Term} (hp : Pis i (.fut φ) = some τ)
    (hv : HasTy P.D Δ Ctx.empty v τ) (ht' : TaskTyped13 P Δ S ((Pis i).erase (.fut φ)) t') :
    WTW13U P Δ { S with Φ := setAt S.Φ φ (some (.val v)), T := setAt S.T i (some t') }
      (updPis Pis i ((Pis i).erase (.fut φ))) := by
  obtain ⟨hΦφ, hΔφ⟩ := h.taskOwn i φ τ hp
  have hpφ : Pis i (.fut φ) ≠ none := by rw [hp]; exact Option.some_ne_none _
  have hsub : ∀ w, (Pis i).erase (.fut φ) w ≠ none → Pis i w ≠ none := fun w hw =>
    PCtx.erase_ne_none hw
  obtain ⟨hpv, htt, htm, htg⟩ := h.sub_owners hsub
  -- a future other than `φ` keeps its entry
  have other : ∀ φ', φ' ≠ φ → setAt S.Φ φ (some (.val v)) φ' = S.Φ φ' := fun φ' e =>
    setAt_other _ _ e
  have not_φ_msg : ∀ φ', MsgOwns S φ' → φ' ≠ φ := fun φ' hm e => h.tm i φ (e ▸ hpφ) (e ▸ hm)
  have not_φ_grp : ∀ φ', GrpOwns S φ' → φ' ≠ φ := fun φ' hg e => h.tg i φ (e ▸ hpφ) (e ▸ hg)
  refine h.frameAll (fun n => ?_) (fun c mb' hc => ⟨mb', hc, rfl, rfl, rfl⟩)
    (fun c mb hc => ⟨mb, hc, rfl, rfl, rfl⟩) (fun _ => rfl) (fun _ => rfl)
    (fun h₀ g₀ ge ge' ha hg hm hh => h.grpMarked h₀ g₀ ge ge' (Anc.congr' ha rfl) hg hm hh)
    ?_ (finT_setAt h.finT i _) ?_ ?_ ?_ hpv ?_ ?_ ?_ ?_ htt htm htg
  · show setAt S.Φ φ (some (.val v)) n ≠ none ↔ S.Φ n ≠ none
    by_cases e : n = φ
    · subst e; rw [setAt_same, hΦφ]
      exact ⟨fun _ => Option.some_ne_none _, fun _ => Option.some_ne_none _⟩
    · rw [other n e]
  · intro φ' f hf
    have hf' : setAt S.Φ φ (some (.val v)) φ' = some f := hf
    by_cases e : φ' = φ
    · subst e; rw [setAt_same] at hf'; cases hf'
      exact ⟨τ, hΔφ, fun v' e' => by cases e'; exact hv⟩
    · rw [other φ' e] at hf'; exact h.store φ' f hf'
  · intro j t g hT hg
    have hT' : setAt S.T i (some t') j = some t := hT
    by_cases e : j = i
    · subst e; exact h.grpOfTask j t₀ g hi hg
    · rw [setAt_other _ _ e] at hT'; exact h.grpOfTask j t g hT' hg
  · intro j t hT
    have hT' : setAt S.T i (some t') j = some t := hT
    by_cases e : j = i
    · subst e; rw [setAt_same] at hT'; cases hT'; rw [updPis_same]; exact ht'
    · rw [setAt_other _ _ e] at hT'; rw [updPis_other _ _ e]; exact h.tasks j t hT'
  · intro j hT w
    have hT' : setAt S.T i (some t') j = none := hT
    by_cases e : j = i
    · subst e; rw [setAt_same] at hT'; cases hT'
    · rw [setAt_other _ _ e] at hT'; rw [updPis_other _ _ e]; exact h.empty j hT' w
  · intro j φ' τ' hp'
    have hne : φ' ≠ φ := by
      intro e; subst e
      by_cases ej : j = i
      · subst ej; rw [updPis_same, PCtx.erase_same] at hp'; cases hp'
      · rw [updPis_other _ _ ej] at hp'
        exact h.tt j i _ ej (by rw [hp']; exact Option.some_ne_none _) ▸ hpφ <| rfl
    show setAt S.Φ φ (some (.val v)) φ' = _ ∧ _
    rw [other φ' hne]
    by_cases ej : j = i
    · subst ej; rw [updPis_same, PCtx.erase_other (fun e => hne (Cap.fut.inj e))] at hp'
      exact h.taskOwn j φ' τ' hp'
    · rw [updPis_other _ _ ej] at hp'; exact h.taskOwn j φ' τ' hp'
  · intro φ' hm
    show setAt S.Φ φ (some (.val v)) φ' = _
    rw [other φ' (not_φ_msg φ' hm)]; exact h.msgOwn φ' hm
  · intro φ' hg
    show setAt S.Φ φ (some (.val v)) φ' = _
    rw [other φ' (not_φ_grp φ' hg)]; exact h.grpOwn φ' hg
  · intro φ' hφ'
    have hφ'' : setAt S.Φ φ (some (.val v)) φ' = some .unbound := hφ'
    by_cases e : φ' = φ
    · subst e; rw [setAt_same] at hφ''; cases hφ''
    rw [other φ' e] at hφ''
    rcases h.owned φ' hφ'' with ⟨j, hj⟩ | h' | h'
    · refine Or.inl ⟨j, ?_⟩
      by_cases ej : j = i
      · subst ej; rw [updPis_same, PCtx.erase_other (fun e' => e (Cap.fut.inj e'))]; exact hj
      · rw [updPis_other _ _ ej]; exact hj
    · exact Or.inr (Or.inl h')
    · exact Or.inr (Or.inr h')

end Bind

end StreamLog

namespace StreamLog

/-! ### Message types -/

/-- A term with no variable has no message type: no rule gives one. -/
theorem HasTy.notMsg {D : Decls} {Δ : NCtx} {Γ : Ctx} {t : Term} {τ : Ty}
    (h : HasTy D Δ Γ t τ) (ht : t.vars = []) : τ.NotMsg := by
  cases h with
  | var => simp [Term.vars] at ht
  | const hc => cases hc <;> exact fun a b e => by cases e
  | _ => exact fun a b e => by cases e

theorem HasTy.notMsg_empty {D : Decls} {Δ : NCtx} {t : Term} {τ : Ty}
    (h : HasTy D Δ Ctx.empty t τ) : τ.NotMsg := by
  cases h with
  | var hx => cases hx
  | const hc => cases hc <;> exact fun a b e => by cases e
  | _ => exact fun a b e => by cases e

/-- The decomposition of a message type into payload and promises is unique. -/
theorem Ty.msgOf_inj {τ₁ τ₂ : Ty} {σs₁ σs₂ : List Ty} (h₁ : τ₁.NotMsg) (h₂ : τ₂.NotMsg)
    (e : τ₁.msgOf σs₁ = τ₂.msgOf σs₂) : τ₁ = τ₂ ∧ σs₁ = σs₂ := by
  cases σs₁ with
  | nil =>
    cases σs₂ with
    | nil => exact ⟨e, rfl⟩
    | cons σ σs => exact absurd e (h₁ τ₂ (σ :: σs))
  | cons σ σs =>
    cases σs₂ with
    | nil => exact absurd e.symm (h₂ τ₁ (σ :: σs))
    | cons σ' σs' =>
      have e' : Ty.msg τ₁ (σ :: σs) = Ty.msg τ₂ (σ' :: σs') := e
      cases e'
      exact ⟨rfl, rfl⟩

/-- A send on `c` or `c⁺` is typed at the channel's message type. -/
theorem send_chan_type {D : Decls} {Δ : NCtx} {Γ : Ctx} {c k : Name} {mb : MBox} {μ μc : Ty}
    (hc : Δ c = some (.ch μc))
    (hends : ∀ cp cm, mb.ends = some (cp, cm) → Δ cp = some (.snd μc) ∧ Δ cm = some (.rcv μc))
    (hpos : mb.SendPos c k)
    (hk : HasTy D Δ Γ (.name k) (.ch μ) ∨ HasTy D Δ Γ (.name k) (.snd μ)) : μ = μc := by
  rcases hpos with rfl | ⟨cm, he⟩
  · rcases hk with hk | hk
    · cases hk with | chan h' => rw [hc] at h'; cases h'; rfl
    · cases hk with | sndEnd h' => rw [hc] at h'; cases h'
  · have hk' := (hends k cm he).1
    rcases hk with hk | hk
    · cases hk with | chan h' => rw [hk'] at h'; cases h'
    · cases hk with | sndEnd h' => rw [hk'] at h'; cases h'; rfl

/-- A receive on `c` or `c⁻` is typed at the channel's message type. -/
theorem recv_chan_type {D : Decls} {Δ : NCtx} {Γ : Ctx} {c k : Name} {mb : MBox} {μ μc : Ty}
    (hc : Δ c = some (.ch μc))
    (hends : ∀ cp cm, mb.ends = some (cp, cm) → Δ cp = some (.snd μc) ∧ Δ cm = some (.rcv μc))
    (hpos : mb.RecvPos c k)
    (hk : HasTy D Δ Γ (.name k) (.ch μ) ∨ HasTy D Δ Γ (.name k) (.rcv μ)) : μ = μc := by
  rcases hpos with rfl | ⟨cp, he⟩
  · rcases hk with hk | hk
    · cases hk with | chan h' => rw [hc] at h'; cases h'; rfl
    · cases hk with | rcvEnd h' => rw [hc] at h'; cases h'
  · have hk' := (hends cp k he).2
    rcases hk with hk | hk
    · cases hk with | chan h' => rw [hk'] at h'; cases h'
    · cases hk with | rcvEnd h' => rw [hk'] at h'; cases h'; rfl

theorem getElem?_append_single {α : Type} {l : List α} {a b : α} {k : Nat}
    (h : (l ++ [a])[k]? = some b) : (l[k]? = some b) ∨ (k = l.length ∧ b = a) := by
  by_cases hk : k < l.length
  · left; rw [List.getElem?_append_left hk] at h; exact h
  · right
    rw [List.getElem?_append_right (Nat.le_of_not_lt hk)] at h
    have hk' : k - l.length = 0 := by
      cases hkl : k - l.length with
      | zero => rfl
      | succ n => rw [hkl] at h; simp at h
    rw [hk'] at h
    simp at h
    exact ⟨by omega, h.symm⟩

theorem mem_zip_map_fut {φs : List Name} {σs : List Ty} {w : Cap} {σ : Ty}
    (h : (w, σ) ∈ (φs.map Cap.fut).zip σs) : ∃ φ, w = .fut φ ∧ (φ, σ) ∈ φs.zip σs := by
  rw [List.zip_map_left] at h
  obtain ⟨⟨φ, σ'⟩, hm, e⟩ := List.mem_map.mp h
  simp only [Prod.map, Prod.mk.injEq, id] at e
  obtain ⟨rfl, rfl⟩ := e
  exact ⟨φ, rfl, hm⟩

end StreamLog

namespace StreamLog

/-- `S` with new mailboxes and tasks. -/
def State13.withMT (S : State13) (M : Name → Option MBox) (T : Tasks) : State13 :=
  { S with M := M, T := T }

section Send

variable {P : Program} {Δ : NCtx} {S : State13} {Pis : Ident → PCtx}

/-- (R-SEND): the message `⟨t ; φ̄!⟩` joins the queue of `c`, and the capabilities `φ̄!` move
from the sender's `Π` to the mailbox. -/
theorem WTW13U.send (h : WTW13U P Δ S Pis) {i : Ident} {t₀ : Task} (hi : S.T i = some t₀)
    {c : Name} {mb : MBox} (hc : S.M c = some mb) (hroom : mb.q.length < mb.κ)
    {t : Term} {φs : List Name} {τ : Ty} {σs : List Ty}
    (ht : HasTy P.D Δ Ctx.empty t τ) (hμ : Δ c = some (.ch (τ.msgOf σs)))
    (hnd : φs.Nodup) (hlen : φs.length = σs.length)
    (hcaps : ∀ φ σ, (φ, σ) ∈ φs.zip σs → Pis i (.fut φ) = some σ)
    {t' : Task} (ht' : TaskTyped13 P Δ S ((Pis i).eraseL (φs.map Cap.fut)) t')
    (mbN : MBox) (hq' : mbN.q = mb.q ++ [⟨t, φs⟩]) (hk' : mbN.κ = mb.κ)
    (he' : mbN.ends = mb.ends) :
    WTW13U P Δ (S.withMT (setAt S.M c (some mbN)) (setAt S.T i (some t')))
      (updPis Pis i ((Pis i).eraseL (φs.map Cap.fut))) := by
  -- the capabilities of the message were task `i`'s
  have hown : ∀ φ, φ ∈ φs → Pis i (.fut φ) ≠ none := by
    intro φ hφ
    obtain ⟨σ, hσ⟩ := List.exists_mem_zip_left hφ hlen
    rw [hcaps φ σ hσ]; exact Option.some_ne_none _
  have hsub : ∀ w, (Pis i).eraseL (φs.map Cap.fut) w ≠ none → Pis i w ≠ none :=
    fun w hw => PCtx.eraseL_ne_none hw
  obtain ⟨hpv, htt, _, htg⟩ := h.sub_owners hsub
  have hMc : ∀ n, n ≠ c →
      setAt S.M c (some mbN) n = S.M n := fun n e =>
    setAt_other _ _ e
  have hMc' : setAt S.M c (some mbN) c = some mbN := setAt_same _ _ _
  -- the owners by messages after the step
  have msgS' : ∀ φ, MsgOwns (S.withMT (setAt S.M c (some mbN)) (setAt S.T i (some t'))) φ ↔ MsgOwns S φ ∨ φ ∈ φs := by
    intro φ
    constructor
    · rintro ⟨c', mb', m, h₁, hm, hφ⟩
      have h₁' : setAt S.M c (some mbN) c' = some mb' := h₁
      by_cases e : c' = c
      · subst e; rw [hMc'] at h₁'; cases h₁'
        rw [hq'] at hm
        rcases List.mem_append.mp hm with hm | hm
        · exact Or.inl ⟨c', mb, m, hc, hm, hφ⟩
        · rw [List.mem_singleton.mp hm] at hφ; exact Or.inr hφ
      · rw [hMc c' e] at h₁'; exact Or.inl ⟨c', mb', m, h₁', hm, hφ⟩
    · rintro (⟨c', mb', m, h₁, hm, hφ⟩ | hφ)
      · by_cases e : c' = c
        · subst e; rw [hc] at h₁; cases h₁
          exact ⟨c', mbN, m, hMc', by rw [hq']; exact List.mem_append_left _ hm, hφ⟩
        · exact ⟨c', mb', m, by show setAt _ _ _ c' = _; rw [hMc c' e]; exact h₁, hm, hφ⟩
      · exact ⟨c, mbN, ⟨t, φs⟩, hMc', by rw [hq']; exact List.mem_append_right _ List.mem_cons_self, hφ⟩
  have hMdom : ∀ n, setAt S.M c (some mbN) n ≠ none ↔
      S.M n ≠ none := by
    intro n
    by_cases e : n = c
    · subst e; rw [hMc', hc]
      exact ⟨fun _ => Option.some_ne_none _, fun _ => Option.some_ne_none _⟩
    · rw [hMc n e]
  have hends : ∀ n mb', S.M n = some mb' → ∃ mb'',
      setAt S.M c (some mbN) n = some mb'' ∧
        mb''.ends = mb'.ends := by
    intro n mb' hn
    by_cases e : n = c
    · subst e; rw [hc] at hn; cases hn; exact ⟨mbN, hMc', he'⟩
    · exact ⟨mb', by rw [hMc n e]; exact hn, rfl⟩
  have hend : ∀ n, State13.IsEnd (S.withMT (setAt S.M c (some mbN)) (setAt S.T i (some t'))) n ↔ S.IsEnd n := by
    intro n
    constructor
    · rintro ⟨c', mb', h₁, hn⟩
      have h₁' : setAt S.M c (some mbN) c' = some mb' := h₁
      by_cases e : c' = c
      · subst e; rw [hMc'] at h₁'; cases h₁'
        exact ⟨c', mb, hc, by unfold MBox.HasEnd at hn ⊢; rw [← he']; exact hn⟩
      · rw [hMc c' e] at h₁'; exact ⟨c', mb', h₁', hn⟩
    · rintro ⟨c', mb', h₁, hn⟩
      obtain ⟨mb'', h₂, he⟩ := hends c' mb' h₁
      exact ⟨c', mb'', h₂, by unfold MBox.HasEnd at hn ⊢; rw [he]; exact hn⟩
  have hPi : ∀ j, j ≠ i → updPis Pis i ((Pis i).eraseL (φs.map Cap.fut)) j = Pis j :=
    fun j e => updPis_other _ _ e
  exact
  { finΦ := h.finΦ
    finM := by
      obtain ⟨l, hl⟩ := h.finM
      exact ⟨l, fun n hn => hl n ((hMdom n).mp hn)⟩
    finT := finT_setAt h.finT i _
    finG := h.finG
    dom := fun n => by
      show Δ n ≠ none ↔ (S.Φ n ≠ none ∨ setAt S.M c _ n ≠ none ∨ _ ∨ _)
      rw [hMdom, hend]; exact h.dom n
    disj := fun n hn => h.disj n ((hMdom n).mp hn)
    agree := h.agree
    store := h.store
    mbox := by
      intro n mb' hn
      have hn' : setAt S.M c (some mbN) n = some mb' := hn
      by_cases e : n = c
      · subst e; rw [hMc'] at hn'; cases hn'
        obtain ⟨τc, σsc, hΔc, hlenc, hendsc, hmsgs⟩ := h.mbox n mb hc
        rw [hμ] at hΔc
        have eμ : τ.msgOf σs = τc.msgOf σsc := Ty.ch.inj (Option.some.inj hΔc)
        refine ⟨τ, σs, hμ, ?_, ?_, ?_⟩
        · rw [hq', hk', List.length_append]; exact Nat.succ_le_of_lt hroom
        · intro cp cm he; rw [eμ]; exact hendsc cp cm (he' ▸ he)
        · intro m hm
          rw [hq'] at hm
          rcases List.mem_append.mp hm with hm | hm
          · obtain ⟨hv, hnd', hl', hz⟩ := hmsgs m hm
            obtain ⟨e₁, e₂⟩ := Ty.msgOf_inj (ht.notMsg_empty) (hv.notMsg_empty) eμ
            subst e₁; subst e₂
            exact ⟨hv, hnd', hl', hz⟩
          · rw [List.mem_singleton.mp hm]
            refine ⟨ht, hnd, hlen, fun φ σ hz => ?_⟩
            exact (h.taskOwn i φ σ (hcaps φ σ hz)).2
      · rw [hMc n e] at hn'
        exact h.mbox n mb' hn'
    grpTop := fun g ge hg => ReachTop.congr' (h.grpTop g ge hg) rfl
    grpCap := h.grpCap
    grpOfTask := fun j t'' g hT hg => by
      have hT' : setAt S.T i (some t') j = some t'' := hT
      by_cases e : j = i
      · subst e; exact h.grpOfTask j t₀ g hi hg
      · rw [setAt_other _ _ e] at hT'; exact h.grpOfTask j t'' g hT' hg
    grpMarked := fun h₀ g₀ ge ge' ha hg hm hh =>
      h.grpMarked h₀ g₀ ge ge' (Anc.congr' ha rfl) hg hm hh
    tasks := fun j t'' hT => by
      have hT' : setAt S.T i (some t') j = some t'' := hT
      have hcoh : ∀ {Pi : PCtx} {tt : Task}, TaskTyped13 P Δ S Pi tt →
          TaskTyped13 P Δ (S.withMT (setAt S.M c (some mbN)) (setAt S.T i (some t'))) Pi tt :=
        fun ht₀ => ⟨ht₀.proc, ht₀.coh.mono_ends hends, ht₀.inv⟩
      by_cases e : j = i
      · subst e; rw [setAt_same] at hT'; cases hT'; rw [updPis_same]; exact hcoh ht'
      · rw [setAt_other _ _ e] at hT'; rw [hPi j e]; exact hcoh (h.tasks j t'' hT')
    empty := fun j hT w => by
      have hT' : setAt S.T i (some t') j = none := hT
      by_cases e : j = i
      · subst e; rw [setAt_same] at hT'; cases hT'
      · rw [setAt_other _ _ e] at hT'; rw [hPi j e]; exact h.empty j hT' w
    pvar := hpv
    taskOwn := fun j φ σ hp => by
      by_cases e : j = i
      · subst e; rw [updPis_same] at hp
        have hnm : Cap.fut φ ∉ φs.map Cap.fut := fun hm => by
          rw [PCtx.eraseL_of_mem hm] at hp; cases hp
        rw [PCtx.eraseL_of_not_mem hnm] at hp
        exact h.taskOwn j φ σ hp
      · rw [hPi j e] at hp; exact h.taskOwn j φ σ hp
    msgOwn := fun φ hφ => by
      rcases (msgS' φ).mp hφ with h' | h'
      · exact h.msgOwn φ h'
      · exact h.taskOwn' (hown φ h')
    grpOwn := h.grpOwn
    owned := fun φ hφ => by
      rcases h.owned φ hφ with ⟨j, hj⟩ | h' | h'
      · by_cases e : j = i
        · subst e
          by_cases hm : φ ∈ φs
          · exact Or.inr (Or.inl ((msgS' φ).mpr (Or.inr hm)))
          · refine Or.inl ⟨j, ?_⟩
            rw [updPis_same, PCtx.eraseL_of_not_mem (fun hm' => hm (by
              obtain ⟨φ', hφ', e'⟩ := List.mem_map.mp hm'
              rw [← Cap.fut.inj e']; exact hφ'))]
            exact hj
        · exact Or.inl ⟨j, by rw [hPi j e]; exact hj⟩
      · exact Or.inr (Or.inl ((msgS' φ).mpr (Or.inl h')))
      · exact Or.inr (Or.inr h')
    tt := htt
    tm := fun j φ hj hm => by
      rcases (msgS' φ).mp hm with h' | h'
      · by_cases e : j = i
        · subst e; rw [updPis_same] at hj; exact h.tm j φ (hsub _ hj) h'
        · rw [hPi j e] at hj; exact h.tm j φ hj h'
      · by_cases e : j = i
        · subst e; rw [updPis_same, PCtx.eraseL_of_mem (List.mem_map_of_mem h')] at hj
          exact hj rfl
        · rw [hPi j e] at hj
          exact h.tt j i _ e hj ▸ hown φ h' <| rfl
    tg := htg
    mg := fun φ hm hg => by
      rcases (msgS' φ).mp hm with h' | h'
      · exact h.mg φ h' hg
      · exact h.tg i φ (hown φ h') hg
    mm := by
      intro c₁ c₂ mb₁ mb₂ k₁ k₂ m₁ m₂ φ h₁ hk₁ hφ₁ h₂ hk₂ hφ₂
      have h₁' : setAt S.M c (some mbN) c₁ = some mb₁ := h₁
      have h₂' : setAt S.M c (some mbN) c₂ = some mb₂ := h₂
      -- an occurrence after the step is an old one, or one in the new message
      have occ : ∀ (c' : Name) (mb' : MBox) (k' : Nat) (m' : Msg), setAt S.M c (some mbN) c' =
          some mb' → mb'.q[k']? = some m' → φ ∈ m'.caps →
          (∃ mb₀, S.M c' = some mb₀ ∧ mb₀.q[k']? = some m') ∨
          (c' = c ∧ k' = mb.q.length ∧ φ ∈ φs) := by
        intro c' mb' k' m' hc' hk' hφ'
        by_cases e : c' = c
        · subst e; rw [hMc'] at hc'; cases hc'
          rw [hq'] at hk'
          rcases getElem?_append_single hk' with hk'' | ⟨ek, em⟩
          · exact Or.inl ⟨mb, hc, hk''⟩
          · subst em; exact Or.inr ⟨rfl, ek, hφ'⟩
        · rw [hMc c' e] at hc'; exact Or.inl ⟨mb', hc', hk'⟩
      have old_not_new : ∀ (c' : Name) (mb₀ : MBox) (k' : Nat) (m' : Msg), S.M c' = some mb₀ →
          mb₀.q[k']? = some m' →
          φ ∈ m'.caps → φ ∉ φs := by
        intro c' mb₀ k' m' hc' hk' hφ' hφs
        have hm' : m' ∈ mb₀.q := List.mem_of_getElem? hk'
        exact h.tm i φ (hown φ hφs) ⟨c', mb₀, m', hc', hm', hφ'⟩
      rcases occ c₁ mb₁ k₁ m₁ h₁' hk₁ hφ₁ with ⟨mb₁₀, h₁₀, hk₁₀⟩ | ⟨e₁, ek₁, hφs₁⟩ <;>
        rcases occ c₂ mb₂ k₂ m₂ h₂' hk₂ hφ₂ with ⟨mb₂₀, h₂₀, hk₂₀⟩ | ⟨e₂, ek₂, hφs₂⟩
      · exact h.mm c₁ c₂ mb₁₀ mb₂₀ k₁ k₂ m₁ m₂ φ h₁₀ hk₁₀ hφ₁ h₂₀ hk₂₀ hφ₂
      · exact absurd hφs₂ (old_not_new c₁ mb₁₀ k₁ m₁ h₁₀ hk₁₀ hφ₁)
      · exact absurd hφs₁ (old_not_new c₂ mb₂₀ k₂ m₂ h₂₀ hk₂₀ hφ₂)
      · exact ⟨e₁.trans e₂.symm, ek₁.trans ek₂.symm⟩
    gg := h.gg }

end Send

end StreamLog

namespace StreamLog

theorem PCtx.insL_some {Pi : PCtx} {v : Cap} {τ : Ty} :
    ∀ {L : List (Cap × Ty)}, Pi.insL L v = some τ → (v, τ) ∈ L ∨ Pi v = some τ
  | [], h => Or.inr h
  | (w, σ) :: L, h => by
    have h' : (Pi.insL L).ins w σ v = some τ := h
    by_cases e : v = w
    · subst e; rw [PCtx.ins_same] at h'; cases h'; exact Or.inl List.mem_cons_self
    · rw [PCtx.ins_other _ e] at h'
      rcases PCtx.insL_some h' with h'' | h''
      · exact Or.inl (List.mem_cons_of_mem _ h'')
      · exact Or.inr h''

section Recv

variable {P : Program} {Δ : NCtx} {S : State13} {Pis : Ident → PCtx}

/-- (R-RECV), (R-ON-RECV): the first message leaves the queue of `c`, and its capabilities
move from the mailbox to the receiver's `Π`. -/
theorem WTW13U.recv (h : WTW13U P Δ S Pis) {i : Ident} {t₀ : Task} (hi : S.T i = some t₀)
    {c : Name} {mb : MBox} {m : Msg} (hc : S.M c = some mb) {σs : List Ty}
    (hlen : m.caps.length = σs.length)
    (hσ : ∀ φ σ, (φ, σ) ∈ m.caps.zip σs → Δ φ = some (.fut σ))
    (mbN : MBox) (hq' : mb.q = m :: mbN.q) (hk' : mbN.κ = mb.κ) (he' : mbN.ends = mb.ends)
    {t' : Task} (ht' : TaskTyped13 P Δ S ((Pis i).insL ((m.caps.map Cap.fut).zip σs)) t') :
    WTW13U P Δ (S.withMT (setAt S.M c (some mbN)) (setAt S.T i (some t')))
      (updPis Pis i ((Pis i).insL ((m.caps.map Cap.fut).zip σs))) := by
  have hm : m ∈ mb.q := by rw [hq']; exact List.mem_cons_self
  have hm0 : mb.q[0]? = some m := by rw [hq']; rfl
  have hMc : ∀ n, n ≠ c → setAt S.M c (some mbN) n = S.M n := fun n e => setAt_other _ _ e
  have hMc' : setAt S.M c (some mbN) c = some mbN := setAt_same _ _ _
  -- the capabilities of `m` are unbound and owned by `m` alone
  have hmown : ∀ φ, φ ∈ m.caps → MsgOwns S φ := fun φ hφ => ⟨c, mb, m, hc, hm, hφ⟩
  have only_m : ∀ φ, φ ∈ m.caps → ∀ c' mb' (k : Nat) (m' : Msg), S.M c' = some mb' →
      mb'.q[k]? = some m' → φ ∈ m'.caps → c' = c ∧ k = 0 := by
    intro φ hφ c' mb' k m' h₁ hk hφ'
    obtain ⟨e₁, e₂⟩ := h.mm c' c mb' mb k 0 m' m φ h₁ hk hφ' hc hm0 hφ
    exact ⟨e₁, e₂⟩
  -- a message after the step is one of before, in the tail at `c`
  have msg_back : ∀ c' mb' (k : Nat) (m' : Msg), setAt S.M c (some mbN) c' = some mb' →
      mb'.q[k]? = some m' →
      ∃ mb₀ k₀, S.M c' = some mb₀ ∧ mb₀.q[k₀]? = some m' ∧ (c' = c → k₀ = k + 1) ∧
        (c' ≠ c → k₀ = k) := by
    intro c' mb' k m' h₁ hk
    by_cases e : c' = c
    · subst e; rw [hMc'] at h₁; cases h₁
      exact ⟨mb, k + 1, hc, by rw [hq']; exact hk, fun _ => rfl, fun e' => absurd rfl e'⟩
    · rw [hMc c' e] at h₁
      exact ⟨mb', k, h₁, hk, fun e' => absurd e' e, fun _ => rfl⟩
  have msgS' : ∀ φ, MsgOwns (S.withMT (setAt S.M c (some mbN)) (setAt S.T i (some t'))) φ ↔
      MsgOwns S φ ∧ φ ∉ m.caps := by
    intro φ
    constructor
    · rintro ⟨c', mb', m', h₁, hm', hφ⟩
      obtain ⟨k, hk⟩ := mem_getElem? hm'
      obtain ⟨mb₀, k₀, h₀, hk₀, hc₁, hc₂⟩ := msg_back c' mb' k m' h₁ hk
      refine ⟨⟨c', mb₀, m', h₀, List.mem_of_getElem? hk₀, hφ⟩, fun hφm => ?_⟩
      obtain ⟨e₁, e₂⟩ := only_m φ hφm c' mb₀ k₀ m' h₀ hk₀ hφ
      rw [hc₁ e₁] at e₂; cases e₂
    · rintro ⟨⟨c', mb', m', h₁, hm', hφ⟩, hφm⟩
      by_cases e : c' = c
      · subst e; rw [hc] at h₁; cases h₁
        rw [hq'] at hm'
        rcases List.mem_cons.mp hm' with e' | hm'
        · subst e'; exact absurd hφ hφm
        · exact ⟨c', mbN, m', hMc', hm', hφ⟩
      · exact ⟨c', mb', m', by show setAt _ _ _ c' = _; rw [hMc c' e]; exact h₁, hm', hφ⟩
  have hMdom : ∀ n, setAt S.M c (some mbN) n ≠ none ↔ S.M n ≠ none := by
    intro n
    by_cases e : n = c
    · subst e; rw [hMc', hc]
      exact ⟨fun _ => Option.some_ne_none _, fun _ => Option.some_ne_none _⟩
    · rw [hMc n e]
  have hends : ∀ n mb', S.M n = some mb' → ∃ mb'',
      setAt S.M c (some mbN) n = some mb'' ∧ mb''.ends = mb'.ends := by
    intro n mb' hn
    by_cases e : n = c
    · subst e; rw [hc] at hn; cases hn; exact ⟨mbN, hMc', he'⟩
    · exact ⟨mb', by rw [hMc n e]; exact hn, rfl⟩
  have hend : ∀ n, (S.withMT (setAt S.M c (some mbN)) (setAt S.T i (some t'))).IsEnd n ↔
      S.IsEnd n := by
    intro n
    constructor
    · rintro ⟨c', mb', h₁, hn⟩
      have h₁' : setAt S.M c (some mbN) c' = some mb' := h₁
      by_cases e : c' = c
      · subst e; rw [hMc'] at h₁'; cases h₁'
        exact ⟨c', mb, hc, by unfold MBox.HasEnd at hn ⊢; rw [← he']; exact hn⟩
      · rw [hMc c' e] at h₁'; exact ⟨c', mb', h₁', hn⟩
    · rintro ⟨c', mb', h₁, hn⟩
      obtain ⟨mb'', h₂, he⟩ := hends c' mb' h₁
      exact ⟨c', mb'', h₂, by unfold MBox.HasEnd at hn ⊢; rw [he]; exact hn⟩
  -- the receiver's new context
  have newPi : ∀ w τ, (Pis i).insL ((m.caps.map Cap.fut).zip σs) w = some τ →
      (∃ φ, w = .fut φ ∧ (φ, τ) ∈ m.caps.zip σs) ∨ Pis i w = some τ := by
    intro w τ hw
    rcases PCtx.insL_some hw with h' | h'
    · exact Or.inl (mem_zip_map_fut h')
    · exact Or.inr h'
  have newPi' : ∀ w, (Pis i).insL ((m.caps.map Cap.fut).zip σs) w ≠ none →
      (∃ φ, w = .fut φ ∧ φ ∈ m.caps) ∨ Pis i w ≠ none := by
    intro w hw
    cases hq : (Pis i).insL ((m.caps.map Cap.fut).zip σs) w with
    | none => exact absurd hq hw
    | some τ =>
      rcases newPi w τ hq with ⟨φ, e, hz⟩ | h'
      · exact Or.inl ⟨φ, e, (List.of_mem_zip hz).1⟩
      · exact Or.inr (by rw [h']; exact Option.some_ne_none _)
  have hPi : ∀ j, j ≠ i → updPis Pis i ((Pis i).insL ((m.caps.map Cap.fut).zip σs)) j = Pis j :=
    fun j e => updPis_other _ _ e
  have hcapsin : ∀ φ, φ ∈ m.caps →
      (Pis i).insL ((m.caps.map Cap.fut).zip σs) (.fut φ) ≠ none := by
    intro φ hφ
    apply PCtx.insL_of_mem
    rw [List.map_fst_zip (by rw [List.length_map]; omega)]
    exact List.mem_map_of_mem hφ
  -- an owner of before that is not `m` stays
  exact
  { finΦ := h.finΦ
    finM := by
      obtain ⟨l, hl⟩ := h.finM
      exact ⟨l, fun n hn => hl n ((hMdom n).mp hn)⟩
    finT := finT_setAt h.finT i _
    finG := h.finG
    dom := fun n => by
      show Δ n ≠ none ↔ (S.Φ n ≠ none ∨ setAt S.M c _ n ≠ none ∨ _ ∨ _)
      rw [hMdom, hend]; exact h.dom n
    disj := fun n hn => h.disj n ((hMdom n).mp hn)
    agree := h.agree
    store := h.store
    mbox := by
      intro n mb' hn
      have hn' : setAt S.M c (some mbN) n = some mb' := hn
      by_cases e : n = c
      · subst e; rw [hMc'] at hn'; cases hn'
        obtain ⟨τc, σsc, hΔc, hlenc, hendsc, hmsgs⟩ := h.mbox n mb hc
        refine ⟨τc, σsc, hΔc, ?_, fun cp cm he => hendsc cp cm (he' ▸ he), fun m' hm' => ?_⟩
        · rw [hk']; rw [hq'] at hlenc; simp at hlenc; omega
        · exact hmsgs m' (by rw [hq']; exact List.mem_cons_of_mem _ hm')
      · rw [hMc n e] at hn'; exact h.mbox n mb' hn'
    grpTop := fun g ge hg => ReachTop.congr' (h.grpTop g ge hg) rfl
    grpCap := h.grpCap
    grpOfTask := fun j t'' g hT hg => by
      have hT' : setAt S.T i (some t') j = some t'' := hT
      by_cases e : j = i
      · subst e; exact h.grpOfTask j t₀ g hi hg
      · rw [setAt_other _ _ e] at hT'; exact h.grpOfTask j t'' g hT' hg
    grpMarked := fun h₀ g₀ ge ge' ha hg hm' hh =>
      h.grpMarked h₀ g₀ ge ge' (Anc.congr' ha rfl) hg hm' hh
    tasks := fun j t'' hT => by
      have hT' : setAt S.T i (some t') j = some t'' := hT
      have hcoh : ∀ {Pi : PCtx} {tt : Task}, TaskTyped13 P Δ S Pi tt →
          TaskTyped13 P Δ (S.withMT (setAt S.M c (some mbN)) (setAt S.T i (some t'))) Pi tt :=
        fun ht₀ => ⟨ht₀.proc, ht₀.coh.mono_ends hends, ht₀.inv⟩
      by_cases e : j = i
      · subst e; rw [setAt_same] at hT'; cases hT'; rw [updPis_same]; exact hcoh ht'
      · rw [setAt_other _ _ e] at hT'; rw [hPi j e]; exact hcoh (h.tasks j t'' hT')
    empty := fun j hT w => by
      have hT' : setAt S.T i (some t') j = none := hT
      by_cases e : j = i
      · subst e; rw [setAt_same] at hT'; cases hT'
      · rw [setAt_other _ _ e] at hT'; rw [hPi j e]; exact h.empty j hT' w
    pvar := fun j y => by
      by_cases e : j = i
      · subst e; rw [updPis_same]
        cases hq : (Pis j).insL ((m.caps.map Cap.fut).zip σs) (.pvar y) with
        | none => rfl
        | some τ =>
          rcases newPi _ τ hq with ⟨φ, e', _⟩ | h'
          · cases e'
          · rw [h.pvar j y] at h'; cases h'
      · rw [hPi j e]; exact h.pvar j y
    taskOwn := fun j φ σ hp => by
      by_cases e : j = i
      · subst e; rw [updPis_same] at hp
        rcases newPi _ σ hp with ⟨φ', e', hz⟩ | h'
        · have e'' : φ = φ' := Cap.fut.inj e'
          subst e''
          exact ⟨h.msgOwn φ (hmown φ (List.of_mem_zip hz).1), hσ φ σ hz⟩
        · exact h.taskOwn j φ σ h'
      · rw [hPi j e] at hp; exact h.taskOwn j φ σ hp
    msgOwn := fun φ hφ => h.msgOwn φ ((msgS' φ).mp hφ).1
    grpOwn := h.grpOwn
    owned := fun φ hφ => by
      rcases h.owned φ hφ with ⟨j, hj⟩ | h' | h'
      · by_cases e : j = i
        · subst e
          refine Or.inl ⟨j, ?_⟩
          rw [updPis_same]
          by_cases hφm : φ ∈ m.caps
          · exact hcapsin φ hφm
          · rw [PCtx.insL_of_not_mem (fun hm' => by
              rw [List.map_fst_zip (by rw [List.length_map]; omega)] at hm'
              obtain ⟨φ', hφ', e'⟩ := List.mem_map.mp hm'
              exact hφm (Cap.fut.inj e' ▸ hφ'))]
            exact hj
        · exact Or.inl ⟨j, by rw [hPi j e]; exact hj⟩
      · by_cases hφm : φ ∈ m.caps
        · exact Or.inl ⟨i, by rw [updPis_same]; exact hcapsin φ hφm⟩
        · exact Or.inr (Or.inl ((msgS' φ).mpr ⟨h', hφm⟩))
      · exact Or.inr (Or.inr h')
    tt := fun j k w hjk hj => by
      -- the receiver's new capabilities were the message's, so no other task had them
      have back : ∀ n, updPis Pis i ((Pis i).insL ((m.caps.map Cap.fut).zip σs)) n w ≠ none →
          (n = i ∧ ((∃ φ, w = .fut φ ∧ φ ∈ m.caps) ∨ Pis i w ≠ none)) ∨
          (n ≠ i ∧ Pis n w ≠ none) := by
        intro n hn
        by_cases e : n = i
        · subst e; rw [updPis_same] at hn; exact Or.inl ⟨rfl, newPi' w hn⟩
        · rw [hPi n e] at hn; exact Or.inr ⟨e, hn⟩
      cases hk : updPis Pis i ((Pis i).insL ((m.caps.map Cap.fut).zip σs)) k w with
      | none => rfl
      | some τ =>
        exfalso
        have hk' : updPis Pis i ((Pis i).insL ((m.caps.map Cap.fut).zip σs)) k w ≠ none := by
          rw [hk]; exact Option.some_ne_none _
        rcases back j hj with ⟨rfl, ⟨φ, rfl, hφ⟩ | hj'⟩ | ⟨ej, hj'⟩ <;>
          rcases back k hk' with ⟨rfl, ⟨φ', e', hφ'⟩ | hk''⟩ | ⟨ek, hk''⟩
        · exact hjk rfl
        · exact hjk rfl
        · exact h.tm k φ hk'' (hmown φ hφ)
        · exact hjk rfl
        · exact hjk rfl
        · exact hk'' (h.tt j k _ hjk hj')
        · cases e'; exact h.tm j φ' hj' (hmown φ' hφ')
        · exact hk'' (h.tt j k w hjk hj')
        · exact hk'' (h.tt j k w hjk hj')
    tm := fun j φ hj hm' => by
      obtain ⟨hmS, hφm⟩ := (msgS' φ).mp hm'
      by_cases e : j = i
      · subst e; rw [updPis_same] at hj
        rcases newPi' _ hj with ⟨φ', e', hφ'⟩ | hj'
        · cases e'; exact hφm hφ'
        · exact h.tm j φ hj' hmS
      · rw [hPi j e] at hj; exact h.tm j φ hj hmS
    tg := fun j φ hj hg => by
      by_cases e : j = i
      · subst e; rw [updPis_same] at hj
        rcases newPi' _ hj with ⟨φ', e', hφ'⟩ | hj'
        · have e'' : φ = φ' := Cap.fut.inj e'
          subst e''
          exact h.mg φ (hmown φ hφ') hg
        · exact h.tg j φ hj' hg
      · rw [hPi j e] at hj; exact h.tg j φ hj hg
    mg := fun φ hm' hg => h.mg φ ((msgS' φ).mp hm').1 hg
    mm := by
      intro c₁ c₂ mb₁ mb₂ k₁ k₂ m₁ m₂ φ h₁ hk₁ hφ₁ h₂ hk₂ hφ₂
      obtain ⟨mb₁₀, k₁₀, h₁₀, hk₁₀, a₁, b₁⟩ := msg_back c₁ mb₁ k₁ m₁ h₁ hk₁
      obtain ⟨mb₂₀, k₂₀, h₂₀, hk₂₀, a₂, b₂⟩ := msg_back c₂ mb₂ k₂ m₂ h₂ hk₂
      obtain ⟨e₁, e₂⟩ := h.mm c₁ c₂ mb₁₀ mb₂₀ k₁₀ k₂₀ m₁ m₂ φ h₁₀ hk₁₀ hφ₁ h₂₀ hk₂₀ hφ₂
      refine ⟨e₁, ?_⟩
      subst e₁
      by_cases e : c₁ = c
      · rw [a₁ e, a₂ e] at e₂; omega
      · rw [b₁ e, b₂ e] at e₂; exact e₂
    gg := h.gg }

end Recv

end StreamLog

namespace StreamLog

section Alloc

variable {P : Program} {Δ : NCtx} {S : State13} {Pis : Ident → PCtx}

theorem MBoxTyped.weaken {c : Name} {mb : MBox} {Δ' : NCtx} (h : MBoxTyped P Δ c mb)
    (hle : Δ.Le Δ') : MBoxTyped P Δ' c mb := by
  obtain ⟨τ, σs, hc, hlen, hends, hmsgs⟩ := h
  refine ⟨τ, σs, hle c _ hc, hlen, fun cp cm he => ?_, fun m hm => ?_⟩
  · obtain ⟨h₁, h₂⟩ := hends cp cm he
    exact ⟨hle cp _ h₁, hle cm _ h₂⟩
  · obtain ⟨hv, hnd, hl, hz⟩ := hmsgs m hm
    exact ⟨hv.weaken_names hle, hnd, hl, fun φ σ hφ => hle φ _ (hz φ σ hφ)⟩

theorem TaskTyped13.weaken {Pi : PCtx} {t : Task} {Δ' : NCtx} {S' : State13}
    (h : TaskTyped13 P Δ S Pi t) (hle : Δ.Le Δ')
    (hbn : ∀ c, c ∈ t.proc.bn → Δ' c = none)
    (hM : ∀ c mb, S.M c = some mb → ∃ mb', S'.M c = some mb' ∧ mb'.ends = mb.ends) :
    TaskTyped13 P Δ' S' Pi t := by
  obtain ⟨Γ, hU, hty⟩ := h.proc
  exact ⟨⟨Γ, hU, hty.weaken (Ctx.Le.refl Γ) hle hty.bv_fresh hbn⟩, h.coh.mono_ends hM, h.inv⟩

theorem TaskTyped13.bn_fresh {Pi : PCtx} {t : Task} (h : TaskTyped13 P Δ S Pi t) :
    ∀ c, c ∈ t.proc.bn → Δ c = none := by
  obtain ⟨Γ, _, hty⟩ := h.proc
  exact hty.bn_fresh

/-- An unallocated name is outside the world, and no owner holds it. -/
theorem WTW13U.unalloc (h : WTW13U P Δ S Pis) {n : Name} (hn : Unalloc13 P S n) :
    Δ n = none ∧ (∀ i, Pis i (.fut n) = none) ∧ ¬ MsgOwns S n ∧ ¬ GrpOwns S n := by
  obtain ⟨hΦ, hM, hE, hX⟩ := hn
  refine ⟨?_, fun i => ?_, fun hm => ?_, fun hg => ?_⟩
  · cases hd : Δ n with
    | none => rfl
    | some σ =>
      exfalso
      rcases (h.dom n).mp (by rw [hd]; exact Option.some_ne_none _) with h' | h' | h' | h'
      · exact h' hΦ
      · exact h' hM
      · exact hE h'
      · exact h' hX
  · cases hp : Pis i (.fut n) with
    | none => rfl
    | some τ => rw [(h.taskOwn i n τ hp).1] at hΦ; cases hΦ
  · rw [h.msgOwn n hm] at hΦ; cases hΦ
  · rw [h.grpOwn n hg] at hΦ; cases hΦ

/-- The tasks other than `i` stay typed when the world grows by names they do not bind. -/
theorem WTW13U.others_weaken (h : WTW13U P Δ S Pis) {i : Ident} {Δ' : NCtx} {S' : State13}
    (hle : Δ.Le Δ') (hnew : ∀ n, Δ' n ≠ none → Δ n = none → ¬ Others13 S i n)
    (hM : ∀ c mb, S.M c = some mb → ∃ mb', S'.M c = some mb' ∧ mb'.ends = mb.ends)
    {j : Ident} (hj : j ≠ i) {t : Task} (ht : S.T j = some t) :
    TaskTyped13 P Δ' S' (Pis j) t := by
  have htj := h.tasks j t ht
  refine htj.weaken hle (fun c hc => ?_) hM
  cases hd : Δ' c with
  | none => rfl
  | some σ =>
    exact absurd ⟨j, t, hj, ht, hc⟩
      (hnew c (by rw [hd]; exact Option.some_ne_none _) (htj.bn_fresh c hc))

/-- (R-NEWF): a new unbound future, owned by the task that made it. -/
theorem WTW13U.new_fut (h : WTW13U P Δ S Pis) {i : Ident} {t₀ : Task} (hi : S.T i = some t₀)
    {φ : Name} (hun : Unalloc13 P S φ) (hoth : ¬ Others13 S i φ) (τ : Ty) {t' : Task}
    (ht' : TaskTyped13 P (Δ.ext φ (.fut τ)) S ((Pis i).ins (.fut φ) τ) t') :
    WTW13U P (Δ.ext φ (.fut τ))
      { S with Φ := setAt S.Φ φ (some .unbound), T := setAt S.T i (some t') }
      (updPis Pis i ((Pis i).ins (.fut φ) τ)) := by
  obtain ⟨hΔφ, hnone, hnm, hng⟩ := h.unalloc hun
  have hle : Δ.Le (Δ.ext φ (.fut τ)) := NCtx.le_ext hΔφ (.fut τ)
  have hΦφ : S.Φ φ = none := hun.1
  have vi : updPis Pis i ((Pis i).ins (.fut φ) τ) i = (Pis i).ins (.fut φ) τ := updPis_same _ _ _
  have vo : ∀ n, n ≠ i → updPis Pis i ((Pis i).ins (.fut φ) τ) n = Pis n := fun n hn =>
    updPis_other _ _ hn
  have vw : ∀ n w, w ≠ .fut φ → updPis Pis i ((Pis i).ins (.fut φ) τ) n w = Pis n w := by
    intro n w hw
    by_cases hni : n = i
    · rw [hni, vi, PCtx.ins_other _ hw]
    · rw [vo n hni]
  have vφ : ∀ n, updPis Pis i ((Pis i).ins (.fut φ) τ) n (.fut φ) ≠ none → n = i := by
    intro n hn
    by_cases hni : n = i
    · exact hni
    · rw [vo n hni, hnone n] at hn; exact absurd rfl hn
  have hMid : ∀ c mb, S.M c = some mb → ∃ mb',
      ({ S with Φ := setAt S.Φ φ (some .unbound), T := setAt S.T i (some t') } : State13).M c =
        some mb' ∧ mb'.ends = mb.ends := fun c mb hc => ⟨mb, hc, rfl⟩
  have hΦo : ∀ n, n ≠ φ → setAt S.Φ φ (some FutVal.unbound) n = S.Φ n := fun n e =>
    setAt_other _ _ e
  exact
  { finΦ := by
      obtain ⟨l, hl⟩ := h.finΦ
      refine ⟨φ :: l, fun n hn => ?_⟩
      by_cases e : n = φ
      · exact e ▸ List.mem_cons_self
      · have hn' : setAt S.Φ φ (some FutVal.unbound) n ≠ none := hn
        rw [hΦo n e] at hn'
        exact List.mem_cons_of_mem _ (hl n hn')
    finM := h.finM
    finT := finT_setAt h.finT i _
    finG := h.finG
    dom := fun n => by
      show (Δ.ext φ (.fut τ)) n ≠ none ↔ (setAt S.Φ φ (some FutVal.unbound) n ≠ none ∨ _)
      by_cases e : n = φ
      · subst e; rw [NCtx.ext_same, setAt_same]
        exact ⟨fun _ => Or.inl (Option.some_ne_none _), fun _ => Option.some_ne_none _⟩
      · rw [NCtx.ext_other _ e, hΦo n e]
        exact h.dom n
    disj := h.disj
    agree := fun n σ hn => hle n σ (h.agree n σ hn)
    store := fun n f hn => by
      have hn' : setAt S.Φ φ (some FutVal.unbound) n = some f := hn
      by_cases e : n = φ
      · subst e; rw [setAt_same] at hn'; cases hn'
        exact ⟨τ, NCtx.ext_same _ _ _, fun v e' => by cases e'⟩
      · rw [hΦo n e] at hn'
        obtain ⟨τ', h₁, h₂⟩ := h.store n f hn'
        exact ⟨τ', hle n _ h₁, fun v e' => (h₂ v e').weaken_names hle⟩
    mbox := fun c mb hc => (h.mbox c mb hc).weaken hle
    grpTop := fun g ge hg => ReachTop.congr' (h.grpTop g ge hg) rfl
    grpCap := fun g ge hg => hle _ _ (h.grpCap g ge hg)
    grpOfTask := fun j t g hT hg => by
      have hT' : setAt S.T i (some t') j = some t := hT
      by_cases e : j = i
      · subst e; exact h.grpOfTask j t₀ g hi hg
      · rw [setAt_other _ _ e] at hT'; exact h.grpOfTask j t g hT' hg
    grpMarked := fun h₀ g₀ ge ge' ha hg hm hh =>
      h.grpMarked h₀ g₀ ge ge' (Anc.congr' ha rfl) hg hm hh
    tasks := fun j t hT => by
      have hT' : setAt S.T i (some t') j = some t := hT
      by_cases e : j = i
      · subst e; rw [setAt_same] at hT'; cases hT'; rw [vi]
        exact ⟨ht'.proc, ht'.coh.mono_ends hMid, ht'.inv⟩
      · rw [setAt_other _ _ e] at hT'; rw [vo j e]
        refine h.others_weaken hle (fun n hn hn₀ => ?_) hMid e hT'
        by_cases en : n = φ
        · exact en ▸ hoth
        · rw [NCtx.ext_other _ en] at hn; exact absurd hn₀ hn
    empty := fun j hT w => by
      have hT' : setAt S.T i (some t') j = none := hT
      by_cases e : j = i
      · subst e; rw [setAt_same] at hT'; cases hT'
      · rw [setAt_other _ _ e] at hT'; rw [vo j e]; exact h.empty j hT' w
    pvar := fun j y => by
      rw [vw j _ (fun e => by cases e)]; exact h.pvar j y
    taskOwn := fun j φ' σ hp => by
      show setAt S.Φ φ (some FutVal.unbound) φ' = _ ∧ _
      by_cases e : φ' = φ
      · subst e
        have ej := vφ j (by rw [hp]; exact Option.some_ne_none _)
        subst ej
        rw [vi, PCtx.ins_same] at hp; cases hp
        exact ⟨setAt_same _ _ _, NCtx.ext_same _ _ _⟩
      · rw [vw j _ (fun e' => e (Cap.fut.inj e'))] at hp
        obtain ⟨h₁, h₂⟩ := h.taskOwn j φ' σ hp
        exact ⟨by rw [hΦo φ' e]; exact h₁, hle _ _ h₂⟩
    msgOwn := fun φ' hm => by
      show setAt S.Φ φ (some FutVal.unbound) φ' = _
      have hm' : MsgOwns S φ' := MsgOwns.congr rfl hm
      have e : φ' ≠ φ := fun e => hnm (e ▸ hm')
      rw [hΦo φ' e]; exact h.msgOwn φ' hm'
    grpOwn := fun φ' hg => by
      show setAt S.Φ φ (some FutVal.unbound) φ' = _
      have hg' : GrpOwns S φ' := GrpOwns.congr rfl hg
      have e : φ' ≠ φ := fun e => hng (e ▸ hg')
      rw [hΦo φ' e]; exact h.grpOwn φ' hg'
    owned := fun φ' hφ' => by
      have hφ'' : setAt S.Φ φ (some FutVal.unbound) φ' = some .unbound := hφ'
      by_cases e : φ' = φ
      · subst e
        exact Or.inl ⟨i, by rw [vi, PCtx.ins_same]; exact Option.some_ne_none _⟩
      · rw [hΦo φ' e] at hφ''
        rcases h.owned φ' hφ'' with ⟨j, hj⟩ | h' | h'
        · exact Or.inl ⟨j, by rw [vw j _ (fun e' => e (Cap.fut.inj e'))]; exact hj⟩
        · exact Or.inr (Or.inl (MsgOwns.congr rfl h'))
        · exact Or.inr (Or.inr (GrpOwns.congr rfl h'))
    tt := fun j k w hjk hj => by
      by_cases ew : w = .fut φ
      · subst ew
        have ej := vφ j hj
        cases hk : updPis Pis i ((Pis i).ins (.fut φ) τ) k (.fut φ) with
        | none => rfl
        | some σ =>
          exact absurd (ej.trans (vφ k (by rw [hk]; exact Option.some_ne_none _)).symm) hjk
      · rw [vw j w ew] at hj; rw [vw k w ew]; exact h.tt j k w hjk hj
    tm := fun j φ' hj hm => by
      have hm' : MsgOwns S φ' := MsgOwns.congr rfl hm
      by_cases e : φ' = φ
      · subst e; exact hnm hm'
      · rw [vw j _ (fun e' => e (Cap.fut.inj e'))] at hj; exact h.tm j φ' hj hm'
    tg := fun j φ' hj hg => by
      have hg' : GrpOwns S φ' := GrpOwns.congr rfl hg
      by_cases e : φ' = φ
      · subst e; exact hng hg'
      · rw [vw j _ (fun e' => e (Cap.fut.inj e'))] at hj; exact h.tg j φ' hj hg'
    mg := fun φ' hm hg => h.mg φ' (MsgOwns.congr rfl hm) (GrpOwns.congr rfl hg)
    mm := h.mm
    gg := h.gg }

end Alloc

end StreamLog

namespace StreamLog

/-- The world after `ν c` (no ends) or `ν(c, c⁺, c⁻)`. -/
def chanWorld (Δ : NCtx) (c : Name) (μ : Ty) : Option (Name × Name) → NCtx
  | none => Δ.ext c (.ch μ)
  | some (cp, cm) => ((Δ.ext c (.ch μ)).ext cp (.snd μ)).ext cm (.rcv μ)

/-- `n` is one of the ends. -/
def IsEndOf : Option (Name × Name) → Name → Prop
  | none, _ => False
  | some (cp, cm), n => n = cp ∨ n = cm

theorem isEndOf_iff {e : Option (Name × Name)} {n : Name} :
    IsEndOf e n ↔ ∃ cp cm, e = some (cp, cm) ∧ (n = cp ∨ n = cm) := by
  cases e with
  | none => simp [IsEndOf]
  | some p =>
    obtain ⟨cp, cm⟩ := p
    constructor
    · intro h; exact ⟨cp, cm, rfl, h⟩
    · rintro ⟨cp', cm', e, h⟩; cases e; exact h

section Chan

variable {P : Program} {Δ : NCtx} {S : State13} {Pis : Ident → PCtx}

/-- The ends of a new channel: fresh, distinct from it and from each other. -/
def EndsFresh (P : Program) (S : State13) (others : Name → Prop) (c : Name) :
    Option (Name × Name) → Prop
  | none => True
  | some (cp, cm) => Unalloc13 P S cp ∧ Unalloc13 P S cm ∧ c ≠ cp ∧ c ≠ cm ∧ cp ≠ cm ∧
      ¬ others cp ∧ ¬ others cm

theorem chanWorld_facts {c : Name} {μ : Ty} {e : Option (Name × Name)} (hc : Δ c = none)
    (he : ∀ cp cm, e = some (cp, cm) → Δ cp = none ∧ Δ cm = none ∧ c ≠ cp ∧ c ≠ cm ∧ cp ≠ cm) :
    Δ.Le (chanWorld Δ c μ e) ∧ chanWorld Δ c μ e c = some (.ch μ) ∧
    (∀ cp cm, e = some (cp, cm) →
      chanWorld Δ c μ e cp = some (.snd μ) ∧ chanWorld Δ c μ e cm = some (.rcv μ)) ∧
    (∀ n, n ≠ c → ¬ IsEndOf e n → chanWorld Δ c μ e n = Δ n) := by
  cases e with
  | none =>
    refine ⟨NCtx.le_ext hc _, NCtx.ext_same _ _ _, fun _ _ e => ?_, fun n hn _ => ?_⟩
    · exact absurd e (by simp)
    · exact NCtx.ext_other _ hn
  | some p =>
    obtain ⟨cp, cm⟩ := p
    obtain ⟨hcp, hcm, h1, h2, h3⟩ := he cp cm rfl
    refine ⟨NCtx.le_ext3 hc hcp hcm _ _ _, ?_, fun cp' cm' e => ?_, fun n hn hne => ?_⟩
    · show (((Δ.ext c (.ch μ)).ext cp (.snd μ)).ext cm (.rcv μ)) c = _
      rw [NCtx.ext_other _ h2, NCtx.ext_other _ h1, NCtx.ext_same]
    · cases e
      show (((Δ.ext c (.ch μ)).ext cp (.snd μ)).ext cm (.rcv μ)) cp = _ ∧
        (((Δ.ext c (.ch μ)).ext cp (.snd μ)).ext cm (.rcv μ)) cm = _
      rw [NCtx.ext_other _ h3, NCtx.ext_same, NCtx.ext_same]
      exact ⟨rfl, rfl⟩
    · have hn1 : n ≠ cp := fun e => hne (Or.inl e)
      have hn2 : n ≠ cm := fun e => hne (Or.inr e)
      show (((Δ.ext c (.ch μ)).ext cp (.snd μ)).ext cm (.rcv μ)) n = _
      rw [NCtx.ext_other _ hn2, NCtx.ext_other _ hn1, NCtx.ext_other _ hn]

/-- (R-NEWC): a new channel with an empty mailbox, with or without ends. -/
theorem WTW13U.new_chan (h : WTW13U P Δ S Pis) {i : Ident} {t₀ : Task} (hi : S.T i = some t₀)
    {c : Name} (hun : Unalloc13 P S c) (hoth : ¬ Others13 S i c) {e : Option (Name × Name)}
    (he : EndsFresh P S (Others13 S i) c e) (μ : Ty) (κ : Nat) {t' : Task}
    (ht' : TaskTyped13 P (chanWorld Δ c μ e)
      (S.withMT (setAt S.M c (some ⟨[], κ, none, e⟩)) (setAt S.T i (some t'))) (Pis i) t') :
    WTW13U P (chanWorld Δ c μ e)
      (S.withMT (setAt S.M c (some ⟨[], κ, none, e⟩)) (setAt S.T i (some t'))) Pis := by
  obtain ⟨hΔc, _, _, _⟩ := h.unalloc hun
  have heF : ∀ cp cm, e = some (cp, cm) → Unalloc13 P S cp ∧ Unalloc13 P S cm ∧ c ≠ cp ∧
      c ≠ cm ∧ cp ≠ cm ∧ ¬ Others13 S i cp ∧ ¬ Others13 S i cm := by
    intro cp cm h'; subst h'; exact he
  have heΔ : ∀ cp cm, e = some (cp, cm) → Δ cp = none ∧ Δ cm = none ∧ c ≠ cp ∧ c ≠ cm ∧
      cp ≠ cm := by
    intro cp cm h'
    obtain ⟨u₁, u₂, d₁, d₂, d₃, _, _⟩ := heF cp cm h'
    exact ⟨(h.unalloc u₁).1, (h.unalloc u₂).1, d₁, d₂, d₃⟩
  obtain ⟨hle, hwc, hwe, hwo⟩ := chanWorld_facts (μ := μ) hΔc heΔ
  -- the names a channel brings: `c` and its ends
  have unalloc_new : ∀ n, (n = c ∨ IsEndOf e n) → Unalloc13 P S n ∧ ¬ Others13 S i n := by
    rintro n (rfl | hn)
    · exact ⟨hun, hoth⟩
    · obtain ⟨cp, cm, h', hn'⟩ := isEndOf_iff.mp hn
      obtain ⟨u₁, u₂, _, _, _, o₁, o₂⟩ := heF cp cm h'
      rcases hn' with rfl | rfl
      · exact ⟨u₁, o₁⟩
      · exact ⟨u₂, o₂⟩
  have hMc : setAt S.M c (some (⟨[], κ, none, e⟩ : MBox)) c = some ⟨[], κ, none, e⟩ :=
    setAt_same _ _ _
  have hMo : ∀ n, n ≠ c → setAt S.M c (some (⟨[], κ, none, e⟩ : MBox)) n = S.M n :=
    fun n hn => setAt_other _ _ hn
  have hMid : ∀ c' mb, S.M c' = some mb → ∃ mb',
      (S.withMT (setAt S.M c (some ⟨[], κ, none, e⟩)) (setAt S.T i (some t'))).M c' = some mb' ∧
        mb'.ends = mb.ends := by
    intro c' mb hc'
    have e' : c' ≠ c := fun e' => by rw [e', hun.2.1] at hc'; cases hc'
    exact ⟨mb, by show setAt _ _ _ c' = _; rw [hMo c' e']; exact hc', rfl⟩
  have hMdom : ∀ n, setAt S.M c (some (⟨[], κ, none, e⟩ : MBox)) n ≠ none ↔
      S.M n ≠ none ∨ n = c := by
    intro n
    by_cases en : n = c
    · subst en; rw [hMc]
      exact ⟨fun _ => Or.inr rfl, fun _ => Option.some_ne_none _⟩
    · rw [hMo n en]; exact ⟨Or.inl, fun h' => h'.elim id (fun e' => absurd e' en)⟩
  have hend : ∀ n, (S.withMT (setAt S.M c (some ⟨[], κ, none, e⟩))
      (setAt S.T i (some t'))).IsEnd n ↔ S.IsEnd n ∨ IsEndOf e n := by
    intro n
    constructor
    · rintro ⟨c', mb, h₁, hn⟩
      have h₁' : setAt S.M c (some (⟨[], κ, none, e⟩ : MBox)) c' = some mb := h₁
      by_cases e' : c' = c
      · subst e'; rw [hMc] at h₁'; cases h₁'
        obtain ⟨cp, cm, h₂, h₃⟩ := hn
        exact Or.inr (isEndOf_iff.mpr ⟨cp, cm, h₂, h₃⟩)
      · rw [hMo c' e'] at h₁'; exact Or.inl ⟨c', mb, h₁', hn⟩
    · rintro (⟨c', mb, h₁, hn⟩ | hn)
      · obtain ⟨mb', h₂, he'⟩ := hMid c' mb h₁
        exact ⟨c', mb', h₂, by unfold MBox.HasEnd at hn ⊢; rw [he']; exact hn⟩
      · obtain ⟨cp, cm, h₂, h₃⟩ := isEndOf_iff.mp hn
        exact ⟨c, _, hMc, cp, cm, h₂, h₃⟩
  have msg_iff : ∀ φ, MsgOwns (S.withMT (setAt S.M c (some ⟨[], κ, none, e⟩))
      (setAt S.T i (some t'))) φ ↔ MsgOwns S φ := by
    intro φ
    constructor
    · rintro ⟨c', mb, m, h₁, hm, hφ⟩
      have h₁' : setAt S.M c (some (⟨[], κ, none, e⟩ : MBox)) c' = some mb := h₁
      by_cases e' : c' = c
      · subst e'; rw [hMc] at h₁'; cases h₁'; cases hm
      · rw [hMo c' e'] at h₁'; exact ⟨c', mb, m, h₁', hm, hφ⟩
    · rintro ⟨c', mb, m, h₁, hm, hφ⟩
      obtain ⟨mb', h₂, _⟩ := hMid c' mb h₁
      have e' : c' ≠ c := fun e' => by rw [e', hun.2.1] at h₁; cases h₁
      have : mb' = mb := by
        have h₂' : setAt S.M c (some (⟨[], κ, none, e⟩ : MBox)) c' = some mb' := h₂
        rw [hMo c' e', h₁] at h₂'; exact (Option.some.inj h₂').symm
      subst this
      exact ⟨c', mb', m, h₂, hm, hφ⟩
  exact
  { finΦ := h.finΦ
    finM := by
      obtain ⟨l, hl⟩ := h.finM
      refine ⟨c :: l, fun n hn => ?_⟩
      rcases (hMdom n).mp hn with h' | h'
      · exact List.mem_cons_of_mem _ (hl n h')
      · exact h' ▸ List.mem_cons_self
    finT := finT_setAt h.finT i _
    finG := h.finG
    dom := fun n => by
      show chanWorld Δ c μ e n ≠ none ↔
        (S.Φ n ≠ none ∨ setAt S.M c (some (⟨[], κ, none, e⟩ : MBox)) n ≠ none ∨ _ ∨ _)
      rw [hMdom, hend]
      by_cases en : n = c ∨ IsEndOf e n
      · have hl : chanWorld Δ c μ e n ≠ none := by
          rcases en with rfl | hn
          · rw [hwc]; exact Option.some_ne_none _
          · obtain ⟨cp, cm, h₂, h₃⟩ := isEndOf_iff.mp hn
            rcases h₃ with rfl | rfl
            · rw [(hwe _ _ h₂).1]; exact Option.some_ne_none _
            · rw [(hwe _ _ h₂).2]; exact Option.some_ne_none _
        refine ⟨fun _ => ?_, fun _ => hl⟩
        rcases en with en | en
        · exact Or.inr (Or.inl (Or.inr en))
        · exact Or.inr (Or.inr (Or.inl (Or.inr en)))
      · have en₁ : n ≠ c := fun h' => en (Or.inl h')
        have en₂ : ¬ IsEndOf e n := fun h' => en (Or.inr h')
        rw [hwo n en₁ en₂, h.dom n]
        constructor
        · rintro (h' | h' | h' | h')
          · exact Or.inl h'
          · exact Or.inr (Or.inl (Or.inl h'))
          · exact Or.inr (Or.inr (Or.inl (Or.inl h')))
          · exact Or.inr (Or.inr (Or.inr h'))
        · rintro (h' | (h' | h') | (h' | h') | h')
          · exact Or.inl h'
          · exact Or.inr (Or.inl h')
          · exact absurd h' en₁
          · exact Or.inr (Or.inr (Or.inl h'))
          · exact absurd h' en₂
          · exact Or.inr (Or.inr (Or.inr h'))
    disj := fun n hn => by
      rcases (hMdom n).mp hn with h' | h'
      · exact h.disj n h'
      · subst h'; exact hun.2.2.2
    agree := fun n σ hn => hle n σ (h.agree n σ hn)
    store := fun n f hn => by
      obtain ⟨τ', h₁, h₂⟩ := h.store n f hn
      exact ⟨τ', hle n _ h₁, fun v e' => (h₂ v e').weaken_names hle⟩
    mbox := fun n mb hn => by
      have hn' : setAt S.M c (some (⟨[], κ, none, e⟩ : MBox)) n = some mb := hn
      by_cases en : n = c
      · subst en; rw [hMc] at hn'; cases hn'
        refine ⟨μ, [], by rw [hwc]; rfl, Nat.zero_le _, fun cp cm h₂ => ?_, fun m hm => by cases hm⟩
        exact hwe cp cm h₂
      · rw [hMo n en] at hn'; exact (h.mbox n mb hn').weaken hle
    grpTop := fun g ge hg => ReachTop.congr' (h.grpTop g ge hg) rfl
    grpCap := fun g ge hg => hle _ _ (h.grpCap g ge hg)
    grpOfTask := fun j t g hT hg => by
      have hT' : setAt S.T i (some t') j = some t := hT
      by_cases e' : j = i
      · subst e'; exact h.grpOfTask j t₀ g hi hg
      · rw [setAt_other _ _ e'] at hT'; exact h.grpOfTask j t g hT' hg
    grpMarked := fun h₀ g₀ ge ge' ha hg hm hh =>
      h.grpMarked h₀ g₀ ge ge' (Anc.congr' ha rfl) hg hm hh
    tasks := fun j t hT => by
      have hT' : setAt S.T i (some t') j = some t := hT
      by_cases e' : j = i
      · subst e'; rw [setAt_same] at hT'; cases hT'; exact ht'
      · rw [setAt_other _ _ e'] at hT'
        refine h.others_weaken hle (fun n hn hn₀ => ?_) hMid e' hT'
        by_cases en : n = c ∨ IsEndOf e n
        · exact (unalloc_new n en).2
        · exact absurd hn₀ (by
            rw [hwo n (fun h' => en (Or.inl h')) (fun h' => en (Or.inr h'))] at hn; exact hn)
    empty := fun j hT w => by
      have hT' : setAt S.T i (some t') j = none := hT
      by_cases e' : j = i
      · subst e'; rw [setAt_same] at hT'; cases hT'
      · rw [setAt_other _ _ e'] at hT'; exact h.empty j hT' w
    pvar := h.pvar
    taskOwn := fun j φ σ hp => by
      obtain ⟨h₁, h₂⟩ := h.taskOwn j φ σ hp
      exact ⟨h₁, hle _ _ h₂⟩
    msgOwn := fun φ hm => h.msgOwn φ ((msg_iff φ).mp hm)
    grpOwn := fun φ hg => h.grpOwn φ (GrpOwns.congr rfl hg)
    owned := fun φ hφ => by
      rcases h.owned φ hφ with h' | h' | h'
      · exact Or.inl h'
      · exact Or.inr (Or.inl ((msg_iff φ).mpr h'))
      · exact Or.inr (Or.inr (GrpOwns.congr rfl h'))
    tt := h.tt
    tm := fun j φ hj hm => h.tm j φ hj ((msg_iff φ).mp hm)
    tg := fun j φ hj hg => h.tg j φ hj (GrpOwns.congr rfl hg)
    mg := fun φ hm hg => h.mg φ ((msg_iff φ).mp hm) (GrpOwns.congr rfl hg)
    mm := by
      intro c₁ c₂ mb₁ mb₂ k₁ k₂ m₁ m₂ φ h₁ hk₁ hφ₁ h₂ hk₂ hφ₂
      have h₁' : setAt S.M c (some (⟨[], κ, none, e⟩ : MBox)) c₁ = some mb₁ := h₁
      have h₂' : setAt S.M c (some (⟨[], κ, none, e⟩ : MBox)) c₂ = some mb₂ := h₂
      by_cases e₁ : c₁ = c
      · subst e₁; rw [hMc] at h₁'; cases h₁'; simp at hk₁
      by_cases e₂ : c₂ = c
      · subst e₂; rw [hMc] at h₂'; cases h₂'; simp at hk₂
      rw [hMo c₁ e₁] at h₁'; rw [hMo c₂ e₂] at h₂'
      exact h.mm c₁ c₂ mb₁ mb₂ k₁ k₂ m₁ m₂ φ h₁' hk₁ hφ₁ h₂' hk₂ hφ₂
    gg := h.gg }

end Chan

end StreamLog

namespace StreamLog

/-- `S` with new tasks and groups. -/
def State13.withTG (S : State13) (T : Tasks) (G : GName → Option GEntry) : State13 :=
  { S with T := T, G := G }

section Group

variable {P : Program} {Δ : NCtx} {S : State13} {Pis : Ident → PCtx}

theorem Anc.mono {S' : State13} (hG : ∀ g ge, S.G g = some ge → S'.G g = some ge) {g h : GName}
    (ha : Anc S g h) : Anc S' g h := by
  induction ha with
  | refl => exact .refl _
  | up hG' hp _ ih => exact .up (hG _ _ hG') hp ih

theorem ReachTop.mono {S' : State13} (hG : ∀ g ge, S.G g = some ge → S'.G g = some ge)
    {g : GName} (ht : ReachTop S g) : ReachTop S' g := by
  induction ht with
  | top hG' hp => exact .top (hG _ _ hG') hp
  | up hG' hp _ ih => exact .up (hG _ _ hG') hp ih

theorem ReachTop.alloc {g : GName} (ht : ReachTop S g) : S.G g ≠ none := by
  cases ht with
  | top hG _ => rw [hG]; exact Option.some_ne_none _
  | up hG _ _ => rw [hG]; exact Option.some_ne_none _

/-- A path that starts at an old group, in a state with more groups, is an old path. -/
theorem Anc.back {S' : State13} (hG : ∀ g ge, S.G g = some ge → S'.G g = some ge) {g h : GName}
    (ha : Anc S' g h) (ht : ReachTop S g) : Anc S g h := by
  induction ha with
  | refl => exact .refl _
  | @up x x' y ge hG' hp _ ih =>
    cases ht with
    | top hS hp' =>
      rw [hG _ _ hS] at hG'; cases hG'; rw [hp'] at hp; cases hp
    | up hS hp' ht' =>
      rw [hG _ _ hS] at hG'; cases hG'; rw [hp'] at hp; cases hp
      exact .up hS hp' (ih ht')

/-- Following parents from an allocated group meets allocated groups only. -/
theorem WTW13U.anc_alloc (h : WTW13U P Δ S Pis) {x y : GName} (ha : Anc S x y)
    (hx : S.G x ≠ none) : S.G y ≠ none := by
  induction ha with
  | refl => exact hx
  | @up x x' y ge hG hp _ ih =>
    cases h.grpTop x ge hG with
    | top hG' hp' => rw [hG] at hG'; cases hG'; rw [hp'] at hp; cases hp
    | up hG' hp' ht =>
      rw [hG] at hG'; cases hG'; rw [hp'] at hp; cases hp
      exact ih ht.alloc

/-- The first half of (R-GROUP): the capability `φ!` moves from task `i` to a new group
`h` below the group of `i`, which is not marked; task `i` becomes `t₁`. -/
theorem WTW13U.grp_new (h : WTW13U P Δ S Pis) {i : Ident} {t₀ : Task} (hi : S.T i = some t₀)
    (hnd : ¬ Doomed S i) {φ : Name} (hp : Pis i (.fut φ) = some outcomeTy) {hg : GName}
    (hG : S.G hg = none) {t₁ : Task} (ht₁ : TaskTyped13 P Δ S ((Pis i).erase (.fut φ)) t₁) :
    WTW13U P Δ (S.withTG (setAt S.T i (some t₁)) (setAt S.G hg (some ⟨S.grp i, φ, none⟩)))
      (updPis Pis i ((Pis i).erase (.fut φ))) := by
  have hpφ : Pis i (.fut φ) ≠ none := by rw [hp]; exact Option.some_ne_none _
  have hsub : ∀ w, (Pis i).erase (.fut φ) w ≠ none → Pis i w ≠ none := fun w hw =>
    PCtx.erase_ne_none hw
  obtain ⟨hpv, htt, htm, htg⟩ := h.sub_owners hsub
  have hGh : setAt S.G hg (some (⟨S.grp i, φ, none⟩ : GEntry)) hg = some ⟨S.grp i, φ, none⟩ :=
    setAt_same _ _ _
  have hGo : ∀ g, g ≠ hg → setAt S.G hg (some (⟨S.grp i, φ, none⟩ : GEntry)) g = S.G g :=
    fun g e => setAt_other _ _ e
  have hmono : ∀ g ge, S.G g = some ge →
      setAt S.G hg (some (⟨S.grp i, φ, none⟩ : GEntry)) g = some ge := by
    intro g ge hg'
    have e : g ≠ hg := fun e => by rw [e, hG] at hg'; cases hg'
    rw [hGo g e]; exact hg'
  -- the state after the step, as a name
  let S₁ : State13 := S.withTG (setAt S.T i (some t₁)) (setAt S.G hg (some ⟨S.grp i, φ, none⟩))
  have hmono₁ : ∀ g ge, S.G g = some ge → S₁.G g = some ge := hmono
  have grp_iff : ∀ φ', GrpOwns S₁ φ' ↔ GrpOwns S φ' ∨ φ' = φ := by
    intro φ'
    constructor
    · rintro ⟨g, ge, h₁, h₂⟩
      have h₁' : setAt S.G hg (some (⟨S.grp i, φ, none⟩ : GEntry)) g = some ge := h₁
      by_cases e : g = hg
      · subst e; rw [hGh] at h₁'; cases h₁'; exact Or.inr h₂.symm
      · rw [hGo g e] at h₁'; exact Or.inl ⟨g, ge, h₁', h₂⟩
    · rintro (⟨g, ge, h₁, h₂⟩ | rfl)
      · exact ⟨g, ge, hmono₁ g ge h₁, h₂⟩
      · exact ⟨hg, _, hGh, rfl⟩
  have hφnot : ¬ GrpOwns S φ := h.tg i φ hpφ
  -- the group of `i` and its ancestors are not marked
  have unmarked : ∀ g g₀ ge₀, S.grp i = some g → Anc S g g₀ → S.G g₀ = some ge₀ →
      ge₀.mark = none := by
    intro g g₀ ge₀ hgi ha hg₀
    cases hm : ge₀.mark with
    | none => rfl
    | some e =>
      exfalso
      have hgG := h.grpOfTask i t₀ g hi hgi
      cases hgS : S.G g with
      | none => exact hgG hgS
      | some ge =>
        have := h.grpMarked g g₀ ge₀ ge ha hg₀ (by rw [hm]; exact Option.some_ne_none _) hgS
        cases hm' : ge.mark with
        | none => exact this hm'
        | some e' => exact hnd ⟨g, ge, e', hgi, hgS, hm'⟩
  have hPi : ∀ j, j ≠ i → updPis Pis i ((Pis i).erase (.fut φ)) j = Pis j :=
    fun j e => updPis_other _ _ e
  exact
  { finΦ := h.finΦ
    finM := h.finM
    finT := finT_setAt h.finT i _
    finG := by
      obtain ⟨l, hl⟩ := h.finG
      refine ⟨hg :: l, fun g hn => ?_⟩
      by_cases e : g = hg
      · exact e ▸ List.mem_cons_self
      · have hn' : setAt S.G hg (some (⟨S.grp i, φ, none⟩ : GEntry)) g ≠ none := hn
        rw [hGo g e] at hn'
        exact List.mem_cons_of_mem _ (hl g hn')
    dom := fun n => by
      have e : S₁.IsEnd n ↔ S.IsEnd n := ⟨IsEnd.congr rfl, IsEnd.congr rfl⟩
      rw [show S₁.Φ = S.Φ from rfl, show S₁.M = S.M from rfl, e]; exact h.dom n
    disj := h.disj
    agree := h.agree
    store := h.store
    mbox := h.mbox
    grpTop := fun g ge hg' => by
      have hg'' : setAt S.G hg (some (⟨S.grp i, φ, none⟩ : GEntry)) g = some ge := hg'
      by_cases e : g = hg
      · subst e; rw [hGh] at hg''; cases hg''
        have hGh₁ : S₁.G g = some ⟨S.grp i, φ, none⟩ := hGh
        by_cases hgi : S.grp i = none
        · exact .top hGh₁ hgi
        · obtain ⟨g', hgi'⟩ := Option.ne_none_iff_exists'.mp hgi
          have hg'G := h.grpOfTask i t₀ g' hi hgi'
          cases hS : S.G g' with
          | none => exact absurd hS hg'G
          | some ge' => exact .up hGh₁ hgi' ((h.grpTop g' ge' hS).mono hmono₁)
      · rw [hGo g e] at hg''; exact (h.grpTop g ge hg'').mono hmono₁
    grpCap := fun g ge hg' => by
      have hg'' : setAt S.G hg (some (⟨S.grp i, φ, none⟩ : GEntry)) g = some ge := hg'
      by_cases e : g = hg
      · subst e; rw [hGh] at hg''; cases hg''; exact (h.taskOwn i φ _ hp).2
      · rw [hGo g e] at hg''; exact h.grpCap g ge hg''
    grpOfTask := fun j t g hT hg' => by
      have hT' : setAt S.T i (some t₁) j = some t := hT
      have hold : S.G g ≠ none := by
        by_cases e : j = i
        · subst e; exact h.grpOfTask j t₀ g hi hg'
        · rw [setAt_other _ _ e] at hT'; exact h.grpOfTask j t g hT' hg'
      cases hS : S.G g with
      | none => exact absurd hS hold
      | some ge => show setAt _ _ _ g ≠ none; rw [hmono g ge hS]; exact Option.some_ne_none _
    grpMarked := fun h₀ g₀ ge ge' ha hg₀ hm hh₀ => by
      have hg₀' : setAt S.G hg (some (⟨S.grp i, φ, none⟩ : GEntry)) g₀ = some ge := hg₀
      have hh₀' : setAt S.G hg (some (⟨S.grp i, φ, none⟩ : GEntry)) h₀ = some ge' := hh₀
      by_cases e₀ : h₀ = hg
      · -- the new group: every ancestor is unmarked
        exfalso
        subst e₀
        rw [hGh] at hh₀'; cases hh₀'
        cases ha with
        | refl => rw [hGh] at hg₀'; cases hg₀'; exact hm rfl
        | @up _ g' _ ge₁ hG₁ hp₁ ha' =>
          have hG₁' : setAt S.G h₀ (some (⟨S.grp i, φ, none⟩ : GEntry)) h₀ = some ge₁ := hG₁
          rw [hGh] at hG₁'; cases hG₁'
          have hp₁ : S.grp i = some g' := hp₁
          have hgG := h.grpOfTask i t₀ g' hi hp₁
          cases hS : S.G g' with
          | none => exact hgG hS
          | some ge₂ =>
            have ha'' : Anc S g' g₀ := ha'.back hmono₁ (h.grpTop g' ge₂ hS)
            have hS₀ : S.G g₀ ≠ none :=
              h.anc_alloc ha'' (by rw [hS]; exact Option.some_ne_none _)
            cases hS₀' : S.G g₀ with
            | none => exact hS₀ hS₀'
            | some ge₃ =>
              have e₃ : ge = ge₃ := by
                have : g₀ ≠ h₀ := fun e => by rw [e, hG] at hS₀'; cases hS₀'
                rw [hGo g₀ this, hS₀'] at hg₀'; exact (Option.some.inj hg₀').symm
              subst e₃
              exact hm (unmarked g' g₀ ge hp₁ ha'' hS₀')
      · rw [hGo h₀ e₀] at hh₀'
        have ha' : Anc S h₀ g₀ := ha.back hmono₁ (h.grpTop h₀ ge' hh₀')
        by_cases e₁ : g₀ = hg
        · -- an old group never has the new one above it
          exfalso
          subst e₁
          exact h.anc_alloc ha' (by rw [hh₀']; exact Option.some_ne_none _) hG
        · rw [hGo g₀ e₁] at hg₀'
          exact h.grpMarked h₀ g₀ ge ge' ha' hg₀' hm hh₀'
    tasks := fun j t hT => by
      have hT' : setAt S.T i (some t₁) j = some t := hT
      by_cases e : j = i
      · subst e; rw [setAt_same] at hT'; cases hT'; rw [updPis_same]
        exact ⟨ht₁.proc, ht₁.coh.mono_ends (fun c mb hc => ⟨mb, hc, rfl⟩), ht₁.inv⟩
      · rw [setAt_other _ _ e] at hT'; rw [hPi j e]
        have ht := h.tasks j t hT'
        exact ⟨ht.proc, ht.coh.mono_ends (fun c mb hc => ⟨mb, hc, rfl⟩), ht.inv⟩
    empty := fun j hT w => by
      have hT' : setAt S.T i (some t₁) j = none := hT
      by_cases e : j = i
      · subst e; rw [setAt_same] at hT'; cases hT'
      · rw [setAt_other _ _ e] at hT'; rw [hPi j e]; exact h.empty j hT' w
    pvar := hpv
    taskOwn := fun j φ' σ hp' => by
      by_cases e : j = i
      · subst e; rw [updPis_same] at hp'
        have hne : Cap.fut φ' ≠ Cap.fut φ := fun e' => by rw [e', PCtx.erase_same] at hp'; cases hp'
        rw [PCtx.erase_other hne] at hp'
        exact h.taskOwn j φ' σ hp'
      · rw [hPi j e] at hp'; exact h.taskOwn j φ' σ hp'
    msgOwn := fun φ' hm => h.msgOwn φ' (MsgOwns.congr rfl hm)
    grpOwn := fun φ' hg' => by
      rcases (grp_iff φ').mp hg' with h' | rfl
      · exact h.grpOwn φ' h'
      · exact (h.taskOwn i φ' _ hp).1
    owned := fun φ' hφ => by
      by_cases e : φ' = φ
      · subst e; exact Or.inr (Or.inr ((grp_iff φ').mpr (Or.inr rfl)))
      rcases h.owned φ' hφ with ⟨j, hj⟩ | h' | h'
      · refine Or.inl ⟨j, ?_⟩
        by_cases ej : j = i
        · subst ej; rw [updPis_same, PCtx.erase_other (fun e' => e (Cap.fut.inj e'))]; exact hj
        · rw [hPi j ej]; exact hj
      · exact Or.inr (Or.inl (MsgOwns.congr rfl h'))
      · exact Or.inr (Or.inr ((grp_iff φ').mpr (Or.inl h')))
    tt := htt
    tm := fun j φ' hj hm => htm j φ' hj (MsgOwns.congr rfl hm)
    tg := fun j φ' hj hg' => by
      rcases (grp_iff φ').mp hg' with h' | rfl
      · exact htg j φ' hj h'
      · by_cases ej : j = i
        · subst ej; rw [updPis_same, PCtx.erase_same] at hj; exact hj rfl
        · rw [hPi j ej] at hj; exact hj (h.tt i j _ (fun e => ej e.symm) hpφ)
    mg := fun φ' hm hg' => by
      rcases (grp_iff φ').mp hg' with h' | rfl
      · exact h.mg φ' (MsgOwns.congr rfl hm) h'
      · exact h.tm i φ' hpφ (MsgOwns.congr rfl hm)
    mm := h.mm
    gg := fun g₁ g₂ ge₁ ge₂ h₁ h₂ e => by
      have h₁' : setAt S.G hg (some (⟨S.grp i, φ, none⟩ : GEntry)) g₁ = some ge₁ := h₁
      have h₂' : setAt S.G hg (some (⟨S.grp i, φ, none⟩ : GEntry)) g₂ = some ge₂ := h₂
      by_cases e₁ : g₁ = hg <;> by_cases e₂ : g₂ = hg
      · exact e₁.trans e₂.symm
      · exfalso; subst e₁; rw [hGh] at h₁'; cases h₁'; rw [hGo g₂ e₂] at h₂'
        exact hφnot ⟨g₂, ge₂, h₂', e.symm⟩
      · exfalso; subst e₂; rw [hGh] at h₂'; cases h₂'; rw [hGo g₁ e₁] at h₁'
        exact hφnot ⟨g₁, ge₁, h₁', e⟩
      · rw [hGo g₁ e₁] at h₁'; rw [hGo g₂ e₂] at h₂'
        exact h.gg g₁ g₂ ge₁ ge₂ h₁' h₂' e }

end Group

end StreamLog
