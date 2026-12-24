/-
StreamLog v0.13.12, §4.1 and §4.2: **`Δ ⊢ S` of v0.13 with closed types** (erratum E1), and
Theorem 1 for it.

§4.1 asks of a well-typed state that every type in its world `Δ`, in the contexts `Γ` and `Π`
of its tasks and in the binders of their processes is closed. `WT13` (`ConfigTyping13`) leaves
that out; `WTC13` is `WT13` with it, as `WTC` is for v0.12 (`Closed`). As there, closedness is a
condition of `Δ ⊢ S` and not a consequence of the others (Lemma 10(b); R30), and it is
preserved:

* `step13_TClosed`: a step keeps closed written types in every process, when the variants of
  R-PROC at closed instances have them (`VariantsClosed`, true for variants `Bσ`). Settling
  changes no process.
* `WTW13U.close`: a state that is well-typed under `Δ`, with closed written types, is well-typed
  under `Δκ`, where `κ` puts `int` for every parameter. New against v0.12: the message types of
  mailboxes and their ends, and the capabilities of messages and of groups.
* `initial_wtc_13`, `theorem1_closed_13`, `theorem1_closed_13_star`, `initial_reach_wtc_13`: the
  initial state is well-typed in this sense and every step preserves it; `lemma10b_13` is the
  form of Lemma 10(b).
-/
import StreamLog.Closed
import StreamLog.Preservation13

namespace StreamLog

/-- The processes of all tasks have closed written types. -/
def State13.TClosed (S : State13) : Prop := ∀ i t, S.T i = some t → t.proc.TClosed

/-- **`Δ ⊢ S` of §4.1, whole**: `WT13`, every type in `Δ` closed, and every task typed with closed
types (`TaskClosed`: closed written types, a closed `Πᵢ`, and a closed all-`ᵘ` `Γ`). -/
def WTC13 (P : Program) (Δ : NCtx) (S : State13) : Prop :=
  ∃ Pis : Ident → PCtx, WTW13 P Δ S Pis ∧ Δ.Closed ∧
    ∀ i t, S.T i = some t → TaskClosed P Δ (Pis i) t

theorem WTC13.wt {P : Program} {Δ : NCtx} {S : State13} (h : WTC13 P Δ S) : WT13 P Δ S :=
  let ⟨Pis, hw, _, _⟩ := h
  ⟨Pis, hw⟩

theorem WTC13.closed {P : Program} {Δ : NCtx} {S : State13} (h : WTC13 P Δ S) : Δ.Closed :=
  let ⟨_, _, hΔ, _⟩ := h
  hΔ

theorem WTC13.tclosed {P : Program} {Δ : NCtx} {S : State13} (h : WTC13 P Δ S) : S.TClosed :=
  let ⟨_, _, _, ht⟩ := h
  fun i t hi => (ht i t hi).1

/-! ### Closed written types are kept by the transitions of v0.13 -/

theorem Proc.TClosed.sendView {Q₀ Q : Proc} {k t : Term} {ws : List Cap}
    (hv : Q₀.sendView = some (k, t, ws, Q)) (h : Q₀.TClosed) : Q.TClosed := by
  unfold Proc.sendView at hv
  split at hv
  · cases hv; exact h.2
  · cases hv; exact h.2
  · cases hv

theorem Proc.TClosed.recvView {Q₀ Q : Proc} {k : Term} {x : Var} {ys : List Var}
    (hv : Q₀.recvView = some (k, x, ys, Q)) (h : Q₀.TClosed) : Q.TClosed := by
  unfold Proc.recvView at hv
  split at hv
  · cases hv; exact h.2
  · cases hv; exact h
  · cases hv

theorem recvCont_TClosed {x : Var} {ys : List Var} {m : Msg} {Q : Proc} (h : Q.TClosed) :
    (recvCont x ys m Q).TClosed := (h.subst _).csubst _

theorem lstep13_TClosed {P : Program} (hV : VariantsClosed P) {S : State13} {o : Name → Prop}
    {t : Task} {ℓ : Label13} {Φ' : FStore} {M' : Name → Option MBox} {t' : Task}
    (hl : LStep13 P S o t ℓ Φ' M' t') (h : t.proc.TClosed) : t'.proc.TClosed := by
  cases hl with
  | newc => exact h.2
  | newce => exact h.2
  | newf => exact h.2
  | ex => exact h.2.subst _
  | unify => exact h.2.subst _
  | send hv => exact h.sendView hv
  | sendBlk => exact h
  | out hv => exact h.sendView hv
  | recv hv => exact recvCont_TClosed (h.recvView hv)
  | recvEmpty => exact h
  | inp hv => exact (h.recvView hv).subst _
  | onRecv => exact recvCont_TClosed h.1
  | onEmpty => exact h
  | onEnd => exact h.2
  | onIn => exact h.1.subst _
  | bind => exact h.2
  | waitReady => exact h.2.subst _
  | waitSusp => exact h
  | wakeF => exact h
  | wakeC => exact h
  | wakeB => exact h
  | proc hv => exact expand_TClosed (hV _ _ _ hv h.1) h.2
  | query => exact h
  | search => exact h
  | onceYes => exact h.2.subst _
  | ifYes => exact h.2.1.subst _
  | ifNo => exact h.2.2
  | allAns => exact h
  | allDone => exact h.2.subst _
  | bulkAll => exact h.2.subst _

theorem rule13_TClosed {P : Program} (hV : VariantsClosed P) {S : State13} {ℓ : Label13}
    {i : Ident} {S' : State13} (hs : Rule13 P S ℓ i S') (h : S.TClosed) : S'.TClosed := by
  cases hs with
  | «local» hi _ hl =>
    exact setAt_TClosed h (fun t' e => by cases e; exact lstep13_TClosed hV hl (h _ _ hi))
  | done _ _ => exact setAt_TClosed h (fun _ e => by cases e)
  | par hi _ _ _ _ =>
    have hp := h _ _ hi
    refine setAt_TClosed (setAt_TClosed (setAt_TClosed h (fun _ e => by cases e)) ?_) ?_
    · intro t e; cases e; exact hp.1
    · intro t e; cases e; exact hp.2
  | spawn hi _ _ =>
    have hp := h _ _ hi
    refine setAt_TClosed (setAt_TClosed h ?_) ?_
    · intro t e; cases e; exact hp.2
    · intro t e; cases e; exact ⟨hp.1, trivial⟩
  | group hi _ _ _ =>
    have hp := h _ _ hi
    refine setAt_TClosed (setAt_TClosed h ?_) ?_
    · intro t e; cases e; exact hp.2
    · intro t e; cases e; exact ⟨hp.1, trivial⟩
  | error _ _ _ _ => exact setAt_TClosed h (fun _ e => by cases e)
  | caught _ _ _ _ => exact setAt_TClosed h (fun _ e => by cases e)
  | wakeDoomed hi _ _ =>
    have hp := h _ _ hi
    exact setAt_TClosed h (fun t' e => by cases e; exact hp)
  | kill _ _ _ => exact setAt_TClosed h (fun _ e => by cases e)

/-- Closed written types are kept by every step: settling changes no process. -/
theorem step13_TClosed {P : Program} (hV : VariantsClosed P) {S : State13} {ℓ : Label13}
    {i : Ident} {S' : State13} (hs : TStep13 P S ℓ i S') (h : S.TClosed) : S'.TClosed := by
  obtain ⟨S'', hr, rfl⟩ := hs
  exact fun j t hj => rule13_TClosed hV hr h j t hj

/-! ### Retyping a state with closed types -/

theorem mem_zip_map_isubst {φ : Name} {σ : Ty} {κ : Inst} : ∀ {l : List Name} {σs : List Ty},
    (φ, σ) ∈ l.zip (σs.map (Ty.isubst κ)) → ∃ σ₀, (φ, σ₀) ∈ l.zip σs ∧ σ = σ₀.isubst κ
  | [], _, h => by simp at h
  | _ :: _, [], h => by simp at h
  | φ' :: l, σ' :: σs, h => by
    rw [List.map_cons, List.zip_cons_cons, List.mem_cons] at h
    rcases h with e | h
    · cases e; exact ⟨σ', List.mem_cons_self, rfl⟩
    · obtain ⟨σ₀, h₀, e⟩ := mem_zip_map_isubst h
      exact ⟨σ₀, List.mem_cons_of_mem _ h₀, e⟩

theorem MBoxTyped.close {P : Program} (hD : P.D.DataWF) {Δ : NCtx} {c : Name} {mb : MBox}
    (h : MBoxTyped P Δ c mb) : MBoxTyped P (Δ.tsubst κint) c mb := by
  obtain ⟨τ, σs, hc, hl, he, hm⟩ := h
  refine ⟨τ.isubst κint, σs.map (Ty.isubst κint), ?_, hl, fun cp cm e => ?_, fun m hmq => ?_⟩
  · rw [← Ty.msgOf_isubst]; exact NCtx.tsubst_some hc
  · rw [← Ty.msgOf_isubst]
    exact ⟨NCtx.tsubst_some (he cp cm e).1, NCtx.tsubst_some (he cp cm e).2⟩
  · obtain ⟨hv, hnd, hlen, hcaps⟩ := hm m hmq
    refine ⟨?_, hnd, by rw [hlen, List.length_map], fun φ σ hz => ?_⟩
    · have := hv.inst hD (κint_ok P.D)
      rwa [Ctx.tsubst_empty] at this
    · obtain ⟨σ₀, h₀, rfl⟩ := mem_zip_map_isubst hz
      exact NCtx.tsubst_some (hcaps φ σ₀ h₀)

/-- **Lemma 10(b), states of v0.13.** A well-typed state whose tasks have closed written types is
well-typed under the world `Δκ`, whose types are closed. Stated before settling. -/
theorem WTW13U.close {P : Program} (hD : P.D.DataWF) (hE : P.D.ExtClosed) {Δ : NCtx}
    {S : State13} {Pis : Ident → PCtx} (h : WTW13U P Δ S Pis) (hS : S.TClosed) :
    WTW13U P (Δ.tsubst κint) S (fun i => (Pis i).tsubst κint) := by
  have hback : ∀ {i w}, (Pis i).tsubst κint w ≠ none → Pis i w ≠ none :=
    fun hn e => hn (PCtx.tsubst_none e)
  exact
  { finΦ := h.finΦ
    finM := h.finM
    finT := h.finT
    finG := h.finG
    dom := by
      intro n
      rw [← h.dom n]
      unfold NCtx.tsubst
      cases Δ n <;> simp
    disj := h.disj
    agree := by
      intro n σ hn
      rw [NCtx.tsubst_some (h.agree n σ hn), (hE n σ hn).isubst_eq]
    store := by
      intro φ f hφ
      obtain ⟨τ, hτ, hv⟩ := h.store φ f hφ
      refine ⟨τ.isubst κint, NCtx.tsubst_some hτ, fun v hf => ?_⟩
      have := (hv v hf).inst hD (κint_ok P.D)
      rwa [Ctx.tsubst_empty] at this
    mbox := fun c mb hc => (h.mbox c mb hc).close hD
    grpTop := h.grpTop
    grpCap := fun g ge hg => NCtx.tsubst_some (h.grpCap g ge hg)
    grpOfTask := h.grpOfTask
    grpMarked := h.grpMarked
    tasks := by
      intro i t hi
      have ht := h.tasks i t hi
      refine ⟨?_, ht.coh, ht.inv⟩
      obtain ⟨Γ, hU, hP⟩ := ht.proc
      refine ⟨Γ.tsubst κint, hU.tsubst, ?_⟩
      have := hP.inst hD (κint_ok P.D) κint_noMsg
      rwa [Proc.TClosed.tsubst_eq κint (hS i t hi)] at this
    empty := fun i hi w => PCtx.tsubst_none (h.empty i hi w)
    pvar := fun i y => PCtx.tsubst_none (h.pvar i y)
    taskOwn := by
      intro i φ τ hw
      unfold PCtx.tsubst at hw
      cases hpw : Pis i (.fut φ) with
      | none => rw [hpw] at hw; cases hw
      | some τ₀ =>
        rw [hpw] at hw
        cases hw
        exact ⟨(h.taskOwn i φ τ₀ hpw).1, NCtx.tsubst_some (h.taskOwn i φ τ₀ hpw).2⟩
    msgOwn := h.msgOwn
    grpOwn := h.grpOwn
    owned := by
      intro φ hφ
      rcases h.owned φ hφ with ⟨i, hi⟩ | ho
      · refine Or.inl ⟨i, ?_⟩
        cases hpw : Pis i (.fut φ) with
        | none => exact absurd hpw hi
        | some τ₀ => rw [PCtx.tsubst_some hpw]; exact Option.some_ne_none _
      · exact Or.inr ho
    tt := fun i j w hij hw => PCtx.tsubst_none (h.tt i j w hij (hback hw))
    tm := fun i φ hw => h.tm i φ (hback hw)
    tg := fun i φ hw => h.tg i φ (hback hw)
    mg := h.mg
    mm := h.mm
    gg := h.gg }

/-- A well-typed state whose tasks have closed written types is well-typed with closed types
under `Δκ`. -/
theorem WT13.closeC {P : Program} (hD : P.D.DataWF) (hE : P.D.ExtClosed) {Δ : NCtx}
    {S : State13} (h : WT13 P Δ S) (hS : S.TClosed) : WTC13 P (Δ.tsubst κint) S := by
  obtain ⟨Pis, hw⟩ := h
  refine ⟨_, ⟨hw.toWTW13U.close hD hE hS, hw.toSettled⟩, NCtx.tsubst_closed κint_closed Δ,
    fun i t hi => ?_⟩
  refine ⟨hS i t hi, PCtx.tsubst_closed κint_closed (Pis i), ?_⟩
  obtain ⟨Γ, hU, hP⟩ := (hw.tasks i t hi).proc
  refine ⟨Γ.tsubst κint, hU.tsubst, Ctx.tsubst_closed κint_closed Γ, ?_⟩
  have := hP.inst hD (κint_ok P.D) κint_noMsg
  rwa [Proc.TClosed.tsubst_eq κint (hS i t hi)] at this

/-- `WT13` under a world of closed types, with closed written types in the tasks, is `WTC13`. -/
theorem WT13.toC {P : Program} (hD : P.D.DataWF) (hE : P.D.ExtClosed) {Δ : NCtx} {S : State13}
    (h : WT13 P Δ S) (hΔ : Δ.Closed) (hS : S.TClosed) : WTC13 P Δ S := by
  have := h.closeC hD hE hS
  rwa [hΔ.tsubst_eq] at this

/-! ### Theorem 1 with closed types -/

/-- A step from a state that is well-typed before settling, with closed types in its world and
in its processes, ends in a state that is well-typed with closed types (and settled). -/
theorem tstep13_wtc {P : Program} (hP : P.Ok) (hout : P.OutcomesTyped) (hD : P.D.DataWF)
    (hE : P.D.ExtClosed) (hV : VariantsClosed P) {Δ : NCtx} {S : State13} {Pis : Ident → PCtx}
    (h : WTW13U P Δ S Pis) (hΔ : Δ.Closed) (hS : S.TClosed) {ℓ : Label13} {i : Ident}
    {S' : State13} (hs : TStep13 P S ℓ i S') : ∃ Δ', Δ.Le Δ' ∧ WTC13 P Δ' S' := by
  obtain ⟨Δ₁, hle, hwt₁⟩ := tstep13_wt hP hout h hs
  refine ⟨Δ₁.tsubst κint, fun n σ hn => ?_, hwt₁.closeC hD hE (step13_TClosed hV hs hS)⟩
  rw [NCtx.tsubst_some (hle n σ hn), (hΔ n σ hn).isubst_eq]

/-- **Theorem 1 (subject reduction) for `Δ ⊢ S` of §4.1 as v0.13.12 has it**, closed types
included: if `Δ ⊢ S` and `S —ℓ→ S'`, then `Δ' ⊢ S'` for some `Δ' ⊇ Δ`. Hypotheses: `P.Ok` and
`P.OutcomesTyped` (as `theorem1_13`), `DataWF` and `ExtClosed` (§1.9), and `VariantsClosed`. -/
theorem theorem1_closed_13 {P : Program} (hP : P.Ok) (hout : P.OutcomesTyped) (hD : P.D.DataWF)
    (hE : P.D.ExtClosed) (hV : VariantsClosed P) {Δ : NCtx} {S : State13} (h : WTC13 P Δ S)
    {ℓ : Label13} {i : Ident} {S' : State13} (hs : TStep13 P S ℓ i S') :
    ∃ Δ', Δ.Le Δ' ∧ WTC13 P Δ' S' := by
  obtain ⟨Pis, hw⟩ := h.wt
  exact tstep13_wtc hP hout hD hE hV hw.toWTW13U h.closed h.tclosed hs

/-- Theorem 1 with closed types along a sequence of steps. -/
theorem theorem1_closed_13_star {P : Program} (hP : P.Ok) (hout : P.OutcomesTyped)
    (hD : P.D.DataWF) (hE : P.D.ExtClosed) (hV : VariantsClosed P) {Δ : NCtx} {S S' : State13}
    (h : WTC13 P Δ S) (hs : Star (fun A B => ∃ ℓ i, TStep13 P A ℓ i B) S S') :
    ∃ Δ', Δ.Le Δ' ∧ WTC13 P Δ' S' := by
  induction hs with
  | refl => exact ⟨Δ, NCtx.Le.refl Δ, h⟩
  | tail _ hst ih =>
    obtain ⟨Δ₁, hle₁, h₁⟩ := ih
    obtain ⟨ℓ, i, hst'⟩ := hst
    obtain ⟨Δ₂, hle₂, h₂⟩ := theorem1_closed_13 hP hout hD hE hV h₁ hst'
    exact ⟨Δ₂, fun n σ hn => hle₂ n σ (hle₁ n σ hn), h₂⟩

/-- **Lemma 10(b), v0.13.** Every state reachable from a state that is typed under a world of
closed types and whose tasks have closed written types is typed under a world of closed types
that extends the first one, and its tasks have closed written types. -/
theorem lemma10b_13 {P : Program} (hP : P.Ok) (hout : P.OutcomesTyped) (hD : P.D.DataWF)
    (hE : P.D.ExtClosed) (hV : VariantsClosed P) {Δ : NCtx} {S S' : State13} (hΔ : Δ.Closed)
    (hwt : WT13 P Δ S) (hS : S.TClosed)
    (hs : Star (fun A B => ∃ ℓ i, TStep13 P A ℓ i B) S S') :
    ∃ Δ', Δ.Le Δ' ∧ Δ'.Closed ∧ WT13 P Δ' S' ∧ S'.TClosed := by
  obtain ⟨Δ', hle, h'⟩ := theorem1_closed_13_star hP hout hD hE hV (hwt.toC hD hE hΔ hS) hs
  exact ⟨Δ', hle, h'.closed, h'.wt, h'.tclosed⟩

/-! ### The initial state -/

theorem initial_TClosed_13 {P₀ : Proc} (h : P₀.TClosed) (i₀ : Ident) :
    (State13.initial P₀ i₀).TClosed :=
  setAt_TClosed (fun _ _ e => by cases e) (fun t e => by cases e; exact h)

/-- `Δ₀ ⊢ ⟨∅, ∅, {⟨P₀, run⟩}⟩` with closed types, for a main process that is typed under `Δ₀`
and whose written types are closed (§1.9: the types written in `P₀` are closed). -/
theorem initial_wtc_13 {P : Program} (hD : P.D.DataWF) (hE : P.D.ExtClosed) {P₀ : Proc}
    (hmain : Typed P.D VSet.empty Ctx.empty P.D.ext PCtx.empty P₀) (h₀ : P₀.TClosed)
    (i₀ : Ident) : WTC13 P P.D.ext (State13.initial P₀ i₀) :=
  (initial_wt_13 hmain i₀).toC hD hE (ExtClosed.closed hE) (initial_TClosed_13 h₀ i₀)

/-- Every state that an execution of a well-typed program reaches is well-typed with closed
types. -/
theorem initial_reach_wtc_13 {P : Program} (hP : P.Ok) (hout : P.OutcomesTyped)
    (hD : P.D.DataWF) (hE : P.D.ExtClosed) (hV : VariantsClosed P) {P₀ : Proc}
    (hmain : Typed P.D VSet.empty Ctx.empty P.D.ext PCtx.empty P₀) (h₀ : P₀.TClosed)
    (i₀ : Ident) {S : State13}
    (hs : Star (fun A B => ∃ ℓ i, TStep13 P A ℓ i B) (State13.initial P₀ i₀) S) :
    ∃ Δ', P.D.ext.Le Δ' ∧ WTC13 P Δ' S :=
  theorem1_closed_13_star hP hout hD hE hV (initial_wtc_13 hD hE hmain h₀ i₀) hs

end StreamLog
