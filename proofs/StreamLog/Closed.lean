/-
StreamLog v0.10, §4.2: **Lemma 10(b), closed states.**

"If a call is typed under a context of closed types, it is typed at a closed
instance, and the clause variant taken by R-PROC or S-CALL at that instance
contains closed types only. Hence every state reachable from the initial
state can be typed with closed types throughout."

In the mechanization the instance of a call is recorded at the call (`Ref`).
A process has *closed written types* (`Proc.TClosed`) if every type written in
a binder and every instance recorded at a call is closed. The statements:

* `Typed.close`: a process typed under contexts of closed types is typed,
  under the same contexts, with every call at a closed instance: `Pκ`, where
  `κ` puts `int` for every parameter (`κint`); `Pκ` has closed written types.
  This is the first sentence of (b) for all calls of a process at once, and
  for the main process `P₀` (typed under `Γ = ∅`, `Δ₀`, `Π = ∅`).
* `Proc.tsubst_TClosed`: a variant at a closed instance, `Bσ` with `σ`
  closed, has closed written types (the second part of the first sentence).
* `step_TClosed`: closed written types are kept by every transition, given
  that the procedure variants at closed instances have them
  (`VariantsClosed`, which holds for variants of the form `Bσ` by the
  previous item).
* `WT.close`: a well-typed state whose tasks have closed written types is
  well-typed under a world of closed types (`Δκ`).
* `lemma10b`: hence every state reachable from a state typed under a world
  of closed types, whose tasks have closed written types, is typed under a
  world of closed types that extends the first one. With `initial_wt` and
  `Typed.close` this covers the initial state of §4.1.

The search stacks of a task are not covered by `Proc.TClosed`: the typing of
states (`TaskTyped`, `SearchInv`) does not type the branches under `Δ`, so the
closedness of `Δ` does not depend on them.
-/
import StreamLog.Instantiate
import StreamLog.Preservation

namespace StreamLog

/-! ### Closed written types -/

def Ref.TClosed (r : Ref) : Prop := r.inst.Closed

def PredSym.TClosed : PredSym → Prop
  | .builtin _ => True
  | .user p => p.TClosed

def Action.TClosed : Action → Prop
  | .call q _ => q.TClosed
  | .spawn q _ => q.TClosed
  | .once p _ => p.TClosed
  | .all _ _ _ p _ => p.TClosed
  | _ => True

/-- Every type written in a binder and every instance recorded at a call is
closed. -/
def Proc.TClosed : Proc → Prop
  | .nil => True
  | .act a P => a.TClosed ∧ P.TClosed
  | .ite p _ P Q => p.TClosed ∧ P.TClosed ∧ Q.TClosed
  | .par P Q => P.TClosed ∧ Q.TClosed
  | .newc _ τ _ P => τ.Closed ∧ P.TClosed
  | .newf _ τ P => τ.Closed ∧ P.TClosed
  | .ex _ τ P => τ.Closed ∧ P.TClosed

/-- The processes of all tasks have closed written types. -/
def State.TClosed (S : State) : Prop := ∀ i t, S.T i = some t → t.proc.TClosed

/-- A context of closed types. -/
def Ctx.Closed (Γ : Ctx) : Prop := ∀ x τ m, Γ x = some (τ, m) → τ.Closed
def NCtx.Closed (Δ : NCtx) : Prop := ∀ n τ, Δ n = some τ → τ.Closed
def PCtx.Closed (Pi : PCtx) : Prop := ∀ w τ, Pi w = some τ → τ.Closed

/-- The procedure variants at closed instances have closed written types. -/
def VariantsClosed (P : Program) : Prop :=
  ∀ q ys B, P.procVariant q ys B → q.TClosed → B.TClosed

/-- The closing substitution: `int` for every parameter. -/
def κint : Inst := fun _ => .base .int

theorem κint_ok (D : Decls) : InstSubst D κint := fun _ _ => Ty.NameFree.base D .int

theorem κint_closed : κint.Closed := fun _ => rfl

/-! ### Instances at closed instance substitutions -/

theorem Inst.Closed.comp {σ : Inst} (h : σ.Closed) (σ' : Inst) : (σ'.comp σ).Closed :=
  fun π => Ty.isubst_closed h (σ' π)

theorem Ref.tsubst_TClosed {σ : Inst} (h : σ.Closed) (r : Ref) : (r.tsubst σ).TClosed :=
  h.comp r.inst

theorem PredSym.tsubst_TClosed {σ : Inst} (h : σ.Closed) : ∀ p : PredSym, (p.tsubst σ).TClosed
  | .builtin _ => trivial
  | .user r => Ref.tsubst_TClosed h r

theorem Action.tsubst_TClosed {σ : Inst} (h : σ.Closed) : ∀ a : Action, (a.tsubst σ).TClosed
  | .send _ _ => trivial
  | .recv _ _ => trivial
  | .unify _ _ => trivial
  | .bind _ _ => trivial
  | .wait _ _ => trivial
  | .call q _ => Ref.tsubst_TClosed h q
  | .spawn q _ => Ref.tsubst_TClosed h q
  | .once p _ => PredSym.tsubst_TClosed h p
  | .all _ _ _ p _ => PredSym.tsubst_TClosed h p

/-- **Lemma 10(b), the variant.** A process at a closed instance has closed
written types. -/
theorem Proc.tsubst_TClosed {σ : Inst} (h : σ.Closed) : ∀ P : Proc, (P.tsubst σ).TClosed
  | .nil => trivial
  | .act a P => ⟨Action.tsubst_TClosed h a, Proc.tsubst_TClosed h P⟩
  | .ite p _ P Q => ⟨PredSym.tsubst_TClosed h p, Proc.tsubst_TClosed h P, Proc.tsubst_TClosed h Q⟩
  | .par P Q => ⟨Proc.tsubst_TClosed h P, Proc.tsubst_TClosed h Q⟩
  | .newc _ τ _ P => ⟨Ty.isubst_closed h τ, Proc.tsubst_TClosed h P⟩
  | .newf _ τ P => ⟨Ty.isubst_closed h τ, Proc.tsubst_TClosed h P⟩
  | .ex _ τ P => ⟨Ty.isubst_closed h τ, Proc.tsubst_TClosed h P⟩

/-! ### Closed written types are left alone by instance substitutions -/

theorem Ref.TClosed.tsubst_eq {r : Ref} (h : r.TClosed) (σ : Inst) : r.tsubst σ = r := by
  obtain ⟨s, ρ⟩ := r
  simp only [Ref.tsubst, Ref.mk.injEq, true_and]
  funext π
  exact (h π).isubst_eq σ

theorem PredSym.TClosed.tsubst_eq {p : PredSym} (h : p.TClosed) (σ : Inst) : p.tsubst σ = p := by
  cases p with
  | builtin _ => rfl
  | user r => exact congrArg PredSym.user (Ref.TClosed.tsubst_eq h σ)

theorem Action.TClosed.tsubst_eq {a : Action} (h : a.TClosed) (σ : Inst) : a.tsubst σ = a := by
  cases a with
  | call q _ => exact congrArg (Action.call · _) (Ref.TClosed.tsubst_eq h σ)
  | spawn q _ => exact congrArg (Action.spawn · _) (Ref.TClosed.tsubst_eq h σ)
  | once p _ => exact congrArg (Action.once · _) (PredSym.TClosed.tsubst_eq h σ)
  | all kd d t p ū =>
    exact congrArg (fun p' => Action.all kd d t p' ū) (PredSym.TClosed.tsubst_eq h σ)
  | send => rfl
  | recv => rfl
  | unify => rfl
  | bind => rfl
  | wait => rfl

theorem Proc.TClosed.tsubst_eq (σ : Inst) : ∀ {P : Proc}, P.TClosed → P.tsubst σ = P
  | .nil, _ => rfl
  | .act a P, ⟨ha, hP⟩ => by
    show Proc.act (a.tsubst σ) (P.tsubst σ) = _
    rw [ha.tsubst_eq σ, Proc.TClosed.tsubst_eq σ hP]
  | .ite p ū P Q, ⟨hp, hP, hQ⟩ => by
    show Proc.ite (p.tsubst σ) ū (P.tsubst σ) (Q.tsubst σ) = _
    rw [hp.tsubst_eq σ, Proc.TClosed.tsubst_eq σ hP, Proc.TClosed.tsubst_eq σ hQ]
  | .par P Q, ⟨hP, hQ⟩ => by
    show Proc.par (P.tsubst σ) (Q.tsubst σ) = _
    rw [Proc.TClosed.tsubst_eq σ hP, Proc.TClosed.tsubst_eq σ hQ]
  | .newc c τ κ P, ⟨hτ, hP⟩ => by
    show Proc.newc c (τ.isubst σ) κ (P.tsubst σ) = _
    rw [hτ.isubst_eq σ, Proc.TClosed.tsubst_eq σ hP]
  | .newf φ τ P, ⟨hτ, hP⟩ => by
    show Proc.newf φ (τ.isubst σ) (P.tsubst σ) = _
    rw [hτ.isubst_eq σ, Proc.TClosed.tsubst_eq σ hP]
  | .ex x τ P, ⟨hτ, hP⟩ => by
    show Proc.ex x (τ.isubst σ) (P.tsubst σ) = _
    rw [hτ.isubst_eq σ, Proc.TClosed.tsubst_eq σ hP]

theorem Ctx.tsubst_of_closed {Γ : Ctx} (h : Γ.Closed) (σ : Inst) : Γ.tsubst σ = Γ := by
  funext x
  unfold Ctx.tsubst
  cases hx : Γ x with
  | none => rfl
  | some p =>
    obtain ⟨τ, m⟩ := p
    simp [(h x τ m hx).isubst_eq σ]

theorem PCtx.tsubst_of_closed {Pi : PCtx} (h : Pi.Closed) (σ : Inst) : Pi.tsubst σ = Pi := by
  funext w
  unfold PCtx.tsubst
  cases hw : Pi w with
  | none => rfl
  | some τ => simp [(h w τ hw).isubst_eq σ]

theorem NCtx.Closed.tsubst_eq {Δ : NCtx} (h : Δ.Closed) (σ : Inst) : Δ.tsubst σ = Δ :=
  NCtx.tsubst_of_closed h

theorem NCtx.tsubst_closed {σ : Inst} (hσ : σ.Closed) (Δ : NCtx) : (Δ.tsubst σ).Closed := by
  intro n τ h
  unfold NCtx.tsubst at h
  cases hn : Δ n with
  | none => rw [hn] at h; cases h
  | some τ₀ =>
    rw [hn] at h
    cases h
    exact Ty.isubst_closed hσ τ₀

/-! ### Lemma 10(b): calls at closed instances -/

/-- **Lemma 10(b), first part.** A process typed under contexts of closed
types is typed under the same contexts with every call at a closed instance,
and then has closed written types. -/
theorem Typed.close {D : Decls} (hD : D.DataWF) {O : VSet} {Γ : Ctx} {Δ : NCtx} {Pi : PCtx}
    {P : Proc} (hΓ : Γ.Closed) (hΔ : Δ.Closed) (hPi : Pi.Closed) (h : Typed D O Γ Δ Pi P) :
    Typed D O Γ Δ Pi (P.tsubst κint) ∧ (P.tsubst κint).TClosed := by
  refine ⟨?_, Proc.tsubst_TClosed κint_closed P⟩
  have := h.inst hD (κint_ok D)
  rwa [Ctx.tsubst_of_closed hΓ, hΔ.tsubst_eq, PCtx.tsubst_of_closed hPi] at this

/-- The same for a query: a query typed under contexts of closed types is
typed at a closed instance. -/
theorem Query.close {D : Decls} (hD : D.DataWF) {Δ : NCtx} {Γ Γ₁ : Ctx} {p : PredSym}
    {ū : List Term} (hΓ : Γ.Closed) (hΔ : Δ.Closed) (h : Query D Δ Γ p ū Γ₁) :
    Query D Δ Γ (p.tsubst κint) ū Γ₁ ∧ (p.tsubst κint).TClosed := by
  refine ⟨?_, PredSym.tsubst_TClosed κint_closed p⟩
  have hΓ₁ : Γ₁.Closed := by
    obtain ⟨_, _, _, rfl⟩ := h
    intro x τ m hx
    unfold Ctx.mark at hx
    cases hy : Γ x with
    | none => rw [hy] at hx; cases hx
    | some p =>
      obtain ⟨τ₀, m₀⟩ := p
      rw [hy] at hx
      cases hx
      exact hΓ x _ _ hy
  have := h.inst hD (κint_ok D)
  rwa [Ctx.tsubst_of_closed hΓ, hΔ.tsubst_eq, Ctx.tsubst_of_closed hΓ₁] at this

/-! ### Closed written types are kept by the transitions -/

theorem Action.TClosed.subst {a : Action} (h : a.TClosed) (θ : Subst) : (a.subst θ).TClosed := by
  cases a <;> exact h

theorem Proc.TClosed.subst : ∀ {P : Proc}, P.TClosed → ∀ θ : Subst, (P.subst θ).TClosed
  | .nil, _, _ => trivial
  | .act _ P, ⟨ha, hP⟩, θ => ⟨ha.subst θ, Proc.TClosed.subst (P := P) hP _⟩
  | .ite _ _ P Q, ⟨hp, hP, hQ⟩, θ =>
    ⟨hp, Proc.TClosed.subst (P := P) hP θ, Proc.TClosed.subst (P := Q) hQ θ⟩
  | .par P Q, ⟨hP, hQ⟩, θ => ⟨Proc.TClosed.subst (P := P) hP θ, Proc.TClosed.subst (P := Q) hQ θ⟩
  | .newc _ _ _ P, ⟨hτ, hP⟩, θ => ⟨hτ, Proc.TClosed.subst (P := P) hP θ⟩
  | .newf _ _ P, ⟨hτ, hP⟩, θ => ⟨hτ, Proc.TClosed.subst (P := P) hP θ⟩
  | .ex _ _ P, ⟨hτ, hP⟩, _ => ⟨hτ, Proc.TClosed.subst (P := P) hP _⟩

theorem Action.TClosed.csubst {a : Action} (h : a.TClosed) (ρ : CapSubst) :
    (a.csubst ρ).TClosed := by
  cases a <;> exact h

theorem Proc.TClosed.csubst : ∀ {P : Proc}, P.TClosed → ∀ ρ : CapSubst, (P.csubst ρ).TClosed
  | .nil, _, _ => trivial
  | .act _ P, ⟨ha, hP⟩, ρ => ⟨ha.csubst ρ, Proc.TClosed.csubst (P := P) hP ρ⟩
  | .ite _ _ P Q, ⟨hp, hP, hQ⟩, ρ =>
    ⟨hp, Proc.TClosed.csubst (P := P) hP ρ, Proc.TClosed.csubst (P := Q) hQ ρ⟩
  | .par P Q, ⟨hP, hQ⟩, ρ => ⟨Proc.TClosed.csubst (P := P) hP ρ, Proc.TClosed.csubst (P := Q) hQ ρ⟩
  | .newc _ _ _ P, ⟨hτ, hP⟩, ρ => ⟨hτ, Proc.TClosed.csubst (P := P) hP ρ⟩
  | .newf _ _ P, ⟨hτ, hP⟩, ρ => ⟨hτ, Proc.TClosed.csubst (P := P) hP ρ⟩
  | .ex _ _ P, ⟨hτ, hP⟩, ρ => ⟨hτ, Proc.TClosed.csubst (P := P) hP ρ⟩

theorem Proc.TClosed.thread {Q : Proc} (hQ : Q.TClosed) : ∀ {B : Proc}, B.TClosed →
    (B.thread Q).TClosed
  | .nil, _ => hQ
  | .act _ B, ⟨ha, hB⟩ => ⟨ha, Proc.TClosed.thread hQ (B := B) hB⟩
  | .ite _ _ B₁ B₂, ⟨hp, h₁, h₂⟩ =>
    ⟨hp, Proc.TClosed.thread hQ (B := B₁) h₁, Proc.TClosed.thread hQ (B := B₂) h₂⟩
  | .par _ _, h => h
  | .newc _ _ _ B, ⟨hτ, hB⟩ => ⟨hτ, Proc.TClosed.thread hQ (B := B) hB⟩
  | .newf _ _ B, ⟨hτ, hB⟩ => ⟨hτ, Proc.TClosed.thread hQ (B := B) hB⟩
  | .ex _ _ B, ⟨hτ, hB⟩ => ⟨hτ, Proc.TClosed.thread hQ (B := B) hB⟩

theorem expand_TClosed {ys : List Var} {B : Proc} {es : List Actual} {Q : Proc}
    (hB : B.TClosed) (hQ : Q.TClosed) : (expand ys B es Q).TClosed :=
  ((hQ.thread hB).subst _).csubst _

theorem lstep_TClosed {P : Program} (hV : VariantsClosed P) {o : Name → Prop} {Φ : FStore}
    {M : MBoxes} {t : Task} {ℓ : Label} {Φ' : FStore} {M' : MBoxes} {t' : Task}
    (hl : LStep P o Φ M t ℓ Φ' M' t') (h : t.proc.TClosed) : t'.proc.TClosed := by
  cases hl with
  | newc => exact h.2
  | newf => exact h.2
  | ex => exact h.2.subst _
  | unify => exact h.2.subst _
  | send => exact h.2
  | sendBlk => exact h
  | out => exact h.2
  | recv => exact h.2.subst _
  | recvEmpty => exact h
  | inp => exact h.2.subst _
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

theorem setAt_TClosed {T : Tasks} (hT : ∀ i t, T i = some t → t.proc.TClosed)
    {n : Ident} {o : Option Task} (ho : ∀ t, o = some t → t.proc.TClosed) :
    ∀ i t, setAt T n o i = some t → t.proc.TClosed := by
  intro i t hi
  by_cases h : i = n
  · rw [h, setAt_same] at hi
    exact ho t hi
  · rw [setAt_other _ _ h] at hi
    exact hT i t hi

theorem tstep_TClosed {P : Program} (hV : VariantsClosed P) {S : State} {ℓ : Label} {i : Ident}
    {S' : State} (hs : TStep P S ℓ i S') (h : S.TClosed) : S'.TClosed := by
  cases hs with
  | «local» hi hl =>
    exact setAt_TClosed h (fun t' e => by
      cases e
      exact lstep_TClosed hV hl (h _ _ hi))
  | done _ => exact setAt_TClosed h (fun _ e => by cases e)
  | par hi _ _ _ =>
    have hp := h _ _ hi
    refine setAt_TClosed
      (setAt_TClosed
        (setAt_TClosed h (fun _ e => by cases e)) ?_) ?_
    · intro t e; cases e; exact hp.1
    · intro t e; cases e; exact hp.2
  | spawn hi _ =>
    have hp := h _ _ hi
    refine setAt_TClosed
      (setAt_TClosed h ?_) ?_
    · intro t e; cases e; exact hp.2
    · intro t e; cases e; exact ⟨hp.1, trivial⟩
  | error _ _ => exact setAt_TClosed h (fun _ e => by cases e)

/-- Closed written types are kept by every transition of a state. -/
theorem step_TClosed {P : Program} (hV : VariantsClosed P) {S : State} {ℓ : Label}
    {S' : State} (hs : Step P S ℓ (some S')) (h : S.TClosed) : S'.TClosed := by
  cases hs with
  | task ht => exact tstep_TClosed hV ht h

/-! ### Retyping a state with closed types -/

/-- **Lemma 10(b), states.** A well-typed state whose tasks have closed
written types is well-typed under the world `Δκ`, whose types are closed. -/
theorem WTW.close {P : Program} (hD : P.D.DataWF) (hE : P.D.ExtClosed) {Δ : NCtx} {S : State}
    {Pis : Ident → PCtx} (h : WTW P Δ S Pis) (hS : S.TClosed) :
    WTW P (Δ.tsubst κint) S (fun i => (Pis i).tsubst κint) where
  finΦ := h.finΦ
  finM := h.finM
  finT := h.finT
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
  mbox := by
    intro c q κ hc
    obtain ⟨τ, hτ, hl, hv⟩ := h.mbox c q κ hc
    refine ⟨τ.isubst κint, NCtx.tsubst_some hτ, hl, fun v hm => ?_⟩
    have := (hv v hm).inst hD (κint_ok P.D)
    rwa [Ctx.tsubst_empty] at this
  tasks := by
    intro i t hi
    have ht := h.tasks i t hi
    refine ⟨?_, ht.coh, ht.inv⟩
    obtain ⟨Γ, hU, hP⟩ := ht.proc
    refine ⟨Γ.tsubst κint, hU.tsubst, ?_⟩
    have := hP.inst hD (κint_ok P.D)
    rwa [Proc.TClosed.tsubst_eq κint (hS i t hi)] at this
  empty := fun i hi w => PCtx.tsubst_none (h.empty i hi w)
  disjoint := by
    intro i j w hij hw
    apply PCtx.tsubst_none
    apply h.disjoint i j w hij
    intro hn
    apply hw
    exact PCtx.tsubst_none hn
  own := by
    intro w τ
    constructor
    · rintro ⟨i, hw⟩
      unfold PCtx.tsubst at hw
      cases hpw : Pis i w with
      | none => rw [hpw] at hw; cases hw
      | some τ₀ =>
        rw [hpw] at hw
        cases hw
        obtain ⟨φ, rfl, hΦ, hΔ⟩ := (h.own w τ₀).mp ⟨i, hpw⟩
        exact ⟨φ, rfl, hΦ, NCtx.tsubst_some hΔ⟩
    · rintro ⟨φ, rfl, hΦ, hΔ⟩
      obtain ⟨τ₀, hτ₀, _⟩ := h.store φ .unbound hΦ
      rw [NCtx.tsubst_some hτ₀, Ty.isubst_fut] at hΔ
      cases hΔ
      obtain ⟨i, hi⟩ := (h.own (.fut φ) τ₀).mpr ⟨φ, rfl, hΦ, hτ₀⟩
      exact ⟨i, PCtx.tsubst_some hi⟩

theorem WT.close {P : Program} (hD : P.D.DataWF) (hE : P.D.ExtClosed) {Δ : NCtx} {S : State}
    (h : WT P Δ S) (hS : S.TClosed) : WT P (Δ.tsubst κint) S ∧ (Δ.tsubst κint).Closed := by
  obtain ⟨Pis, h⟩ := h
  exact ⟨⟨_, h.close hD hE hS⟩, NCtx.tsubst_closed κint_closed Δ⟩

/-- **Lemma 10(b).** Every state reachable from a state that is typed under a
world of closed types and whose tasks have closed written types is typed
under a world of closed types that extends the first one, and its tasks have
closed written types. Hypotheses: `P.Ok` (Theorem 1), the well-formedness
conditions `DataWF` and `ExtClosed` of §1.9, and `VariantsClosed` (procedure
variants at closed instances have closed written types). -/
theorem lemma10b {P : Program} (hP : P.Ok) (hD : P.D.DataWF) (hE : P.D.ExtClosed)
    (hV : VariantsClosed P) {Δ : NCtx} {S S' : State} (hΔ : Δ.Closed) (hwt : WT P Δ S)
    (hS : S.TClosed) (hexec : Star (fun S₁ S₂ => ∃ ℓ, Step P S₁ ℓ (some S₂)) S S') :
    ∃ Δ', Δ.Le Δ' ∧ Δ'.Closed ∧ WT P Δ' S' ∧ S'.TClosed := by
  have hS' : S'.TClosed := by
    induction hexec with
    | refl => exact hS
    | tail _ hstep ih =>
      obtain ⟨ℓ, hs⟩ := hstep
      exact step_TClosed hV hs ih
  obtain ⟨Δ₁, hle, hwt₁⟩ := theorem1_star' hP hwt hexec
  obtain ⟨hwt₂, hcl⟩ := hwt₁.close hD hE hS'
  refine ⟨Δ₁.tsubst κint, fun n σ hn => ?_, hcl, hwt₂, hS'⟩
  rw [NCtx.tsubst_some (hle n σ hn), (hΔ n σ hn).isubst_eq]

/-- The initial state of a main process with closed written types has closed
written types; with `Typed.close`, a well-typed main process `P₀` can always
be taken so (`P₀κ`), and `Δ₀` is closed by `ExtClosed`. -/
theorem initial_TClosed {P₀ : Proc} (h : P₀.TClosed) (i₀ : Ident) :
    State.TClosed ⟨fun _ => none, fun _ => none, setAt (fun _ => none) i₀ (some ⟨P₀, .run⟩)⟩ :=
  setAt_TClosed (fun _ _ e => by cases e) (fun t e => by cases e; exact h)

theorem ExtClosed.closed {D : Decls} (hE : D.ExtClosed) : D.ext.Closed := hE

end StreamLog
