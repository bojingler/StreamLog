/-
StreamLog v0.13.12, §1.7, §1.2: **fresh variants of the procedure clauses exist**.

R-PROC takes a variant of the clause of the procedure whose variables and bound names are new.
`Theorem2` assumes it (`ProcVariantsExist`). Here it is a lemma for the variants of §1.7 as a
relation on the clauses as written (`procVariants`), as `variantsExist_of_clauses` is for
S-CALL: a renaming moves the variables of the clause out of a given finite set, and another one
moves its bound names out of a finite set and leaves the names of `Ext` alone, which no clause
binds (`Typed.bn_fresh`; `Ren.apart_fix`).

**The instance of a call.** An instance substitution maps type parameters to *value* types
(§1.9), and a message type `τ ; prom(σ̄)` is none (§1.2). The mechanization has one type of
types, so this is a condition, `Inst.NoMsg`, and `Program.VariantsOf` asks it of the variants
that R-PROC takes. `ProcVariantsExist` does not ask it of the calls it speaks of, so the two
exclude each other in every program with a procedure (`procVariantsExist_not_okC`). What holds,
and what progress needs, is `ProcVariantsAt`: a variant for every call at an instance of value
types. That the calls of a state have such instances is an invariant like closedness
(`State13.ValInst`): it holds initially when it holds of the program as written, and every step
keeps it (`step13_valInst`), because a variant at an instance of value types has such instances
only.
-/
import StreamLog.Closed13
import StreamLog.Variants
import StreamLog.Progress13

namespace StreamLog

/-! ### The procedures a process refers to -/

/-- The procedure an action calls, spawns or groups, with its instance. -/
def Action.qrefs : Action → List Ref
  | .call q _ => [q]
  | .spawn q _ => [q]
  | .group _ q _ => [q]
  | _ => []

/-- The procedures a process refers to, each with the instance recorded at the use. -/
def Proc.qrefs : Proc → List Ref
  | .nil => []
  | .act a P => a.qrefs ++ P.qrefs
  | .ite _ _ P Q => P.qrefs ++ Q.qrefs
  | .par P Q => P.qrefs ++ Q.qrefs
  | .newc _ _ _ P => P.qrefs
  | .newf _ _ P => P.qrefs
  | .ex _ _ P => P.qrefs
  | .recvc _ _ _ P => P.qrefs
  | .on _ _ _ P Q => P.qrefs ++ Q.qrefs
  | .newce _ _ _ _ _ P => P.qrefs

theorem Action.qrefs_subst (θ : Subst) (a : Action) : (a.subst θ).qrefs = a.qrefs := by
  cases a <;> rfl

theorem Action.qrefs_csubst (ρ : CapSubst) (a : Action) : (a.csubst ρ).qrefs = a.qrefs := by
  cases a <;> rfl

theorem Action.qrefs_ren (ρ ν : Ren) (a : Action) : (a.ren ρ ν).qrefs = a.qrefs := by
  cases a <;> rfl

theorem Action.qrefs_tsubst (σ : Inst) (a : Action) :
    (a.tsubst σ).qrefs = a.qrefs.map (Ref.tsubst σ) := by
  cases a <;> rfl

theorem Proc.qrefs_subst : ∀ (P : Proc) (θ : Subst), (P.subst θ).qrefs = P.qrefs
  | .nil, _ => rfl
  | .act a P, θ => by simp only [Proc.subst, Proc.qrefs, a.qrefs_subst, Proc.qrefs_subst P]
  | .ite _ _ P Q, θ => by simp only [Proc.subst, Proc.qrefs, Proc.qrefs_subst P, Proc.qrefs_subst Q]
  | .par P Q, θ => by simp only [Proc.subst, Proc.qrefs, Proc.qrefs_subst P, Proc.qrefs_subst Q]
  | .newc _ _ _ P, θ => Proc.qrefs_subst P θ
  | .newf _ _ P, θ => Proc.qrefs_subst P θ
  | .ex _ _ P, θ => Proc.qrefs_subst P _
  | .recvc _ _ _ P, θ => Proc.qrefs_subst P _
  | .on _ _ _ P Q, θ => by simp only [Proc.subst, Proc.qrefs, Proc.qrefs_subst P, Proc.qrefs_subst Q]
  | .newce _ _ _ _ _ P, θ => Proc.qrefs_subst P θ

theorem Proc.qrefs_csubst : ∀ (P : Proc) (ρ : CapSubst), (P.csubst ρ).qrefs = P.qrefs
  | .nil, _ => rfl
  | .act a P, ρ => by simp only [Proc.csubst, Proc.qrefs, a.qrefs_csubst, Proc.qrefs_csubst P]
  | .ite _ _ P Q, ρ => by
    simp only [Proc.csubst, Proc.qrefs, Proc.qrefs_csubst P, Proc.qrefs_csubst Q]
  | .par P Q, ρ => by simp only [Proc.csubst, Proc.qrefs, Proc.qrefs_csubst P, Proc.qrefs_csubst Q]
  | .newc _ _ _ P, ρ => Proc.qrefs_csubst P ρ
  | .newf _ _ P, ρ => Proc.qrefs_csubst P ρ
  | .ex _ _ P, ρ => Proc.qrefs_csubst P ρ
  | .recvc _ _ _ P, ρ => Proc.qrefs_csubst P _
  | .on _ _ _ P Q, ρ => by
    simp only [Proc.csubst, Proc.qrefs, Proc.qrefs_csubst P, Proc.qrefs_csubst Q]
  | .newce _ _ _ _ _ P, ρ => Proc.qrefs_csubst P ρ

theorem Proc.qrefs_ren (ρ ν : Ren) : ∀ P : Proc, (P.ren ρ ν).qrefs = P.qrefs
  | .nil => rfl
  | .act a P => by simp only [Proc.ren, Proc.qrefs, a.qrefs_ren, Proc.qrefs_ren ρ ν P]
  | .ite _ _ P Q => by simp only [Proc.ren, Proc.qrefs, Proc.qrefs_ren ρ ν P, Proc.qrefs_ren ρ ν Q]
  | .par P Q => by simp only [Proc.ren, Proc.qrefs, Proc.qrefs_ren ρ ν P, Proc.qrefs_ren ρ ν Q]
  | .newc _ _ _ P => Proc.qrefs_ren ρ ν P
  | .newf _ _ P => Proc.qrefs_ren ρ ν P
  | .ex _ _ P => Proc.qrefs_ren ρ ν P
  | .recvc _ _ _ P => Proc.qrefs_ren ρ ν P
  | .on _ _ _ P Q => by simp only [Proc.ren, Proc.qrefs, Proc.qrefs_ren ρ ν P, Proc.qrefs_ren ρ ν Q]
  | .newce _ _ _ _ _ P => Proc.qrefs_ren ρ ν P

theorem Proc.qrefs_tsubst (σ : Inst) : ∀ P : Proc,
    (P.tsubst σ).qrefs = P.qrefs.map (Ref.tsubst σ)
  | .nil => rfl
  | .act a P => by
    simp only [Proc.tsubst, Proc.qrefs, a.qrefs_tsubst, Proc.qrefs_tsubst σ P, List.map_append]
  | .ite _ _ P Q => by
    simp only [Proc.tsubst, Proc.qrefs, Proc.qrefs_tsubst σ P, Proc.qrefs_tsubst σ Q,
      List.map_append]
  | .par P Q => by
    simp only [Proc.tsubst, Proc.qrefs, Proc.qrefs_tsubst σ P, Proc.qrefs_tsubst σ Q,
      List.map_append]
  | .newc _ _ _ P => Proc.qrefs_tsubst σ P
  | .newf _ _ P => Proc.qrefs_tsubst σ P
  | .ex _ _ P => Proc.qrefs_tsubst σ P
  | .recvc _ _ _ P => Proc.qrefs_tsubst σ P
  | .on _ _ _ P Q => by
    simp only [Proc.tsubst, Proc.qrefs, Proc.qrefs_tsubst σ P, Proc.qrefs_tsubst σ Q,
      List.map_append]
  | .newce _ _ _ _ _ P => Proc.qrefs_tsubst σ P

theorem Proc.qrefs_thread (Q : Proc) {q : Ref} :
    ∀ B : Proc, q ∈ (B ▹ Q).qrefs → q ∈ B.qrefs ∨ q ∈ Q.qrefs
  | .nil, h => Or.inr h
  | .act a B, h => by
    simp only [Proc.thread, Proc.qrefs, List.mem_append] at h ⊢
    rcases h with h | h
    · exact Or.inl (Or.inl h)
    · exact (Proc.qrefs_thread Q B h).imp Or.inr id
  | .ite _ _ B₁ B₂, h => by
    simp only [Proc.thread, Proc.qrefs, List.mem_append] at h ⊢
    rcases h with h | h
    · exact (Proc.qrefs_thread Q B₁ h).imp Or.inl id
    · exact (Proc.qrefs_thread Q B₂ h).imp Or.inr id
  | .par _ _, h => Or.inl h
  | .newc _ _ _ B, h => Proc.qrefs_thread Q B h
  | .newf _ _ B, h => Proc.qrefs_thread Q B h
  | .ex _ _ B, h => Proc.qrefs_thread Q B h
  | .recvc _ _ _ B, h => Proc.qrefs_thread Q B h
  | .on _ _ _ B₁ B₂, h => by
    simp only [Proc.thread, Proc.qrefs, List.mem_append] at h ⊢
    rcases h with h | h
    · exact (Proc.qrefs_thread Q B₁ h).imp Or.inl id
    · exact (Proc.qrefs_thread Q B₂ h).imp Or.inr id
  | .newce _ _ _ _ _ B, h => Proc.qrefs_thread Q B h

/-! ### Instances of value types -/

/-- Every procedure that `P` refers to is taken at an instance of value types: no parameter is
mapped to a message type (§1.2, §1.9). -/
def Proc.ValInst (P : Proc) : Prop := ∀ q, q ∈ P.qrefs → q.inst.NoMsg

/-- Every task of the state refers to procedures at instances of value types. -/
def State13.ValInst (S : State13) : Prop := ∀ i t, S.T i = some t → t.proc.ValInst

theorem Inst.NoMsg.comp {σ σ' : Inst} (h : σ'.NoMsg) (hσ : σ.NoMsg) : (σ'.comp σ).NoMsg :=
  fun π => (h π).isubst hσ

theorem Inst.NoMsg.id : Inst.id.NoMsg := fun _ _ _ h => by cases h

theorem Proc.ValInst.tsubst {P : Proc} (h : P.ValInst) {σ : Inst} (hσ : σ.NoMsg) :
    (P.tsubst σ).ValInst := by
  intro q hq
  rw [Proc.qrefs_tsubst] at hq
  obtain ⟨q₀, hq₀, rfl⟩ := List.mem_map.mp hq
  exact (h q₀ hq₀).comp hσ

theorem Proc.ValInst.ren {P : Proc} (h : P.ValInst) (ρ ν : Ren) : (P.ren ρ ν).ValInst := by
  intro q hq; rw [Proc.qrefs_ren] at hq; exact h q hq

theorem Proc.ValInst.subst {P : Proc} (h : P.ValInst) (θ : Subst) : (P.subst θ).ValInst := by
  intro q hq; rw [Proc.qrefs_subst] at hq; exact h q hq

theorem Proc.ValInst.csubst {P : Proc} (h : P.ValInst) (ρ : CapSubst) : (P.csubst ρ).ValInst := by
  intro q hq; rw [Proc.qrefs_csubst] at hq; exact h q hq

theorem expand_valInst {ys : List Var} {B : Proc} {es : List Actual} {Q : Proc}
    (hB : B.ValInst) (hQ : Q.ValInst) : (expand ys B es Q).ValInst := by
  refine Proc.ValInst.csubst (Proc.ValInst.subst (fun q hq => ?_) _) _
  exact (Proc.qrefs_thread Q B hq).elim (hB q) (hQ q)

/-- The variants that R-PROC takes refer to procedures at instances of value types. -/
def VariantsVal (P : Program) : Prop := ∀ q ys B, P.procVariant q ys B → B.ValInst

theorem Proc.ValInst.act {a : Action} {Q : Proc} (h : (Proc.act a Q).ValInst) : Q.ValInst :=
  fun q hq => h q (List.mem_append_right _ hq)

theorem Proc.ValInst.sendView {Q₀ Q : Proc} {k t : Term} {ws : List Cap}
    (hv : Q₀.sendView = some (k, t, ws, Q)) (h : Q₀.ValInst) : Q.ValInst := by
  unfold Proc.sendView at hv
  split at hv
  · cases hv; exact h.act
  · cases hv; exact h.act
  · cases hv

theorem Proc.ValInst.recvView {Q₀ Q : Proc} {k : Term} {x : Var} {ys : List Var}
    (hv : Q₀.recvView = some (k, x, ys, Q)) (h : Q₀.ValInst) : Q.ValInst := by
  unfold Proc.recvView at hv
  split at hv
  · cases hv; exact h.act
  · cases hv; exact h
  · cases hv

theorem Proc.ValInst.left {P Q R : Proc} (e : R.qrefs = P.qrefs ++ Q.qrefs) (h : R.ValInst) :
    P.ValInst := fun q hq => h q (e ▸ List.mem_append_left _ hq)

theorem Proc.ValInst.right {P Q R : Proc} (e : R.qrefs = P.qrefs ++ Q.qrefs) (h : R.ValInst) :
    Q.ValInst := fun q hq => h q (e ▸ List.mem_append_right _ hq)

theorem lstep13_valInst {P : Program} (hV : VariantsVal P) {S : State13} {o : Name → Prop}
    {t : Task} {ℓ : Label13} {Φ' : FStore} {M' : Name → Option MBox} {t' : Task}
    (hl : LStep13 P S o t ℓ Φ' M' t') (h : t.proc.ValInst) : t'.proc.ValInst := by
  cases hl with
  | newc => exact h
  | newce => exact h
  | newf => exact h
  | @ex _ _ Q => exact Proc.ValInst.subst (P := Q) h _
  | unify => exact h.act.subst _
  | send hv => exact h.sendView hv
  | sendBlk => exact h
  | out hv => exact h.sendView hv
  | recv hv => exact ((h.recvView hv).subst _).csubst _
  | recvEmpty => exact h
  | inp hv => exact (h.recvView hv).subst _
  | onRecv => exact ((h.left rfl).subst _).csubst _
  | onEmpty => exact h
  | onEnd => exact h.right rfl
  | onIn => exact (h.left rfl).subst _
  | bind => exact h.act
  | waitReady => exact h.act.subst _
  | waitSusp => exact h
  | wakeF => exact h
  | wakeC => exact h
  | wakeB => exact h
  | proc hv => exact expand_valInst (hV _ _ _ hv) h.act
  | query => exact h
  | search => exact h
  | onceYes => exact h.act.subst _
  | ifYes => exact (h.left rfl).subst _
  | ifNo => exact h.right rfl
  | allAns => exact h
  | allDone => exact h.act.subst _
  | bulkAll => exact h.act.subst _

theorem setAt_valInst {T : Tasks} (hT : ∀ i t, T i = some t → t.proc.ValInst)
    {n : Ident} {o : Option Task} (ho : ∀ t, o = some t → t.proc.ValInst) :
    ∀ i t, setAt T n o i = some t → t.proc.ValInst := by
  intro i t hi
  by_cases h : i = n
  · rw [h, setAt_same] at hi; exact ho t hi
  · rw [setAt_other _ _ h] at hi; exact hT i t hi

theorem rule13_valInst {P : Program} (hV : VariantsVal P) {S : State13} {ℓ : Label13}
    {i : Ident} {S' : State13} (hs : Rule13 P S ℓ i S') (h : S.ValInst) : S'.ValInst := by
  cases hs with
  | «local» hi _ hl =>
    exact setAt_valInst h (fun t' e => by cases e; exact lstep13_valInst hV hl (h _ _ hi))
  | done _ _ => exact setAt_valInst h (fun _ e => by cases e)
  | par hi _ _ _ _ =>
    have hp := h _ _ hi
    refine setAt_valInst (setAt_valInst (setAt_valInst h (fun _ e => by cases e)) ?_) ?_
    · intro t e; cases e; exact Proc.ValInst.left (R := .par _ _) rfl hp
    · intro t e; cases e; exact Proc.ValInst.right (R := .par _ _) rfl hp
  | spawn hi _ _ =>
    have hp := h _ _ hi
    refine setAt_valInst (setAt_valInst h ?_) ?_
    · intro t e; cases e; exact Proc.ValInst.act hp
    · intro t e; cases e
      intro q hq
      exact hp q (List.mem_append_left _ (by simpa [Proc.qrefs, Action.qrefs] using hq))
  | group hi _ _ _ =>
    have hp := h _ _ hi
    refine setAt_valInst (setAt_valInst h ?_) ?_
    · intro t e; cases e; exact Proc.ValInst.act hp
    · intro t e; cases e
      intro q hq
      exact hp q (List.mem_append_left _ (by simpa [Proc.qrefs, Action.qrefs] using hq))
  | error _ _ _ _ => exact setAt_valInst h (fun _ e => by cases e)
  | caught _ _ _ _ => exact setAt_valInst h (fun _ e => by cases e)
  | wakeDoomed hi _ _ =>
    have hp := h _ _ hi
    exact setAt_valInst h (fun t' e => by cases e; exact hp)
  | kill _ _ _ => exact setAt_valInst h (fun _ e => by cases e)

/-- A step keeps the instances of a state value types. -/
theorem step13_valInst {P : Program} (hV : VariantsVal P) {S : State13} {ℓ : Label13}
    {i : Ident} {S' : State13} (hs : TStep13 P S ℓ i S') (h : S.ValInst) : S'.ValInst := by
  obtain ⟨S'', hr, rfl⟩ := hs
  exact fun j t hj => rule13_valInst hV hr h j t hj

theorem initial_valInst {P₀ : Proc} (h : P₀.ValInst) (i₀ : Ident) :
    (State13.initial P₀ i₀).ValInst :=
  setAt_valInst (fun _ _ e => by cases e) (fun t e => by cases e; exact h)

/-! ### Variables and names of a renamed process -/

theorem Actual.varsL_ren (ρ ν : Ren) : ∀ es : List Actual,
    Actual.varsL (es.map (Actual.ren ρ ν)) = (Actual.varsL es).map ρ.f
  | [] => rfl
  | .tm t :: es => by
    simp only [List.map_cons, Actual.ren, Actual.varsL, Actual.vars, Term.vars_ren,
      Actual.varsL_ren ρ ν es, List.map_append]
  | .cap w :: es => by
    simp only [List.map_cons, Actual.ren, Actual.varsL, Actual.vars, Actual.varsL_ren ρ ν es,
      List.nil_append]

theorem Action.vars_ren (ρ ν : Ren) (a : Action) : (a.ren ρ ν).vars = a.vars.map ρ.f := by
  cases a <;>
    simp only [Action.ren, Action.vars, Term.vars_ren, Term.varsL_map_ren, Actual.varsL_ren,
      List.map_append, List.map_cons]

theorem Proc.vars_ren (ρ ν : Ren) : ∀ P : Proc, (P.ren ρ ν).vars = P.vars.map ρ.f
  | .nil => rfl
  | .act a P => by simp only [Proc.ren, Proc.vars, a.vars_ren, Proc.vars_ren ρ ν P, List.map_append]
  | .ite _ ū P Q => by
    simp only [Proc.ren, Proc.vars, Term.varsL_map_ren, Proc.vars_ren ρ ν P, Proc.vars_ren ρ ν Q,
      List.map_append]
  | .par P Q => by
    simp only [Proc.ren, Proc.vars, Proc.vars_ren ρ ν P, Proc.vars_ren ρ ν Q, List.map_append]
  | .newc _ _ _ P => Proc.vars_ren ρ ν P
  | .newf _ _ P => Proc.vars_ren ρ ν P
  | .ex x _ P => by simp only [Proc.ren, Proc.vars, Proc.vars_ren ρ ν P, List.map_cons]
  | .recvc k x ys P => by
    simp only [Proc.ren, Proc.vars, Proc.vars_ren ρ ν P, Term.vars_ren, List.map_cons,
      List.map_append]
  | .on k x ys P Q => by
    simp only [Proc.ren, Proc.vars, Proc.vars_ren ρ ν P, Proc.vars_ren ρ ν Q, Term.vars_ren,
      List.map_cons, List.map_append]
  | .newce _ _ _ _ _ P => Proc.vars_ren ρ ν P

theorem Action.vars_tsubst (σ : Inst) (a : Action) : (a.tsubst σ).vars = a.vars := by
  cases a <;> rfl

theorem Proc.vars_tsubst (σ : Inst) : ∀ P : Proc, (P.tsubst σ).vars = P.vars
  | .nil => rfl
  | .act a P => by simp only [Proc.tsubst, Proc.vars, a.vars_tsubst, Proc.vars_tsubst σ P]
  | .ite _ _ P Q => by simp only [Proc.tsubst, Proc.vars, Proc.vars_tsubst σ P, Proc.vars_tsubst σ Q]
  | .par P Q => by simp only [Proc.tsubst, Proc.vars, Proc.vars_tsubst σ P, Proc.vars_tsubst σ Q]
  | .newc _ _ _ P => Proc.vars_tsubst σ P
  | .newf _ _ P => Proc.vars_tsubst σ P
  | .ex _ _ P => by simp only [Proc.tsubst, Proc.vars, Proc.vars_tsubst σ P]
  | .recvc _ _ _ P => by simp only [Proc.tsubst, Proc.vars, Proc.vars_tsubst σ P]
  | .on _ _ _ P Q => by simp only [Proc.tsubst, Proc.vars, Proc.vars_tsubst σ P, Proc.vars_tsubst σ Q]
  | .newce _ _ _ _ _ P => Proc.vars_tsubst σ P

theorem Proc.bn_ren (ρ ν : Ren) : ∀ P : Proc, (P.ren ρ ν).bn = P.bn.map ν.f
  | .nil => rfl
  | .act _ P => Proc.bn_ren ρ ν P
  | .ite _ _ P Q => by
    simp only [Proc.ren, Proc.bn, Proc.bn_ren ρ ν P, Proc.bn_ren ρ ν Q, List.map_append]
  | .par P Q => by
    simp only [Proc.ren, Proc.bn, Proc.bn_ren ρ ν P, Proc.bn_ren ρ ν Q, List.map_append]
  | .newc _ _ _ P => by simp only [Proc.ren, Proc.bn, Proc.bn_ren ρ ν P, List.map_cons]
  | .newf _ _ P => by simp only [Proc.ren, Proc.bn, Proc.bn_ren ρ ν P, List.map_cons]
  | .ex _ _ P => Proc.bn_ren ρ ν P
  | .recvc _ _ _ P => Proc.bn_ren ρ ν P
  | .on _ _ _ P Q => by
    simp only [Proc.ren, Proc.bn, Proc.bn_ren ρ ν P, Proc.bn_ren ρ ν Q, List.map_append]
  | .newce _ _ _ _ _ P => by simp only [Proc.ren, Proc.bn, Proc.bn_ren ρ ν P, List.map_cons]

theorem Proc.bn_tsubst (σ : Inst) : ∀ P : Proc, (P.tsubst σ).bn = P.bn
  | .nil => rfl
  | .act _ P => Proc.bn_tsubst σ P
  | .ite _ _ P Q => by simp only [Proc.tsubst, Proc.bn, Proc.bn_tsubst σ P, Proc.bn_tsubst σ Q]
  | .par P Q => by simp only [Proc.tsubst, Proc.bn, Proc.bn_tsubst σ P, Proc.bn_tsubst σ Q]
  | .newc _ _ _ P => by simp only [Proc.tsubst, Proc.bn, Proc.bn_tsubst σ P]
  | .newf _ _ P => by simp only [Proc.tsubst, Proc.bn, Proc.bn_tsubst σ P]
  | .ex _ _ P => Proc.bn_tsubst σ P
  | .recvc _ _ _ P => Proc.bn_tsubst σ P
  | .on _ _ _ P Q => by simp only [Proc.tsubst, Proc.bn, Proc.bn_tsubst σ P, Proc.bn_tsubst σ Q]
  | .newce _ _ _ _ _ P => by simp only [Proc.tsubst, Proc.bn, Proc.bn_tsubst σ P]

/-! ### Renamings apart that leave a set alone -/

/-- **A renaming apart that leaves `F` alone.** For every finite list `V` disjoint from `F`, and
every finite set `l` to avoid, some renaming sends every element of `V` outside `l` and every
element of `F` to itself. -/
theorem Ren.apart_fix (F : List Nat) : ∀ (V l : List Nat), (∀ v, v ∈ V → v ∉ F) →
    ∃ ρ : Ren, (∀ v, v ∈ V → ρ.f v ∉ l) ∧ ∀ x, x ∈ F → ρ.f x = x
  | [], _, _ => ⟨Ren.id, (fun _ h => by cases h), fun _ _ => rfl⟩
  | v :: V, l, hd => by
    obtain ⟨ρ, hρ, hF⟩ := Ren.apart_fix F V l (fun u hu => hd u (List.mem_cons_of_mem _ hu))
    by_cases hv : ρ.f v ∈ l
    · obtain ⟨w, hw⟩ := exists_fresh (l ++ V.map ρ.f ++ [ρ.f v] ++ F)
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, not_or] at hw
      obtain ⟨⟨⟨hwl, hwV⟩, -⟩, hwF⟩ := hw
      refine ⟨ρ.comp (Ren.swap (ρ.f v) w), fun u hu => ?_, fun x hx => ?_⟩
      · show (Ren.swap (ρ.f v) w).f (ρ.f u) ∉ l
        by_cases huv : u = v
        · subst huv; rw [Ren.swap_left]; exact hwl
        · rcases List.mem_cons.mp hu with rfl | hu'
          · exact absurd rfl huv
          · have h₁ : ρ.f u ≠ ρ.f v := fun e => huv (ρ.f_inj e)
            have h₂ : ρ.f u ≠ w := fun e => hwV (e ▸ List.mem_map.mpr ⟨u, hu', rfl⟩)
            rw [Ren.swap_other h₁ h₂]
            exact hρ u hu'
      · show (Ren.swap (ρ.f v) w).f (ρ.f x) = x
        rw [hF x hx, Ren.swap_other]
        · intro e
          have e' : ρ.f x = ρ.f v := by rw [hF x hx]; exact e
          exact hd v List.mem_cons_self (ρ.f_inj e' ▸ hx)
        · exact fun e => hwF (e ▸ hx)
    · refine ⟨ρ, fun u hu => ?_, hF⟩
      rcases List.mem_cons.mp hu with rfl | hu'
      · exact hv
      · exact hρ u hu'

/-- A renaming that leaves the names of a context alone leaves the context alone. -/
theorem NCtx.ren_of_fix {Δ : NCtx} {ν : Ren} (h : ∀ n, Δ n ≠ none → ν.f n = n) : Δ.ren ν = Δ := by
  funext n
  show Δ (ν.g n) = Δ n
  by_cases hn : Δ n = none
  · rw [hn]
    apply Classical.byContradiction
    intro hg
    have := h _ hg
    rw [ν.fg] at this
    rw [← this] at hg
    exact hg hn
  · have : ν.g n = n := by
      have e := h n hn
      calc ν.g n = ν.g (ν.f n) := by rw [e]
        _ = n := ν.gf n
    rw [this]

/-! ### Fresh variants of the procedure clauses -/

/-- The variants that R-PROC takes for `q` (§1.7, §3.3): the clause `q(ȳ) :- B` with its
variables renamed by a bijection and its names by one that leaves each name of `Ext` alone, at
the instance recorded at the call, which is an instance substitution into value types.

Until 1.0.0-beta.28 this said `D.ext.ren ν = D.ext`, which is weaker: a renaming that exchanges
two channels of `Ext` of one type satisfies it, so a clause that sends on the one had a variant
that sends on the other (`RegressionVariants.lean`). -/
def procVariants (D : Decls) (q : Ref) (ys : List Var) (B : Proc) : Prop :=
  InstSubst D q.inst ∧ q.inst.NoMsg ∧
    ∃ ys₀ B₀, D.procClause q.sym = some (ys₀, B₀) ∧ ∃ ρ ν : Ren, (∀ n, D.ext n ≠ none → ν.f n = n) ∧
      ys = ys₀.map ρ.f ∧ B = (B₀.ren ρ ν).tsubst q.inst

/-- A program whose rules take the variants of §1.7 satisfies `Program.VariantsOf`. -/
theorem variantsOf_of_clauses {P : Program} {cls : Sym → List (List Var × Goal)}
    (h : ∀ p cs, P.predVariants p cs ↔ clauseVariants P.D cls p cs)
    (h' : ∀ q ys B, P.procVariant q ys B ↔ procVariants P.D q ys B) : P.VariantsOf cls :=
  ⟨clauseVariants_of h, fun q ys B hq => by
    obtain ⟨hi, hm, ys₀, B₀, hc, ρ, ν, hν, e⟩ := (h' q ys B).mp hq
    exact ⟨hi, hm, ys₀, B₀, hc, ρ, ν, NCtx.ren_of_fix hν, e⟩⟩

/-- R-PROC has a variant of the clause of every declared procedure, at every instance of value
types, whose variables avoid a given finite set and whose bound names avoid another. -/
def ProcVariantsAt (P : Program) : Prop :=
  ∀ (q : Ref) (sig : List ParamTy), P.D.HasProcSig q sig → q.inst.NoMsg →
    ∀ (vs : List Var) (ns : List Name), ∃ ys B, P.procVariant q ys B ∧
      (∀ z, z ∈ ys ++ B.vars → z ∉ vs) ∧ (∀ c, c ∈ B.bn → c ∉ ns)

theorem ProcVariantsExist.at {P : Program} (h : ProcVariantsExist P) : ProcVariantsAt P :=
  fun q sig hs _ vs ns => h q sig hs vs ns

/-- Every declared procedure has a clause (§1.6: each `proc` has exactly one). -/
def Decls.ProcsDefined (D : Decls) : Prop :=
  ∀ q sig, D.procSig q = some sig → ∃ ys B, D.procClause q = some (ys, B)

/-- **Fresh variants of the procedure clauses exist**, for the variants of §1.7 on the clauses
as written: the clauses are well-typed, so they bind no name of `Ext`; `Ext` is finite; every
procedure has its clause. -/
theorem procVariantsAt_of_clauses {P : Program} {cls : Sym → List (List Var × Goal)}
    (h : ∀ q ys B, P.procVariant q ys B ↔ procVariants P.D q ys B) (hcl : P.ClausesOk cls)
    (hfin : ∃ l : List Name, ∀ c, P.D.ext c ≠ none → c ∈ l) (hdef : P.D.ProcsDefined) :
    ProcVariantsAt P := by
  classical
  intro q sig hs hm vs ns
  obtain ⟨sig₀, hsig, hi, _⟩ := hs
  obtain ⟨ys₀, B₀, hc⟩ := hdef q.sym sig₀ hsig
  obtain ⟨_, _, hok⟩ := hcl.proc q.sym ys₀ B₀ hc
  obtain ⟨l, hl⟩ := hfin
  obtain ⟨ρ, hρ⟩ := Ren.apart (ys₀ ++ B₀.vars) vs
  obtain ⟨ν, hν, hfix⟩ := Ren.apart_fix (l.filter (fun c => P.D.ext c ≠ none)) B₀.bn ns
    (fun c hcb hcl' => by
      have := (List.mem_filter.mp hcl').2
      simp only [ne_eq, decide_not, Bool.not_eq_true', decide_eq_false_iff_not] at this
      exact this (hok.typed.bn_fresh c hcb))
  have hext : ∀ n, P.D.ext n ≠ none → ν.f n = n := fun n hn =>
    hfix n (List.mem_filter.mpr ⟨hl n hn, by simpa using hn⟩)
  refine ⟨ys₀.map ρ.f, (B₀.ren ρ ν).tsubst q.inst,
    (h _ _ _).mpr ⟨hi, hm, ys₀, B₀, hc, ρ, ν, hext, rfl, rfl⟩, ?_, ?_⟩
  · intro z hz
    rw [Proc.vars_tsubst, Proc.vars_ren, ← List.map_append] at hz
    obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hz
    exact hρ v hv
  · intro c hc'
    rw [Proc.bn_tsubst, Proc.bn_ren] at hc'
    obtain ⟨n, hn, rfl⟩ := List.mem_map.mp hc'
    exact hν n hn

/-- The variants of clauses that refer to procedures at instances of value types do so too. -/
theorem variantsVal_of_clauses {P : Program} {cls : Sym → List (List Var × Goal)}
    (h : P.VariantsOf cls)
    (hv : ∀ q ys B, P.D.procClause q = some (ys, B) → B.ValInst) : VariantsVal P := by
  intro q ys B hq
  obtain ⟨_, hm, ys₀, B₀, hc, ρ, ν, _, _, rfl⟩ := h.proc q ys B hq
  exact ((hv q.sym ys₀ B₀ hc).ren ρ ν).tsubst hm

/-- **`ProcVariantsExist` and `Program.VariantsOf` exclude each other** in every program with a
declared procedure: the first asks for a variant at every instance substitution, one into a
message type included, and the second gives none there. -/
theorem procVariantsExist_not_okC {P : Program} {cls : Sym → List (List Var × Goal)}
    (h : P.VariantsOf cls) {q : Sym} {sig : List ParamTy} (hq : P.D.procSig q = some sig) :
    ¬ ProcVariantsExist P := by
  intro hpv
  let σ : Inst := fun π => if π.nf = true then .base .int else .msg (.base .int) [.base .int]
  have hσ : InstSubst P.D σ := by
    intro π hπ
    show (if π.nf = true then Ty.base .int else _).NameFree P.D
    simp only [hπ, ite_true]
    exact Ty.NameFree.base P.D .int
  obtain ⟨ys, B, hv, _⟩ := hpv ⟨q, σ⟩ _ ⟨sig, hq, hσ, rfl⟩ [] []
  obtain ⟨_, hm, _⟩ := h.proc _ _ _ hv
  exact hm ⟨0, false⟩ (.base .int) [.base .int] rfl

end StreamLog
