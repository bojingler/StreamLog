/-
StreamLog v0.11, §4.2: **Lemma 10(d), types are not observed**, for the rules
of §3.3 to §3.6.

"The transitions of a state are determined by the state alone: no rule of §3
has a premise about a type, about an instance or about the type written in a
binder. Two variants of a clause at different instances differ only in those
written types. With (B4) for the built-ins, the executions and traces of a
program do not depend on which instances are chosen in typing it."

`Observe` proves this for the pure search. Here the same for processes:

* The *erasure* of a process (`Proc.erase`) replaces every type written in a
  binder by `int` and every instance recorded at a call by the identity; of a
  status, the erasure of its search stack; of a task and of a state, pointwise.
  The future store and the mailboxes hold no types, so a state's erasure
  changes its tasks only. `Proc.erase_tsubst`: `Pσ` and `Pσ'` have the same
  erasure.
* `lstep_erase`, `raises_erase`, `tstep_erase`, `step_erase`: a transition of
  a task, an error it raises, a transition of a state and a step to `⊥` are
  matched by every task or state with the same erasure, with the same label,
  the same identity and a result of the same erasure. One case per rule of
  §3.3, §3.5 and §3.6: none of them reads a written type or a recorded
  instance, except through clause variants (R-PROC, and S-CALL inside
  R-SEARCH), whose erasure is assumed to depend on the symbol only
  (`ProcVariantsUniform`, `VariantsUniform`), as it does for variants `Bσ`; and
  R-IN, whose type comes from the declaration of the environment channel and
  not from the task.
* `exec_erase`: hence every finite execution (`Exec`) from a state is matched by
  one from every state with the same erasure, with the same labels: the traces
  of a program are those of its initial process at any instance
  (`lemma10_d`).
-/
import StreamLog.Observe

namespace StreamLog

/-! ### Erasure of processes, statuses, tasks and states -/

def Ref.erase (q : Ref) : Ref := Ref.plain q.sym

def Action.erase : Action → Action
  | .call q es => .call q.erase es
  | .spawn q es => .spawn q.erase es
  | .once p ū => .once p.erase ū
  | .all kd d t p ū => .all kd d t p.erase ū
  | .send k t => .send k t
  | .recv k x => .recv k x
  | .unify t₁ t₂ => .unify t₁ t₂
  | .bind w t => .bind w t
  | .wait k x => .wait k x
  | .sendc k t ws => .sendc k t ws
  | .group w q es => .group w q.erase es

/-- Every written type replaced by `int`, every recorded instance by the
identity. -/
def Proc.erase : Proc → Proc
  | .nil => .nil
  | .act a P => .act a.erase P.erase
  | .ite p ū P Q => .ite p.erase ū P.erase Q.erase
  | .par P Q => .par P.erase Q.erase
  | .newc c _ κ P => .newc c (.base .int) κ P.erase
  | .newf φ _ P => .newf φ (.base .int) P.erase
  | .ex x _ P => .ex x (.base .int) P.erase
  | .recvc k x ys P => .recvc k x ys P.erase
  | .on k x ys P Q => .on k x ys P.erase Q.erase
  | .newce c cp cm _ κ P => .newce c cp cm (.base .int) κ P.erase

def Status.erase : Status → Status
  | .run => .run
  | .srch Ξ A => .srch (Stack.erase Ξ) A
  | .waitf φ => .waitf φ
  | .waitc c => .waitc c
  | .blk c => .blk c

def Task.erase (t : Task) : Task := ⟨t.proc.erase, t.st.erase⟩

/-- The future store and the mailboxes hold no types. -/
def State.erase (S : State) : State := ⟨S.Φ, S.M, fun i => (S.T i).map Task.erase⟩

/-! ### Erasure commutes with the operations of the rules -/

theorem Action.bv_erase (a : Action) : a.erase.bv = a.bv := by cases a <;> rfl

theorem Action.erase_subst (θ : Subst) (a : Action) : (a.subst θ).erase = a.erase.subst θ := by
  cases a <;> rfl

theorem Action.erase_csubst (ρ : CapSubst) (a : Action) :
    (a.csubst ρ).erase = a.erase.csubst ρ := by
  cases a <;> rfl

theorem Action.erase_tsubst (σ : Inst) (a : Action) : (a.tsubst σ).erase = a.erase := by
  cases a with
  | once p ū => cases p <;> rfl
  | all kd d t p ū => cases p <;> rfl
  | _ => rfl

theorem Action.vars_erase (a : Action) : a.erase.vars = a.vars := by cases a <;> rfl

theorem Action.caps_erase (a : Action) : a.erase.caps = a.caps := by cases a <;> rfl

theorem Subst.under_erase (θ : Subst) (a : Action) : θ.under a.erase = θ.under a := by
  unfold Subst.under
  rw [Action.bv_erase]

theorem Proc.erase_subst : ∀ (P : Proc) (θ : Subst), (P.subst θ).erase = P.erase.subst θ
  | .nil, _ => rfl
  | .act a P, θ => by
    simp only [Proc.subst, Proc.erase, Action.erase_subst, Subst.under_erase, Proc.erase_subst P]
  | .ite p ū P Q, θ => by
    simp only [Proc.subst, Proc.erase, Proc.erase_subst P, Proc.erase_subst Q]
  | .par P Q, θ => by
    simp only [Proc.subst, Proc.erase, Proc.erase_subst P, Proc.erase_subst Q]
  | .newc c τ κ P, θ => by simp only [Proc.subst, Proc.erase, Proc.erase_subst P]
  | .newf φ τ P, θ => by simp only [Proc.subst, Proc.erase, Proc.erase_subst P]
  | .ex x τ P, θ => by simp only [Proc.subst, Proc.erase, Proc.erase_subst P]
  | .recvc k x ys P, θ => by simp only [Proc.subst, Proc.erase, Proc.erase_subst P]
  | .on k x ys P Q, θ => by simp only [Proc.subst, Proc.erase, Proc.erase_subst P, Proc.erase_subst Q]
  | .newce c cp cm τ κ P, θ => by simp only [Proc.subst, Proc.erase, Proc.erase_subst P]

theorem Proc.erase_csubst : ∀ (P : Proc) (ρ : CapSubst), (P.csubst ρ).erase = P.erase.csubst ρ
  | .nil, _ => rfl
  | .act a P, ρ => by simp only [Proc.csubst, Proc.erase, Action.erase_csubst, Proc.erase_csubst P]
  | .ite p ū P Q, ρ => by
    simp only [Proc.csubst, Proc.erase, Proc.erase_csubst P, Proc.erase_csubst Q]
  | .par P Q, ρ => by
    simp only [Proc.csubst, Proc.erase, Proc.erase_csubst P, Proc.erase_csubst Q]
  | .newc c τ κ P, ρ => by simp only [Proc.csubst, Proc.erase, Proc.erase_csubst P]
  | .newf φ τ P, ρ => by simp only [Proc.csubst, Proc.erase, Proc.erase_csubst P]
  | .ex x τ P, ρ => by simp only [Proc.csubst, Proc.erase, Proc.erase_csubst P]
  | .recvc k x ys P, ρ => by simp only [Proc.csubst, Proc.erase, Proc.erase_csubst P]
  | .on k x ys P Q, ρ => by simp only [Proc.csubst, Proc.erase, Proc.erase_csubst P, Proc.erase_csubst Q]
  | .newce c cp cm τ κ P, ρ => by simp only [Proc.csubst, Proc.erase, Proc.erase_csubst P]

theorem Proc.erase_thread (P : Proc) : ∀ B : Proc, (B ▹ P).erase = B.erase ▹ P.erase
  | .nil => rfl
  | .act a B => by simp only [Proc.thread, Proc.erase, Proc.erase_thread P B]
  | .ite p ū B₁ B₂ => by
    simp only [Proc.thread, Proc.erase, Proc.erase_thread P B₁, Proc.erase_thread P B₂]
  | .par B₁ B₂ => rfl
  | .newc c τ κ B => by simp only [Proc.thread, Proc.erase, Proc.erase_thread P B]
  | .newf φ τ B => by simp only [Proc.thread, Proc.erase, Proc.erase_thread P B]
  | .ex x τ B => by simp only [Proc.thread, Proc.erase, Proc.erase_thread P B]
  | .recvc k x ys B => by simp only [Proc.thread, Proc.erase, Proc.erase_thread P B]
  | .on k x ys B₁ B₂ => by
    simp only [Proc.thread, Proc.erase, Proc.erase_thread P B₁, Proc.erase_thread P B₂]
  | .newce c cp cm τ κ B => by simp only [Proc.thread, Proc.erase, Proc.erase_thread P B]

theorem Proc.erase_expand (ys : List Var) (B : Proc) (es : List Actual) (Q : Proc) :
    (expand ys B es Q).erase = expand ys B.erase es Q.erase := by
  unfold expand
  rw [Proc.erase_csubst, Proc.erase_subst, Proc.erase_thread]

/-- `Pσ` and `P` have the same erasure: two variants of a body at different
instances differ only in written types and instances. -/
theorem Proc.erase_tsubst (σ : Inst) : ∀ P : Proc, (P.tsubst σ).erase = P.erase
  | .nil => rfl
  | .act a P => by simp only [Proc.tsubst, Proc.erase, Action.erase_tsubst, Proc.erase_tsubst σ P]
  | .ite p ū P Q => by
    simp only [Proc.tsubst, Proc.erase, Proc.erase_tsubst σ P, Proc.erase_tsubst σ Q]
    cases p <;> rfl
  | .par P Q => by simp only [Proc.tsubst, Proc.erase, Proc.erase_tsubst σ P, Proc.erase_tsubst σ Q]
  | .newc c τ κ P => by simp only [Proc.tsubst, Proc.erase, Proc.erase_tsubst σ P]
  | .newf φ τ P => by simp only [Proc.tsubst, Proc.erase, Proc.erase_tsubst σ P]
  | .ex x τ P => by simp only [Proc.tsubst, Proc.erase, Proc.erase_tsubst σ P]
  | .recvc k x ys P => by simp only [Proc.tsubst, Proc.erase, Proc.erase_tsubst σ P]
  | .on k x ys P Q => by simp only [Proc.tsubst, Proc.erase, Proc.erase_tsubst σ P, Proc.erase_tsubst σ Q]
  | .newce c cp cm τ κ P => by simp only [Proc.tsubst, Proc.erase, Proc.erase_tsubst σ P]

theorem Proc.vars_erase : ∀ P : Proc, P.erase.vars = P.vars
  | .nil => rfl
  | .act a P => by simp only [Proc.erase, Proc.vars, Action.vars_erase, Proc.vars_erase P]
  | .ite p ū P Q => by simp only [Proc.erase, Proc.vars, Proc.vars_erase P, Proc.vars_erase Q]
  | .par P Q => by simp only [Proc.erase, Proc.vars, Proc.vars_erase P, Proc.vars_erase Q]
  | .newc c τ κ P => by simp only [Proc.erase, Proc.vars, Proc.vars_erase P]
  | .newf φ τ P => by simp only [Proc.erase, Proc.vars, Proc.vars_erase P]
  | .ex x τ P => by simp only [Proc.erase, Proc.vars, Proc.vars_erase P]
  | .recvc k x ys P => by simp only [Proc.erase, Proc.vars, Proc.vars_erase P]
  | .on k x ys P Q => by simp only [Proc.erase, Proc.vars, Proc.vars_erase P, Proc.vars_erase Q]
  | .newce c cp cm τ κ P => by simp only [Proc.erase, Proc.vars, Proc.vars_erase P]

theorem Proc.bn_erase : ∀ P : Proc, P.erase.bn = P.bn
  | .nil => rfl
  | .act a P => by simp only [Proc.erase, Proc.bn, Proc.bn_erase P]
  | .ite p ū P Q => by simp only [Proc.erase, Proc.bn, Proc.bn_erase P, Proc.bn_erase Q]
  | .par P Q => by simp only [Proc.erase, Proc.bn, Proc.bn_erase P, Proc.bn_erase Q]
  | .newc c τ κ P => by simp only [Proc.erase, Proc.bn, Proc.bn_erase P]
  | .newf φ τ P => by simp only [Proc.erase, Proc.bn, Proc.bn_erase P]
  | .ex x τ P => by simp only [Proc.erase, Proc.bn, Proc.bn_erase P]
  | .recvc k x ys P => by simp only [Proc.erase, Proc.bn, Proc.bn_erase P]
  | .on k x ys P Q => by simp only [Proc.erase, Proc.bn, Proc.bn_erase P, Proc.bn_erase Q]
  | .newce c cp cm τ κ P => by simp only [Proc.erase, Proc.bn, Proc.bn_erase P]

theorem Proc.fcaps_erase : ∀ P : Proc, P.erase.fcaps = P.fcaps
  | .nil => rfl
  | .act a P => by simp only [Proc.erase, Proc.fcaps, Action.caps_erase, Proc.fcaps_erase P]
  | .ite p ū P Q => by simp only [Proc.erase, Proc.fcaps, Proc.fcaps_erase P, Proc.fcaps_erase Q]
  | .par P Q => by simp only [Proc.erase, Proc.fcaps, Proc.fcaps_erase P, Proc.fcaps_erase Q]
  | .newc c τ κ P => by simp only [Proc.erase, Proc.fcaps, Proc.fcaps_erase P]
  | .newf φ τ P => by simp only [Proc.erase, Proc.fcaps, Proc.fcaps_erase P]
  | .ex x τ P => by simp only [Proc.erase, Proc.fcaps, Proc.fcaps_erase P]
  | .recvc k x ys P => by simp only [Proc.erase, Proc.fcaps, Proc.fcaps_erase P]
  | .on k x ys P Q => by simp only [Proc.erase, Proc.fcaps, Proc.fcaps_erase P, Proc.fcaps_erase Q]
  | .newce c cp cm τ κ P => by simp only [Proc.erase, Proc.fcaps, Proc.fcaps_erase P]

/-- Processes with the same erasure have the same variables, bound names and
free capabilities. -/
theorem Proc.vars_of_erase {P Q : Proc} (h : P.erase = Q.erase) : P.vars = Q.vars := by
  rw [← Proc.vars_erase P, h, Proc.vars_erase]

theorem Proc.bn_of_erase {P Q : Proc} (h : P.erase = Q.erase) : P.bn = Q.bn := by
  rw [← Proc.bn_erase P, h, Proc.bn_erase]

theorem Proc.fcaps_of_erase {P Q : Proc} (h : P.erase = Q.erase) : P.fcaps = Q.fcaps := by
  rw [← Proc.fcaps_erase P, h, Proc.fcaps_erase]

/-! ### Inversion -/

theorem Proc.erase_eq_nil {P : Proc} (h : P.erase = .nil) : P = .nil := by
  cases P with
  | nil => rfl
  | act => cases h
  | ite => cases h
  | par => cases h
  | newc => cases h
  | newf => cases h
  | ex => cases h
  | recvc => cases h
  | on => cases h
  | newce => cases h

theorem Proc.erase_eq_act {P Q : Proc} {a : Action} (h : P.erase = .act a Q) :
    ∃ a' Q', P = .act a' Q' ∧ a'.erase = a ∧ Q'.erase = Q := by
  cases P with
  | act a' Q' =>
    simp only [Proc.erase, Proc.act.injEq] at h
    exact ⟨a', Q', rfl, h.1, h.2⟩
  | nil => cases h
  | ite => cases h
  | par => cases h
  | newc => cases h
  | newf => cases h
  | ex => cases h
  | recvc => cases h
  | on => cases h
  | newce => cases h

theorem Proc.erase_eq_ite {P Q₁ Q₂ : Proc} {p : PredSym} {ū : List Term}
    (h : P.erase = .ite p ū Q₁ Q₂) :
    ∃ p' Q₁' Q₂', P = .ite p' ū Q₁' Q₂' ∧ p'.erase = p ∧ Q₁'.erase = Q₁ ∧ Q₂'.erase = Q₂ := by
  cases P with
  | ite p' ū' Q₁' Q₂' =>
    simp only [Proc.erase, Proc.ite.injEq] at h
    obtain ⟨h1, rfl, h3, h4⟩ := h
    exact ⟨p', Q₁', Q₂', rfl, h1, h3, h4⟩
  | nil => cases h
  | act => cases h
  | par => cases h
  | newc => cases h
  | newf => cases h
  | ex => cases h
  | recvc => cases h
  | on => cases h
  | newce => cases h

theorem Proc.erase_eq_par {P Q₁ Q₂ : Proc} (h : P.erase = .par Q₁ Q₂) :
    ∃ Q₁' Q₂', P = .par Q₁' Q₂' ∧ Q₁'.erase = Q₁ ∧ Q₂'.erase = Q₂ := by
  cases P with
  | par Q₁' Q₂' =>
    simp only [Proc.erase, Proc.par.injEq] at h
    exact ⟨Q₁', Q₂', rfl, h.1, h.2⟩
  | nil => cases h
  | act => cases h
  | ite => cases h
  | newc => cases h
  | newf => cases h
  | ex => cases h
  | recvc => cases h
  | on => cases h
  | newce => cases h

theorem Proc.erase_eq_newc {P Q : Proc} {c : Name} {τ : Ty} {κ : Nat}
    (h : P.erase = .newc c τ κ Q) : ∃ τ' Q', P = .newc c τ' κ Q' ∧ Q'.erase = Q := by
  cases P with
  | newc c' τ' κ' Q' =>
    simp only [Proc.erase, Proc.newc.injEq] at h
    obtain ⟨rfl, -, rfl, h4⟩ := h
    exact ⟨τ', Q', rfl, h4⟩
  | nil => cases h
  | act => cases h
  | ite => cases h
  | par => cases h
  | newf => cases h
  | ex => cases h
  | recvc => cases h
  | on => cases h
  | newce => cases h

theorem Proc.erase_eq_newf {P Q : Proc} {φ : Name} {τ : Ty}
    (h : P.erase = .newf φ τ Q) : ∃ τ' Q', P = .newf φ τ' Q' ∧ Q'.erase = Q := by
  cases P with
  | newf φ' τ' Q' =>
    simp only [Proc.erase, Proc.newf.injEq] at h
    obtain ⟨rfl, -, h3⟩ := h
    exact ⟨τ', Q', rfl, h3⟩
  | nil => cases h
  | act => cases h
  | ite => cases h
  | par => cases h
  | newc => cases h
  | ex => cases h
  | recvc => cases h
  | on => cases h
  | newce => cases h

theorem Proc.erase_eq_ex {P Q : Proc} {x : Var} {τ : Ty}
    (h : P.erase = .ex x τ Q) : ∃ τ' Q', P = .ex x τ' Q' ∧ Q'.erase = Q := by
  cases P with
  | ex x' τ' Q' =>
    simp only [Proc.erase, Proc.ex.injEq] at h
    obtain ⟨rfl, -, h3⟩ := h
    exact ⟨τ', Q', rfl, h3⟩
  | nil => cases h
  | act => cases h
  | ite => cases h
  | par => cases h
  | newc => cases h
  | newf => cases h
  | recvc => cases h
  | on => cases h
  | newce => cases h

/-- The actions that erasure leaves alone: those without a symbol. -/
def Action.Plain : Action → Prop
  | .send .. | .recv .. | .unify .. | .bind .. | .wait .. | .sendc .. => True
  | _ => False

/-- An action that erasure leaves alone is determined by its erasure. -/
theorem Action.erase_eq_plain {a a' : Action} (h : a'.erase = a.erase) (ha : a.Plain) : a' = a := by
  cases a <;> simp only [Action.Plain] at ha <;> cases a' <;> simp only [Action.erase] at h <;>
    first | exact h | cases h

theorem Action.erase_eq_call {a : Action} {q : Ref} {es : List Actual}
    (h : a.erase = (Action.call q es).erase) : ∃ q', a = .call q' es ∧ q'.sym = q.sym := by
  cases a with
  | call q' es' =>
    simp only [Action.erase, Action.call.injEq, Ref.erase, Ref.plain, Ref.mk.injEq, and_true] at h
    obtain ⟨h1, rfl⟩ := h
    exact ⟨q', rfl, h1⟩
  | spawn => cases h
  | once => cases h
  | all => cases h
  | send => cases h
  | recv => cases h
  | unify => cases h
  | bind => cases h
  | wait => cases h
  | sendc => cases h
  | group => cases h

theorem Action.erase_eq_spawn {a : Action} {q : Ref} {es : List Actual}
    (h : a.erase = (Action.spawn q es).erase) : ∃ q', a = .spawn q' es ∧ q'.sym = q.sym := by
  cases a with
  | spawn q' es' =>
    simp only [Action.erase, Action.spawn.injEq, Ref.erase, Ref.plain, Ref.mk.injEq, and_true] at h
    obtain ⟨h1, rfl⟩ := h
    exact ⟨q', rfl, h1⟩
  | call => cases h
  | once => cases h
  | all => cases h
  | send => cases h
  | recv => cases h
  | unify => cases h
  | bind => cases h
  | wait => cases h
  | sendc => cases h
  | group => cases h

theorem Action.erase_eq_once {a : Action} {p : PredSym} {ū : List Term}
    (h : a.erase = (Action.once p ū).erase) : ∃ p', a = .once p' ū ∧ p'.erase = p.erase := by
  cases a with
  | once p' ū' =>
    simp only [Action.erase, Action.once.injEq] at h
    obtain ⟨h1, rfl⟩ := h
    exact ⟨p', rfl, h1⟩
  | call => cases h
  | spawn => cases h
  | all => cases h
  | send => cases h
  | recv => cases h
  | unify => cases h
  | bind => cases h
  | wait => cases h
  | sendc => cases h
  | group => cases h

theorem Action.erase_eq_all {a : Action} {kd : AllKind} {d t : Term} {p : PredSym}
    {ū : List Term} (h : a.erase = (Action.all kd d t p ū).erase) :
    ∃ p', a = .all kd d t p' ū ∧ p'.erase = p.erase := by
  cases a with
  | all kd' d' t' p' ū' =>
    simp only [Action.erase, Action.all.injEq] at h
    obtain ⟨rfl, rfl, rfl, h4, rfl⟩ := h
    exact ⟨p', rfl, h4⟩
  | call => cases h
  | spawn => cases h
  | once => cases h
  | send => cases h
  | recv => cases h
  | unify => cases h
  | bind => cases h
  | wait => cases h
  | sendc => cases h
  | group => cases h

theorem Status.erase_eq_run {s : Status} (h : s.erase = .run) : s = .run := by
  cases s with
  | run => rfl
  | srch => cases h
  | waitf => cases h
  | waitc => cases h
  | blk => cases h

theorem Status.erase_eq_srch {s : Status} {Ξ : Stack} {A : List Term}
    (h : s.erase = .srch (Stack.erase Ξ) A) :
    ∃ Ξ₂, s = .srch Ξ₂ A ∧ Stack.erase Ξ₂ = Stack.erase Ξ := by
  cases s with
  | srch Ξ₂ A₂ =>
    simp only [Status.erase, Status.srch.injEq] at h
    obtain ⟨h1, rfl⟩ := h
    exact ⟨Ξ₂, rfl, h1⟩
  | run => cases h
  | waitf => cases h
  | waitc => cases h
  | blk => cases h

theorem Status.erase_eq_waitf {s : Status} {φ : Name} (h : s.erase = .waitf φ) : s = .waitf φ := by
  cases s with
  | waitf => cases h; rfl
  | run => cases h
  | srch => cases h
  | waitc => cases h
  | blk => cases h

theorem Status.erase_eq_waitc {s : Status} {c : Name} (h : s.erase = .waitc c) : s = .waitc c := by
  cases s with
  | waitc => cases h; rfl
  | run => cases h
  | srch => cases h
  | waitf => cases h
  | blk => cases h

theorem Status.erase_eq_blk {s : Status} {c : Name} (h : s.erase = .blk c) : s = .blk c := by
  cases s with
  | blk => cases h; rfl
  | run => cases h
  | srch => cases h
  | waitf => cases h
  | waitc => cases h

theorem Task.erase_eq {u t : Task} (h : u.erase = t.erase) :
    u.proc.erase = t.proc.erase ∧ u.st.erase = t.st.erase := by
  simp only [Task.erase, Task.mk.injEq] at h
  exact h

/-- A query form is determined by its erasure, up to the instance of its symbol. -/
theorem QForm.erase {H H₂ : Proc} {p : PredSym} {ū : List Term} {ot : Option Term}
    (h : QForm H p ū ot) (he : H₂.erase = H.erase) :
    ∃ p₂, QForm H₂ p₂ ū ot ∧ p₂.erase = p.erase := by
  cases h with
  | once =>
    obtain ⟨a', Q', rfl, ha, _⟩ := Proc.erase_eq_act he
    obtain ⟨p', rfl, hp⟩ := Action.erase_eq_once ha
    exact ⟨p', .once, hp⟩
  | ite =>
    obtain ⟨p', Q₁', Q₂', rfl, hp, _, _⟩ := Proc.erase_eq_ite he
    exact ⟨p', .ite, hp⟩
  | all =>
    obtain ⟨a', Q', rfl, ha, _⟩ := Proc.erase_eq_act he
    obtain ⟨p', rfl, hp⟩ := Action.erase_eq_all ha
    exact ⟨p', .all, hp⟩

theorem rootBranch_erase (p p₂ : PredSym) (ū : List Term) (h : p₂.erase = p.erase) :
    Stack.erase [rootBranch p₂ ū] = Stack.erase [rootBranch p ū] := by
  simp only [Stack.erase, List.map_cons, List.map_nil, Branch.erase, rootBranch, Goal.erase, h]

/-! ### Each rule is matched -/

/-- The variants of a procedure at two instances differ only in written types and
instances: for variants of the form `Bσ`, by `Proc.erase_tsubst`. -/
def ProcVariantsUniform (P : Program) : Prop :=
  ∀ q q' ys B, q.sym = q'.sym → P.procVariant q ys B →
    ∃ B', P.procVariant q' ys B' ∧ B'.erase = B.erase

variable {P : Program}

/-- **Lemma 10(d), a transition of a task.** A transition of a task is matched by
every task with the same erasure, with the same label and the same effect on
the future store and the mailboxes, and a result with the same erasure. -/
theorem lstep_erase (hU : VariantsUniform P) (hV : ProcVariantsUniform P)
    {others : Name → Prop} {Φ : FStore} {M : MBoxes} {t : Task} {ℓ : Label} {Φ' : FStore}
    {M' : MBoxes} {t' : Task} (h : LStep P others Φ M t ℓ Φ' M' t') {u : Task}
    (he : u.erase = t.erase) :
    ∃ u', LStep P others Φ M u ℓ Φ' M' u' ∧ u'.erase = t'.erase := by
  obtain ⟨up, us⟩ := u
  obtain ⟨hp, hs⟩ := Task.erase_eq he
  simp only at hp hs
  cases h with
  | newc hU' hO =>
    obtain ⟨τ₂, Q₂, rfl, hQ⟩ := Proc.erase_eq_newc hp
    rw [Status.erase_eq_run hs]
    exact ⟨⟨Q₂, .run⟩, .newc hU' hO, by simp [Task.erase, Status.erase, hQ]⟩
  | newf hU' hO =>
    obtain ⟨τ₂, Q₂, rfl, hQ⟩ := Proc.erase_eq_newf hp
    rw [Status.erase_eq_run hs]
    exact ⟨⟨Q₂, .run⟩, .newf hU' hO, by simp [Task.erase, Status.erase, hQ]⟩
  | @ex x τ Q x' h₁ h₂ =>
    obtain ⟨τ₂, Q₂, rfl, hQ⟩ := Proc.erase_eq_ex hp
    rw [Status.erase_eq_run hs]
    refine ⟨⟨Q₂.subst (Subst.single x (.var x')), .run⟩, .ex h₁ ?_, ?_⟩
    · rwa [Proc.vars_of_erase hQ]
    · simp [Task.erase, Status.erase, Proc.erase_subst, hQ]
  | @unify t₁ t₂ Q θ hθ =>
    obtain ⟨a', Q₂, rfl, ha, hQ⟩ := Proc.erase_eq_act hp
    rw [Action.erase_eq_plain ha trivial, Status.erase_eq_run hs]
    exact ⟨⟨Q₂.subst θ, .run⟩, .unify hθ, by simp [Task.erase, Status.erase, Proc.erase_subst, hQ]⟩
  | send h₁ h₂ h₃ =>
    obtain ⟨a', Q₂, rfl, ha, hQ⟩ := Proc.erase_eq_act hp
    rw [Action.erase_eq_plain ha trivial, Status.erase_eq_run hs]
    exact ⟨⟨Q₂, .run⟩, .send h₁ h₂ h₃, by simp [Task.erase, Status.erase, hQ]⟩
  | sendBlk h₁ h₂ =>
    obtain ⟨a', Q₂, rfl, ha, hQ⟩ := Proc.erase_eq_act hp
    rw [Action.erase_eq_plain ha trivial, Status.erase_eq_run hs]
    exact ⟨_, .sendBlk h₁ h₂, by simp [Task.erase, Status.erase, Proc.erase, Action.erase, hQ]⟩
  | out h₁ h₂ =>
    obtain ⟨a', Q₂, rfl, ha, hQ⟩ := Proc.erase_eq_act hp
    rw [Action.erase_eq_plain ha trivial, Status.erase_eq_run hs]
    exact ⟨⟨Q₂, .run⟩, .out h₁ h₂, by simp [Task.erase, Status.erase, hQ]⟩
  | @recv c x Q v q κ h₁ =>
    obtain ⟨a', Q₂, rfl, ha, hQ⟩ := Proc.erase_eq_act hp
    rw [Action.erase_eq_plain ha trivial, Status.erase_eq_run hs]
    exact ⟨⟨Q₂.subst (Subst.single x v), .run⟩, .recv h₁,
      by simp [Task.erase, Status.erase, Proc.erase_subst, hQ]⟩
  | recvEmpty h₁ =>
    obtain ⟨a', Q₂, rfl, ha, hQ⟩ := Proc.erase_eq_act hp
    rw [Action.erase_eq_plain ha trivial, Status.erase_eq_run hs]
    exact ⟨_, .recvEmpty h₁, by simp [Task.erase, Status.erase, Proc.erase, Action.erase, hQ]⟩
  | @inp c x Q v τ h₁ h₂ =>
    obtain ⟨a', Q₂, rfl, ha, hQ⟩ := Proc.erase_eq_act hp
    rw [Action.erase_eq_plain ha trivial, Status.erase_eq_run hs]
    exact ⟨⟨Q₂.subst (Subst.single x v), .run⟩, .inp h₁ h₂,
      by simp [Task.erase, Status.erase, Proc.erase_subst, hQ]⟩
  | bind h₁ h₂ =>
    obtain ⟨a', Q₂, rfl, ha, hQ⟩ := Proc.erase_eq_act hp
    rw [Action.erase_eq_plain ha trivial, Status.erase_eq_run hs]
    exact ⟨⟨Q₂, .run⟩, .bind h₁ h₂, by simp [Task.erase, Status.erase, hQ]⟩
  | @waitReady φ x Q v h₁ =>
    obtain ⟨a', Q₂, rfl, ha, hQ⟩ := Proc.erase_eq_act hp
    rw [Action.erase_eq_plain ha trivial, Status.erase_eq_run hs]
    exact ⟨⟨Q₂.subst (Subst.single x v), .run⟩, .waitReady h₁,
      by simp [Task.erase, Status.erase, Proc.erase_subst, hQ]⟩
  | waitSusp h₁ =>
    obtain ⟨a', Q₂, rfl, ha, hQ⟩ := Proc.erase_eq_act hp
    rw [Action.erase_eq_plain ha trivial, Status.erase_eq_run hs]
    exact ⟨_, .waitSusp h₁, by simp [Task.erase, Status.erase, Proc.erase, Action.erase, hQ]⟩
  | wakeF h₁ h₂ =>
    rw [Status.erase_eq_waitf hs]
    exact ⟨⟨up, .run⟩, .wakeF h₁ h₂, by simp [Task.erase, Status.erase, hp]⟩
  | wakeC h₁ h₂ =>
    rw [Status.erase_eq_waitc hs]
    exact ⟨⟨up, .run⟩, .wakeC h₁ h₂, by simp [Task.erase, Status.erase, hp]⟩
  | wakeB h₁ h₂ =>
    rw [Status.erase_eq_blk hs]
    exact ⟨⟨up, .run⟩, .wakeB h₁ h₂, by simp [Task.erase, Status.erase, hp]⟩
  | @proc q es Q ys B hv h₁ h₂ =>
    obtain ⟨a', Q₂, rfl, ha, hQ⟩ := Proc.erase_eq_act hp
    obtain ⟨q₂, rfl, hq⟩ := Action.erase_eq_call ha
    obtain ⟨B₂, hv₂, hB⟩ := hV q q₂ ys B hq.symm hv
    rw [Status.erase_eq_run hs]
    refine ⟨⟨expand ys B₂ es Q₂, .run⟩, .proc hv₂ ?_ ?_, ?_⟩
    · intro z hz hzv
      have e₁ : (ys ++ B₂.vars) = ys ++ B.vars := by rw [Proc.vars_of_erase hB]
      have e₂ : (Proc.act (.call q₂ es) Q₂).vars = (Proc.act (.call q es) Q).vars := by
        simp only [Proc.vars, Action.vars, Proc.vars_of_erase hQ]
      rw [e₁] at hz
      rw [e₂] at hzv
      exact h₁ z hz hzv
    · intro c hc
      rw [Proc.bn_of_erase hB] at hc
      rw [Proc.bn_of_erase hQ]
      exact h₂ c hc
    · simp [Task.erase, Status.erase, Proc.erase_expand, hB, hQ]
  | @query H p ū ot hq =>
    obtain ⟨p₂, hq₂, hp₂⟩ := QForm.erase hq hp
    rw [Status.erase_eq_run hs]
    refine ⟨⟨up, .srch [rootBranch p₂ ū] []⟩, .query hq₂, ?_⟩
    simp only [Task.erase, Status.erase, hp, rootBranch_erase p p₂ ū hp₂]
  | @search H p ū ot Ξ Ξ' A hq hs' =>
    obtain ⟨p₂, hq₂, _⟩ := QForm.erase hq hp
    obtain ⟨Ξ₂, rfl, hΞ⟩ := Status.erase_eq_srch hs
    obtain ⟨Ξ₂', hs₂, hΞ'⟩ := sstep_erase hU hs' hΞ
    refine ⟨⟨up, .srch Ξ₂' A⟩, .search hq₂ hs₂, ?_⟩
    simp only [Task.erase, Status.erase, hp, hΞ']
  | @onceYes p ū Q r Ξ A θ hθ =>
    obtain ⟨a', Q₂, rfl, ha, hQ⟩ := Proc.erase_eq_act hp
    obtain ⟨p₂, rfl, _⟩ := Action.erase_eq_once ha
    obtain ⟨Ξ₂, rfl, hΞ⟩ := Status.erase_eq_srch hs
    obtain ⟨G₂, Ξ₂', rfl, hG, _⟩ := Stack.erase_eq_cons hΞ
    rw [Goal.erase_eq_nil hG]
    exact ⟨⟨Q₂.subst θ, .run⟩, .onceYes hθ, by simp [Task.erase, Status.erase, Proc.erase_subst, hQ]⟩
  | @ifYes p ū Q₁ Q₂ r Ξ A θ hθ =>
    obtain ⟨p₂, Q₁₂, Q₂₂, rfl, _, hQ₁, _⟩ := Proc.erase_eq_ite hp
    obtain ⟨Ξ₂, rfl, hΞ⟩ := Status.erase_eq_srch hs
    obtain ⟨G₂, Ξ₂', rfl, hG, _⟩ := Stack.erase_eq_cons hΞ
    rw [Goal.erase_eq_nil hG]
    exact ⟨⟨Q₁₂.subst θ, .run⟩, .ifYes hθ, by simp [Task.erase, Status.erase, Proc.erase_subst, hQ₁]⟩
  | @ifNo p ū Q₁ Q₂ A =>
    obtain ⟨p₂, Q₁₂, Q₂₂, rfl, _, _, hQ₂⟩ := Proc.erase_eq_ite hp
    obtain ⟨Ξ₂, rfl, hΞ⟩ := Status.erase_eq_srch hs
    cases Ξ₂ with
    | nil => exact ⟨⟨Q₂₂, .run⟩, .ifNo, by simp [Task.erase, Status.erase, hQ₂]⟩
    | cons => cases hΞ
  | @allAns d t p ū Q r Ξ A η hη =>
    obtain ⟨a', Q₂, rfl, ha, hQ⟩ := Proc.erase_eq_act hp
    obtain ⟨p₂, rfl, hp₂⟩ := Action.erase_eq_all ha
    obtain ⟨Ξ₂, rfl, hΞ⟩ := Status.erase_eq_srch hs
    obtain ⟨G₂, Ξ₂', rfl, hG, hΞ'⟩ := Stack.erase_eq_cons hΞ
    rw [Goal.erase_eq_nil hG]
    refine ⟨⟨.act (.all .dfs d t p₂ ū) Q₂, .srch Ξ₂' (A ++ [t.subst η])⟩, .allAns hη, ?_⟩
    simp [Task.erase, Status.erase, Proc.erase, Action.erase, hp₂, hQ, hΞ']
  | @allDone d t p ū Q A s θ h₁ h₂ =>
    obtain ⟨a', Q₂, rfl, ha, hQ⟩ := Proc.erase_eq_act hp
    obtain ⟨p₂, rfl, _⟩ := Action.erase_eq_all ha
    obtain ⟨Ξ₂, rfl, hΞ⟩ := Status.erase_eq_srch hs
    cases Ξ₂ with
    | nil =>
      exact ⟨⟨Q₂.subst θ, .run⟩, .allDone h₁ h₂,
        by simp [Task.erase, Status.erase, Proc.erase_subst, hQ]⟩
    | cons => cases hΞ
  | @bulkAll kd d t p ū Q s θ h₁ h₂ h₃ =>
    obtain ⟨a', Q₂, rfl, ha, hQ⟩ := Proc.erase_eq_act hp
    obtain ⟨p₂', rfl, hp₂⟩ := Action.erase_eq_all ha
    obtain ⟨p₂, rfl, hsym⟩ := PredSym.erase_eq_user hp₂
    rw [Status.erase_eq_run hs]
    refine ⟨⟨Q₂.subst θ, .run⟩, .bulkAll h₁ ?_ h₃, by simp [Task.erase, Status.erase, Proc.erase_subst, hQ]⟩
    rwa [hsym]

/-- **Lemma 10(d), errors.** An error raised by a task is raised by every task
with the same erasure. -/
theorem raises_erase {Φ : FStore} {t : Task} {e : Err} (h : Raises P Φ t e) {u : Task}
    (he : u.erase = t.erase) : Raises P Φ u e := by
  obtain ⟨up, us⟩ := u
  obtain ⟨hp, hs⟩ := Task.erase_eq he
  simp only at hp hs
  cases h with
  | unifyFail h₁ =>
    obtain ⟨a', Q₂, rfl, ha, _⟩ := Proc.erase_eq_act hp
    rw [Action.erase_eq_plain ha trivial, Status.erase_eq_run hs]
    exact .unifyFail h₁
  | waitErr h₁ =>
    obtain ⟨a', Q₂, rfl, ha, _⟩ := Proc.erase_eq_act hp
    rw [Action.erase_eq_plain ha trivial, Status.erase_eq_run hs]
    exact .waitErr h₁
  | onceNo =>
    obtain ⟨a', Q₂, rfl, ha, _⟩ := Proc.erase_eq_act hp
    obtain ⟨p₂, rfl, _⟩ := Action.erase_eq_once ha
    obtain ⟨Ξ₂, rfl, hΞ⟩ := Status.erase_eq_srch hs
    cases Ξ₂ with
    | nil => exact .onceNo
    | cons => cases hΞ
  | allFail h₁ h₂ =>
    obtain ⟨a', Q₂, rfl, ha, _⟩ := Proc.erase_eq_act hp
    obtain ⟨p₂, rfl, _⟩ := Action.erase_eq_all ha
    obtain ⟨Ξ₂, rfl, hΞ⟩ := Status.erase_eq_srch hs
    cases Ξ₂ with
    | nil => exact .allFail h₁ h₂
    | cons => cases hΞ
  | bulkFail h₁ h₂ h₃ =>
    obtain ⟨a', Q₂, rfl, ha, _⟩ := Proc.erase_eq_act hp
    obtain ⟨p₂', rfl, hp₂⟩ := Action.erase_eq_all ha
    obtain ⟨p₂, rfl, hsym⟩ := PredSym.erase_eq_user hp₂
    rw [Status.erase_eq_run hs]
    exact .bulkFail h₁ (by rwa [hsym]) h₃

/-! ### States -/

theorem State.erase_T {S₂ S : State} (he : S₂.erase = S.erase) (i : Ident) :
    (S₂.T i).map Task.erase = (S.T i).map Task.erase := by
  have := congrArg (fun S : State => S.T i) he
  simpa [State.erase] using this

theorem State.erase_Φ {S₂ S : State} (he : S₂.erase = S.erase) : S₂.Φ = S.Φ :=
  show (State.erase S₂).Φ = (State.erase S).Φ from congrArg State.Φ he

theorem State.erase_M {S₂ S : State} (he : S₂.erase = S.erase) : S₂.M = S.M :=
  show (State.erase S₂).M = (State.erase S).M from congrArg State.M he

theorem State.erase_some {S₂ S : State} (he : S₂.erase = S.erase) {i : Ident} {t : Task}
    (h : S.T i = some t) : ∃ u, S₂.T i = some u ∧ u.erase = t.erase := by
  have e := State.erase_T he i
  rw [h] at e
  cases h₂ : S₂.T i with
  | none => rw [h₂] at e; cases e
  | some u => rw [h₂] at e; exact ⟨u, rfl, Option.some.inj e⟩

theorem State.erase_none {S₂ S : State} (he : S₂.erase = S.erase) {i : Ident} :
    S₂.T i = none ↔ S.T i = none := by
  have e := State.erase_T he i
  constructor
  · intro h; rw [h] at e; cases h' : S.T i with
    | none => rfl
    | some _ => rw [h'] at e; cases e
  · intro h; rw [h] at e; cases h' : S₂.T i with
    | none => rfl
    | some _ => rw [h'] at e; cases e

theorem State.erase_mk {Φ : FStore} {M : MBoxes} {T₂ T : Tasks}
    (h : ∀ i, (T₂ i).map Task.erase = (T i).map Task.erase) :
    State.erase ⟨Φ, M, T₂⟩ = State.erase ⟨Φ, M, T⟩ := by
  simp only [State.erase, State.mk.injEq, true_and]
  exact funext h

theorem erase_setAt {T₂ T : Tasks} (h : ∀ i, (T₂ i).map Task.erase = (T i).map Task.erase)
    (n : Ident) {o₂ o : Option Task} (ho : o₂.map Task.erase = o.map Task.erase) :
    ∀ i, ((setAt T₂ n o₂) i).map Task.erase = ((setAt T n o) i).map Task.erase := by
  intro i
  by_cases hi : i = n
  · subst hi; simp only [setAt_same]; exact ho
  · simp only [setAt_other _ _ hi]; exact h i

/-- The `ν`-binders of the other tasks are the same in states with the same
erasure. -/
theorem others_erase {S₂ S : State} (he : S₂.erase = S.erase) (i : Ident) :
    (fun c => ∃ j tj, j ≠ i ∧ S₂.T j = some tj ∧ c ∈ tj.proc.bn) =
      (fun c => ∃ j tj, j ≠ i ∧ S.T j = some tj ∧ c ∈ tj.proc.bn) := by
  funext c
  apply propext
  constructor
  · rintro ⟨j, tj, hj, hT, hc⟩
    obtain ⟨u, hu, hue⟩ := State.erase_some he.symm hT
    exact ⟨j, u, hj, hu, by rw [Proc.bn_of_erase (Task.erase_eq hue).1]; exact hc⟩
  · rintro ⟨j, tj, hj, hT, hc⟩
    obtain ⟨u, hu, hue⟩ := State.erase_some he hT
    exact ⟨j, u, hj, hu, by rw [Proc.bn_of_erase (Task.erase_eq hue).1]; exact hc⟩

/-- **Lemma 10(d), a transition of a state.** A transition of a state is matched
by every state with the same erasure, with the same label and actor, and a
result with the same erasure. -/
theorem tstep_erase (hU : VariantsUniform P) (hV : ProcVariantsUniform P) {S : State}
    {ℓ : Label} {i : Ident} {S' : State} (h : TStep P S ℓ i S') {S₂ : State}
    (he : S₂.erase = S.erase) : ∃ S₂', TStep P S₂ ℓ i S₂' ∧ S₂'.erase = S'.erase := by
  have hT := State.erase_T he
  cases h with
  | @«local» _ t ℓ Φ' M' t' hi hl =>
    obtain ⟨u, hu, hue⟩ := State.erase_some he hi
    rw [← others_erase he i, ← State.erase_Φ he, ← State.erase_M he] at hl
    obtain ⟨u', hl₂, hu'⟩ := lstep_erase hU hV hl hue
    refine ⟨⟨Φ', M', setAt S₂.T i (some u')⟩, .local hu hl₂, ?_⟩
    exact State.erase_mk (erase_setAt hT i (by simp [hu']))
  | done hi =>
    obtain ⟨u, hu, hue⟩ := State.erase_some he hi
    obtain ⟨hp, hs⟩ := Task.erase_eq hue
    obtain ⟨up, us⟩ := u
    simp only at hp hs
    have e₁ : up = .nil := Proc.erase_eq_nil hp
    have e₂ : us = .run := Status.erase_eq_run hs
    subst e₁ e₂
    refine ⟨⟨S₂.Φ, S₂.M, setAt S₂.T i none⟩, .done hu, ?_⟩
    rw [State.erase_Φ he, State.erase_M he]
    exact State.erase_mk (erase_setAt hT i rfl)
  | @par _ j k Q₁ Q₂ hi hj hk hjk =>
    obtain ⟨u, hu, hue⟩ := State.erase_some he hi
    obtain ⟨hp, hs⟩ := Task.erase_eq hue
    obtain ⟨up, us⟩ := u
    simp only at hp hs
    obtain ⟨Q₁₂, Q₂₂, rfl, h₁, h₂⟩ := Proc.erase_eq_par hp
    have e₂ : us = .run := Status.erase_eq_run hs
    subst e₂
    refine ⟨_, .par hu ((State.erase_none he).2 hj) ((State.erase_none he).2 hk) hjk, ?_⟩
    rw [State.erase_Φ he, State.erase_M he]
    refine State.erase_mk (erase_setAt (erase_setAt (erase_setAt hT i rfl) j ?_) k ?_)
    · simp [Task.erase, Status.erase, h₁]
    · simp [Task.erase, Status.erase, h₂]
  | @spawn _ j q es Q hi hj =>
    obtain ⟨u, hu, hue⟩ := State.erase_some he hi
    obtain ⟨hp, hs⟩ := Task.erase_eq hue
    obtain ⟨up, us⟩ := u
    simp only at hp hs
    obtain ⟨a', Q₂, rfl, ha, hQ⟩ := Proc.erase_eq_act hp
    obtain ⟨q₂, rfl, hq⟩ := Action.erase_eq_spawn ha
    have e₂ : us = .run := Status.erase_eq_run hs
    subst e₂
    refine ⟨_, .spawn hu ((State.erase_none he).2 hj), ?_⟩
    rw [State.erase_Φ he, State.erase_M he]
    refine State.erase_mk (erase_setAt (erase_setAt hT i ?_) j ?_)
    · simp [Task.erase, Status.erase, hQ]
    · simp [Task.erase, Status.erase, Proc.erase, Action.erase, Ref.erase, hq]
  | @error _ t e hi hr =>
    obtain ⟨u, hu, hue⟩ := State.erase_some he hi
    refine ⟨⟨poison S₂.Φ u.proc e, S₂.M, setAt S₂.T i none⟩,
      .error hu (by rw [State.erase_Φ he]; exact raises_erase hr hue), ?_⟩
    have hpo : poison S₂.Φ u.proc e = poison S.Φ t.proc e := by
      unfold poison
      rw [State.erase_Φ he, Proc.fcaps_of_erase (Task.erase_eq hue).1]
    rw [hpo, State.erase_M he]
    exact State.erase_mk (erase_setAt hT i rfl)

/-- **Lemma 10(d), a step.** A step of a state, a transition of a task or the
halt `⊥`, is matched by every state with the same erasure. -/
theorem step_erase (hU : VariantsUniform P) (hV : ProcVariantsUniform P) {S : State}
    {ℓ : Label} {o : Option State} (h : Step P S ℓ o) {S₂ : State} (he : S₂.erase = S.erase) :
    ∃ o₂, Step P S₂ ℓ o₂ ∧ o₂.map State.erase = o.map State.erase := by
  cases h with
  | task ht =>
    obtain ⟨S₂', ht₂, hS⟩ := tstep_erase hU hV ht he
    exact ⟨some S₂', .task ht₂, by simp [hS]⟩
  | haltOk hall =>
    exact ⟨none, .haltOk fun i => (State.erase_none he).2 (hall i), rfl⟩
  | haltDead hsome hno =>
    refine ⟨none, .haltDead ?_ ?_, rfl⟩
    · obtain ⟨i, hi⟩ := hsome
      exact ⟨i, fun h₂ => hi ((State.erase_none he).1 h₂)⟩
    · rintro ⟨ℓ', i, S', ht⟩
      obtain ⟨S'', ht', _⟩ := tstep_erase hU hV ht he.symm
      exact hno ⟨ℓ', i, S'', ht'⟩

/-! ### Executions -/

/-- A finite execution from `S` with the labels `ls`, ending in a state or in
`⊥` (`none`). -/
inductive Exec (P : Program) : State → List Label → Option State → Prop where
  | nil {S : State} : Exec P S [] (some S)
  | halt {S : State} {ℓ : Label} : Step P S ℓ none → Exec P S [ℓ] none
  | cons {S S' : State} {ℓ : Label} {ls : List Label} {o : Option State} :
      Step P S ℓ (some S') → Exec P S' ls o → Exec P S (ℓ :: ls) o

/-- **Lemma 10(d), executions.** Every finite execution from a state is matched
by one from every state with the same erasure, with the same labels. -/
theorem exec_erase (hU : VariantsUniform P) (hV : ProcVariantsUniform P) {S : State}
    {ls : List Label} {o : Option State} (h : Exec P S ls o) :
    ∀ {S₂ : State}, S₂.erase = S.erase →
      ∃ o₂, Exec P S₂ ls o₂ ∧ o₂.map State.erase = o.map State.erase := by
  induction h with
  | nil => intro S₂ he; exact ⟨some S₂, .nil, by simp [he]⟩
  | halt hs =>
    intro S₂ he
    obtain ⟨o₂, hs₂, ho⟩ := step_erase hU hV hs he
    cases o₂ with
    | none => exact ⟨none, .halt hs₂, rfl⟩
    | some _ => cases ho
  | cons hs _ ih =>
    intro S₂ he
    obtain ⟨o₂, hs₂, ho⟩ := step_erase hU hV hs he
    cases o₂ with
    | none => cases ho
    | some S₂' =>
      obtain ⟨o₃, he₃, ho₃⟩ := ih (Option.some.inj ho)
      exact ⟨o₃, .cons hs₂ he₃, ho₃⟩

/-- **Lemma 10(d).** The traces of a program do not depend on the instance at
which its initial process is typed: from the initial process at two instances
the same label sequences are executions. The variants of predicates and
procedures are assumed to differ between instances only in written types and
instances (`VariantsUniform`, `ProcVariantsUniform`), as variants `Gσ` and
`Bσ` do (`Goal.erase_tsubst`, `Proc.erase_tsubst`). -/
theorem lemma10_d (hU : VariantsUniform P) (hV : ProcVariantsUniform P) (Φ : FStore)
    (M : MBoxes) (P₀ : Proc) (σ σ' : Inst) {ls : List Label} {o : Option State}
    (h : Exec P ⟨Φ, M, setAt (fun _ => none) 0 (some ⟨P₀.tsubst σ, .run⟩)⟩ ls o) :
    ∃ o', Exec P ⟨Φ, M, setAt (fun _ => none) 0 (some ⟨P₀.tsubst σ', .run⟩)⟩ ls o' ∧
      o'.map State.erase = o.map State.erase := by
  refine exec_erase hU hV h (State.erase_mk fun i => ?_)
  by_cases hi : i = 0
  · subst hi
    simp [setAt_same, Task.erase, Status.erase, Proc.erase_tsubst]
  · simp [setAt_other _ _ hi]

end StreamLog
