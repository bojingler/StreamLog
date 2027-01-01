/-
StreamLog v0.13.14, §3: **all traces of a program.**

Whoever explores a program hands over an `Atlas`: how each state came about, and where each step leads, with the maps of names between the
state that the step gives and the one that was there already. `tracesF` computes every state anew (`stepF`) and compares: each task of each
state sleeps, or its step leads to a state of the atlas; a send that could go either way is tried both ways. If all this holds, it says which
traces there are, and these are **exactly the traces that the specification allows**, of those without an input (`traces_exact`).

One direction is that of the checker of runs: each state of the atlas is reached. The other rests on `Twins'.step`, that a task has only one
step up to names: so the steps that the functions find stand for all steps of the rules.
-/
import StreamLog.Asleep13

namespace StreamLog

/-! ### The functions -/

/-- Where a step leads: the number of the state, and the maps to it. -/
structure Edge where
  to : Nat
  guide : Guide

/-- What is handed over: for each state but the first, the earlier one that it comes from and the choice; and for each state and task,
with and without `gone`, where the step leads. -/
structure Atlas where
  origins : List (Nat × Choice)
  edge : Nat → Ident → Bool → Option Edge

def seenLabels (ℓ : Label13) : List Label13 := [ℓ].filter Label13.visible

/-- The states, each with what the run has shown on the way to it. -/
abbrev Charted := Array (FState × List Label13)

def chartF (P : Program) (σ : Setting) : List (Nat × Choice) → Charted → Option Charted
  | [], l => some l
  | (p, ch) :: os, l =>
    match l[p]? with
    | some (S, T) =>
      match stepF P σ S ch with
      | some (ℓ, U) => chartF P σ os (l.push (U, T ++ seenLabels ℓ))
      | none => none
    | none => none

def Label13.isInp : Label13 → Bool
  | .inp _ _ => true
  | _ => false

def leadsTo (ps : List TParam) (exts : List Name) (l : Charted) (T : List Label13) (r : Label13 × FState) : Option Edge → Bool
  | some e =>
    match l[e.to]? with
    | some (S', T') => !r.1.isInp && decide (T' = T ++ seenLabels r.1) && r.2.alike ps exts e.guide S'
    | none => false
  | none => false

/-- A negated call or an aggregate that comes next in the search gets no names but those of the environment. -/
def tameB (D : Decls) (t : Task) : Bool :=
  match t.st with
  | .srch ((_, .neg _ ū _) :: _) _ | .srch ((_, .agg _ _ _ _ ū _) :: _) _ => (Term.namesL ū).all (fun n => (D.ext n).isSome)
  | _ => true

/-- The task sleeps, or its step leads to a state that is there, in both ways if it can go two. -/
def coveredF (P : Program) (σ : Setting) (ps : List TParam) (exts : List Name) (l : Charted) (edge : Bool → Option Edge) (S : FState)
    (R : List Name) (T : List Label13) (i : Ident) (t : Task) : Bool :=
  tameB P.D t &&
  (S.asleep R i t ||
    ((match stepF P σ S { task := i } with
      | some r => leadsTo ps exts l T r (edge false)
      | none => false) &&
     (match stepF P σ S { task := i, gone := true } with
      | some r => leadsTo ps exts l T r (edge true)
      | none => (raisesF σ.rank S R t).isNone)))

def stateOk (P : Program) (σ : Setting) (ps : List TParam) (exts : List Name) (l : Charted) (edge : Ident → Bool → Option Edge) (S : FState)
    (T : List Label13) : Bool :=
  match S.reachF with
  | some R => (S.T.map Prod.fst).all (fun i =>
      match S.T.lookup i with
      | some t => coveredF P σ ps exts l (edge i) S R T i t
      | none => true)
  | none => false

/-- **The traces of the program from `P₀`**, if the atlas is complete. -/
def tracesF (P : Program) (σ : Setting) (P₀ : Proc) (ps : List TParam) (exts : List Name) (A : Atlas) : Option (List (List Label13 × End)) :=
  match chartF P σ A.origins #[(FState.initial P₀, [])] with
  | some l =>
    if (List.range l.size).all (fun k => match l[k]? with | some p => stateOk P σ ps exts l (A.edge k) p.1 p.2 | none => true) then
      some (l.toList.filterMap (fun p => p.1.endsF.map (fun e => (p.2, e))))
    else none
  | none => none

/-! ### Small facts about the rules -/

theorem Twins'.symm {P : Program} {Δ Δ' : NCtx} {S S' : State13} {Pis Pis' : Ident → PCtx} {d : Maps} (H : Twins' P Δ Δ' S S' Pis Pis' d) :
    Twins' P Δ' Δ S' S Pis' Pis d.inv :=
  { ok := H.ok, left := H.right, right := H.left, iso := H.iso.symm, external := H.external, endsL := H.endsR, endsR := H.endsL }

section Rules

variable {P : Program} {S S' : State13}

theorem TStep13.actor {ℓ : Label13} {i : Ident} {U : State13} (h : TStep13 P S ℓ i U) : ∃ t, S.T i = some t := by
  obtain ⟨_, h, _⟩ := h
  cases h with
  | «local» hi | done hi | par hi | spawn hi | group hi | error hi | caught hi | wakeDoomed hi | kill hi => exact ⟨_, hi⟩

/-- What raises an error is no end, no `|`, no `spawn` and no `group`. -/
theorem Raises13.form {t : Task} {e : Err} (h : Raises13 P S t e) : t.proc ≠ .nil ∧ (∀ Q₁ Q₂, t.proc ≠ .par Q₁ Q₂) ∧
    (∀ q es Q, t.proc ≠ .act (.spawn q es) Q) ∧ ∀ w q es Q, t.proc ≠ .act (.group w q es) Q := by
  have view : ∀ {Q₀ : Proc}, ((∃ a, Q₀.sendView = some a) ∨ ∃ a, Q₀.recvView = some a) → Q₀ ≠ .nil ∧ (∀ Q₁ Q₂, Q₀ ≠ .par Q₁ Q₂) ∧
      (∀ q es Q, Q₀ ≠ .act (.spawn q es) Q) ∧ ∀ w q es Q, Q₀ ≠ .act (.group w q es) Q := by
    intro Q₀ h
    refine ⟨?_, fun _ _ => ?_, fun _ _ _ => ?_, fun _ _ _ _ => ?_⟩ <;> intro e <;> subst e <;>
      rcases h with ⟨_, h⟩ | ⟨_, h⟩ <;> cases h
  cases h with
  | sendGone hv => exact view (.inl ⟨_, hv⟩)
  | recvEnd hv | recvEndErr hv => exact view (.inr ⟨_, hv⟩)
  | _ => exact ⟨fun e => by (cases e), fun _ _ e => by (cases e), fun _ _ _ e => by (cases e), fun _ _ _ _ e => by (cases e)⟩

/-- A step with the label of an error is one of a task that raises it. -/
theorem TStep13.raised {ℓ : Label13} {i : Ident} {U : State13} (h : TStep13 P S ℓ i U) (he : ℓ.isErr = true) {t : Task} (hi : S.T i = some t) :
    ¬ Doomed S i ∧ ∃ e, Raises13 P S t e := by
  obtain ⟨_, h, _⟩ := h
  cases h with
  | «local» _ _ hl => cases hl <;> cases he
  | error ht hd hr _ => rw [hi] at ht; cases ht; exact ⟨hd, _, hr⟩
  | caught ht hd hr _ => rw [hi] at ht; cases ht; exact ⟨hd, _, hr⟩
  | _ => cases he

/-- A step without it, of a task that raises an error in the other state, is one by a rule of this task alone. -/
theorem TStep13.goes {ℓ : Label13} {i : Ident} {U : State13} (h : TStep13 P S ℓ i U) (he : ℓ.isErr = false) {t t' : Task}
    (hi : S.T i = some t) (hd : ¬ Doomed S i) {ν : Ren} (hs : t.Same ν t') {e : Err} (hr : Raises13 P S' t' e) :
    ∃ o Φ M t₂, LStep13 P S o t ℓ Φ M t₂ := by
  obtain ⟨ρ, β, _, hp, hst⟩ := hs
  obtain ⟨_, h, _⟩ := h
  cases h with
  | «local» ht _ hl => rw [hi] at ht; cases ht; exact ⟨_, _, _, _, hl⟩
  | error | caught => cases he
  | wakeDoomed _ _ hd' | kill _ _ hd' => exact (hd hd').elim
  | done ht _ => rw [hi] at ht; cases ht; exact (hr.form.1 hp).elim
  | par ht _ _ _ _ => rw [hi] at ht; cases ht; exact (hr.form.2.1 _ _ hp).elim
  | spawn ht _ _ => rw [hi] at ht; cases ht; exact (hr.form.2.2.1 _ _ _ hp).elim
  | group ht _ _ _ => rw [hi] at ht; cases ht; exact (hr.form.2.2.2 _ _ _ _ hp).elim

theorem tameB_sound {D : Decls} {t : Task} (h : tameB D t = true) : t.Tame D := by
  intro Ξ A e b hb
  obtain ⟨r, G⟩ := b
  cases Ξ with
  | nil => cases hb
  | cons c R =>
    cases hb
    unfold tameB at h
    rw [e] at h
    cases G with
    | neg _ ū _ => exact fun n hn => Option.isSome_iff_ne_none.mp (List.all_eq_true.mp h n hn)
    | agg _ _ _ _ ū _ => exact fun n hn => Option.isSome_iff_ne_none.mp (List.all_eq_true.mp h n hn)
    | _ => trivial

theorem Goal.Tame.of_ren {D : Decls} {π ν : Ren} {G : Goal} (hext : ∀ n, D.ext (ν.f n) ≠ none → D.ext n ≠ none) (h : (G.ren π ν).Tame D) :
    G.Tame D := by
  have key : ∀ ū : List Term, (∀ n, n ∈ Term.namesL (ū.map (Term.ren π ν)) → D.ext n ≠ none) → ∀ n, n ∈ Term.namesL ū → D.ext n ≠ none :=
    fun ū h n hn => hext n (h _ (by rw [Term.namesL_map_ren]; exact List.mem_map_of_mem hn))
  cases G with
  | neg _ ū _ => exact key ū h
  | agg _ _ _ _ ū _ => exact key ū h
  | _ => trivial

/-- Whether the next goal of a search is tame does not depend on names. -/
theorem Iso.tame {d : Maps} (h : Iso P.D d S S') {t t' : Task} (hs : t.Same d.ν t') (ht : t'.Tame P.D) : t.Tame P.D := by
  intro Ξ A e b hb
  obtain ⟨Q, s⟩ := t
  obtain ⟨Q', s'⟩ := t'
  obtain ⟨ρ, β, _, _, hst⟩ := hs
  have e : s = .srch Ξ A := e
  subst e
  cases s' with
  | run | waitf _ | waitc _ | blk _ => exact hst.elim
  | srch Ξ' A' =>
    obtain ⟨hΞ, _⟩ := hst
    cases Ξ with
    | nil => cases hb
    | cons c R =>
      cases hb
      cases Ξ' with
      | nil => exact hΞ.elim
      | cons c' R' =>
        obtain ⟨⟨π, e⟩, _⟩ := hΞ
        have := ht _ _ rfl c' rfl
        rw [e] at this
        refine Goal.Tame.of_ren (π := π) (ν := d.ν) (fun n hn => ?_) this
        have hx := h.symm.ext _ hn
        rw [d.inv_ν] at hx
        rw [← hx] at hn; exact hn

/-- A task that is doomed gives no error. -/
theorem TStep13.doomed {ℓ : Label13} {i : Ident} {U : State13} (h : TStep13 P S ℓ i U) (hd : Doomed S i) : ℓ.isErr = false := by
  obtain ⟨_, h, _⟩ := h
  cases h with
  | «local» _ hn | done _ hn | par _ hn | spawn _ hn | group _ hn | error _ hn | caught _ hn => exact (hn hd).elim
  | wakeDoomed | kill => rfl

end Rules

/-! ### Asleep, as computed -/

theorem asleepF_sound {F : FState} {R : List Name} (hR : F.reachF = some R) {i : Ident} {t : Task} (_ : F.den.T i = some t)
    (ha : F.asleep R i t = true) : AsleepAt F.den i t.st := by
  unfold FState.asleep at ha
  rw [Bool.and_eq_true, Bool.not_eq_true'] at ha
  refine ⟨fun hd => (by rw [(F.doomedF_iff i).mpr hd] at ha; cases ha.1), ?_⟩
  have ha := ha.2
  cases hst : t.st with
  | waitf φ =>
    intro g hg
    have hg' : F.Φ.lookup φ = some g := hg
    simp only [hst, hg'] at ha
    cases g with
    | unbound => rfl
    | val _ => cases ha
    | err _ => cases ha
  | waitc c =>
    intro mb hm
    have hm' : F.M.lookup c = some mb := hm
    simp only [hst, hm', Bool.and_eq_true, List.isEmpty_iff, Bool.not_eq_true'] at ha
    exact ⟨ha.1, not_closed hR ha.2⟩
  | blk c =>
    intro mb hm
    have hm' : F.M.lookup c = some mb := hm
    simp only [hst, hm', Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at ha
    exact ⟨ha.1, not_abandoned hR ha.2⟩
  | run => rw [hst] at ha; cases ha
  | srch _ _ => rw [hst] at ha; cases ha

/-! ### What the computed step says of itself -/

section Computed

variable {P : Program} {σ : Setting} {F : FState} {R : List Name}

theorem errorF_isErr {i : Ident} {t : Task} {e : Err} {r : Label13 × FState} (h : errorF F i t e = some r) : r.1.isErr = true := by
  unfold errorF at h
  split at h
  · cases h; rfl
  · obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.mp h; rfl

theorem stepF_rule {ch : Choice} {ℓ : Label13} {U : FState} (h : stepF P σ F ch = some (ℓ, U)) : ∃ U₁, ruleF P σ F ch = some (ℓ, U₁) := by
  unfold stepF at h
  split at h
  · rename_i ℓ₁ S₁ hr
    obtain ⟨_, _, e⟩ := Option.map_eq_some_iff.mp h
    cases e
    exact ⟨_, hr⟩
  · cases h

/-- With `gone`, a task whose group has no mark raises an error or does nothing. -/
theorem stepF_gone (hR : F.reachF = some R) {i : Ident} {t : Task} (hi : F.T.lookup i = some t) (hd : ¬ Doomed F.den i) {ℓ : Label13} {U : FState}
    (h : stepF P σ F { task := i, gone := true } = some (ℓ, U)) : ℓ.isErr = true := by
  obtain ⟨U₁, h⟩ := stepF_rule h
  have hd' : F.doomedF i = false := by
    cases e : F.doomedF i with
    | false => rfl
    | true => exact (hd ((F.doomedF_iff i).mp e)).elim
  simp only [ruleF, ruleAt, hi, hR, hd', ite_true, Bool.false_eq_true, ite_false] at h
  split at h
  · cases h
  · obtain ⟨e, _, h⟩ := Option.bind_eq_some_iff.mp h
    exact errorF_isErr h

/-- Without it, a send that can go on does. -/
theorem stepF_send (hR : F.reachF = some R) {i : Ident} {Q₀ Q : Proc} {k u : Term} {ws : List Cap} (hv : Q₀.sendView = some (k, u, ws, Q))
    (hi : F.T.lookup i = some ⟨Q₀, .run⟩) (hd : ¬ Doomed F.den i) (hs : sendF P F R Q₀ k u ws Q ≠ none) {ℓ : Label13} {U : FState}
    (h : stepF P σ F { task := i } = some (ℓ, U)) : ℓ.isErr = false := by
  obtain ⟨U₁, h⟩ := stepF_rule h
  have hd' : F.doomedF i = false := by
    cases e : F.doomedF i with
    | false => rfl
    | true => exact (hd ((F.doomedF_iff i).mp e)).elim
  obtain ⟨⟨ℓ₁, Φ₁, M₁, t₁⟩, ho⟩ := Option.ne_none_iff_exists'.mp hs
  have hl : ℓ₁.isErr = false := by
    unfold sendF at ho
    split at ho
    · split at ho
      · split at ho
        · split at ho
          · obtain ⟨_, _, e⟩ := Option.map_eq_some_iff.mp ho; cases e; rfl
          · cases ho
        · split at ho
          · cases ho; rfl
          · cases ho
      · split at ho
        · cases ho; rfl
        · cases ho
    · cases ho
  unfold Proc.sendView at hv
  split at hv <;> cases hv <;>
  · simp only [ruleF, ruleAt, hi, hR, hd', Bool.false_eq_true, ite_false, localF, runF, ho] at h
    split at h
    · cases h
    · cases h; exact hl

end Computed

/-! ### What is reached -/

theorem Steps13.snoc {P : Program} {S S' U : State13} {ls : List Label13} {ℓ : Label13} (h : Steps13 P S ls S') (hs : Step13 P S' ℓ (some U)) :
    Steps13 P S (ls ++ [ℓ]) U := by
  induction h with
  | nil => exact .cons hs .nil
  | cons h₁ _ ih => exact .cons h₁ (ih hs)

section Exact

variable {P : Program} {cls : Sym → List (List Var × Goal)} {lev : Sym → Nat} {P₀ : Proc} {ps : List TParam}

/-- What is known of a state that the program reaches. -/
structure Reached (P : Program) (cls : Sym → List (List Var × Goal)) (lev : Sym → Nat) (P₀ : Proc) (ps : List TParam) (S : State13)
    (T : List Label13) : Prop where
  steps : ∃ ls, Steps13 (P.spec cls lev) (State13.initial P₀ 0) ls S ∧ ls.filter Label13.visible = T
  typed : ∃ Δ, WTS13 (P.spec cls lev) Δ S
  ends : S.EndsApart
  inst : S.InstOn ps

theorem fixed_spec (hP : P.Standing13 cls lev) : (P.spec cls lev).Fixed cls := 
  ⟨hP.preds, hP.procs, hP.interp, fun τ => ⟨(hP.order τ).irrefl, (hP.order τ).trans, (hP.order τ).total⟩⟩

theorem Reached.step (hP : P.Standing13 cls lev) (hI : P.InstOn cls ps) {S U : State13} {T : List Label13} {ℓ : Label13} {i : Ident}
    (h : Reached P cls lev P₀ ps S T) (hs : TStep13 (P.spec cls lev) S ℓ i U) : Reached P cls lev P₀ ps U (T ++ seenLabels ℓ) := by
  obtain ⟨ls, hls, rfl⟩ := h.steps
  obtain ⟨Δ, hw⟩ := h.typed
  obtain ⟨Δ', _, hw'⟩ := theorem1_v13 hP.toCore13 hw hs
  exact ⟨⟨_, hls.snoc (.task hs), List.filter_append ..⟩, ⟨Δ', hw'⟩, tstep_ends hs h.ends,
    step13_instOn (P := P.spec cls lev) (fixed_spec hP) ⟨hI.pred, hI.proc⟩ hs h.inst⟩

theorem Reached.twins (hP : P.Standing13 cls lev) {S S' : State13} {T T' : List Label13} {d : Maps} (h : Reached P cls lev P₀ ps S T)
    (h' : Reached P cls lev P₀ ps S' T') (hi : Iso P.D d S S') : ∃ Δ Δ' Pis Pis', Twins' (P.spec cls lev) Δ Δ' S S' Pis Pis' d := by
  obtain ⟨Δ, ⟨Pis, hw, _⟩, _⟩ := h.typed
  obtain ⟨Δ', ⟨Pis', hw', _⟩, _⟩ := h'.typed
  exact ⟨Δ, Δ', Pis, Pis', ⟨⟨hP.wf.ok.ok, hw.toWTW13U, hw'.toWTW13U, hi, hP.external⟩, h.ends, h'.ends⟩⟩

/-- A computed step from a state that is reached is one of the rules. -/
theorem Reached.computed (hP : P.Standing13 cls lev) {σ : Setting} (hσ : ∀ Δ, σ.Ok (P.spec cls lev) Δ) {F U : FState} {T : List Label13}
    (h : Reached P cls lev P₀ ps F.den T) {ch : Choice} {ℓ : Label13} (hs : stepF P σ F ch = some (ℓ, U)) :
    TStep13 (P.spec cls lev) F.den ℓ ch.task U.den := by
  obtain ⟨Δ, hw⟩ := h.typed
  rw [← stepF_spec (cls := cls) (ℓ := lev)] at hs
  unfold stepF at hs
  split at hs
  · rename_i ℓ₁ S₁ hr
    obtain ⟨S₂, hset, e⟩ := Option.map_eq_some_iff.mp hs
    cases e
    exact ⟨S₁.den, ruleF_sound hP.wf.ok.ok (hσ Δ) (fun i t ht => taskOk_of_typed hP hw ht) hr, FState.settleF_den hset⟩
  · cases hs

/-- **Every state of the chart is reached**, with what the run has shown. -/
theorem chartF_reached (hP : P.Standing13 cls lev) {σ : Setting} (hσ : ∀ Δ, σ.Ok (P.spec cls lev) Δ) (hI : P.InstOn cls ps) :
    ∀ (os : List (Nat × Choice)) (l l' : Charted), (∀ (k : Nat) (p : FState × List Label13), l[k]? = some p → Reached P cls lev P₀ ps p.1.den p.2) →
      chartF P σ os l = some l' → (∀ (k : Nat) (p : FState × List Label13), l'[k]? = some p → Reached P cls lev P₀ ps p.1.den p.2) ∧ ∀ p, l[0]? = some p → l'[0]? = some p
  | [], l, l', h, e => by cases e; exact ⟨h, fun _ h => h⟩
  | (p, ch) :: os, l, l', h, e => by
    unfold chartF at e
    split at e
    · rename_i S T hp
      split at e
      · rename_i ℓ U hs
        obtain ⟨h₁, h₂⟩ := chartF_reached hP hσ hI os _ l' (by
          intro k q hk
          rw [Array.getElem?_push] at hk
          split at hk
          · cases hk; exact (h p _ hp).step hP hI ((h p _ hp).computed hP hσ hs)
          · exact h k q hk) e
        refine ⟨h₁, fun q hq => h₂ q ?_⟩
        rw [Array.getElem?_push]
        split
        · rename_i h0
          have : l[0]? = none := Array.getElem?_eq_none (by omega)
          rw [this] at hq; cases hq
        · exact hq
      · cases e
    · cases e

/-! ### No step leads out of the chart -/

variable {σ : Setting} {exts : List Name} {l : Charted}

theorem leadsTo_sound (hext : ∀ n, P.D.ext n ≠ none → n ∈ exts) {T : List Label13} {r : Label13 × FState} {e : Option Edge}
    (h : leadsTo ps exts l T r e = true) (hl : ∀ (k : Nat) (p : FState × List Label13), l[k]? = some p → Reached P cls lev P₀ ps p.1.den p.2) (hr : r.2.den.InstOn ps) :
    (∀ c v, r.1 ≠ .inp c v) ∧ ∃ (k : Nat) (S' : FState) (d : Maps), l[k]? = some (S', T ++ seenLabels r.1) ∧ Iso P.D d r.2.den S'.den := by
  unfold leadsTo at h
  split at h
  · rename_i e
    split at h
    · rename_i S' T' hk
      simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at h
      obtain ⟨⟨hi, rfl⟩, ha⟩ := h
      exact ⟨fun c v e => (by rw [e] at hi; cases hi), _, S', _, hk, FState.alike_sound hext ha hr (hl _ _ hk).inst⟩
    · cases h
  · cases h

/-- **A step of the rules, from a state that is the same up to names as one of the chart, leads to one that is, too.** -/
theorem step_covered (hP : P.Standing13 cls lev) (hσ : ∀ Δ, σ.Ok (P.spec cls lev) Δ) (hI : P.InstOn cls ps)
    (hext : ∀ n, P.D.ext n ≠ none → n ∈ exts) (hl : ∀ (k : Nat) (p : FState × List Label13), l[k]? = some p → Reached P cls lev P₀ ps p.1.den p.2) {S U : State13}
    {T T' : List Label13} {F : FState} {d : Maps} (hS : Reached P cls lev P₀ ps S T') (hF : Reached P cls lev P₀ ps F.den T)
    (hiso : Iso P.D d S F.den) {edge : Ident → Bool → Option Edge} (hok : stateOk P σ ps exts l edge F T = true) {ℓ : Label13} {i : Ident}
    (hs : TStep13 (P.spec cls lev) S ℓ i U) (hin : ∀ c v, ℓ ≠ .inp c v) :
    ∃ (k : Nat) (F' : FState) (d' : Maps), l[k]? = some (F', T ++ seenLabels ℓ) ∧ Iso P.D d' U F'.den := by
  obtain ⟨t, hi⟩ := hs.actor
  obtain ⟨t', hi', hsame⟩ := hiso.T_some hi
  obtain ⟨Δ, Δ', Pis, Pis', H⟩ := hS.twins hP hF hiso
  have hi'' : F.T.lookup (d.π.f i) = some t' := hi'
  -- what the check says of each task
  unfold stateOk at hok
  split at hok
  case h_2 => cases hok
  rename_i R hR
  have task : ∀ j u, F.T.lookup j = some u → coveredF P σ ps exts l (edge j) F R T j u = true := by
    intro j u hj
    have := List.all_eq_true.mp hok j (key_of_lookup hj)
    rw [hj] at this; exact this
  have tame : ∀ j u, S.T j = some u → u.Tame P.D := by
    intro j u hj
    obtain ⟨u', hj', hu⟩ := hiso.T_some hj
    have := task _ u' hj'
    unfold coveredF at this
    rw [Bool.and_eq_true] at this
    exact hiso.tame hu (tameB_sound this.1)
  have hcov := task _ _ hi''
  unfold coveredF at hcov
  rw [Bool.and_eq_true, Bool.or_eq_true] at hcov
  rcases hcov.2 with ha | ha
  · -- the task sleeps, so it has no step
    exfalso
    have hsl := asleepF_sound hR hi' ha
    have := hiso.symm.asleep hi' (t' := t) (by rw [show d.inv.π.f (d.π.f i) = i from d.π.gf i]; exact hi) hsl
    rw [show d.inv.π.f (d.π.f i) = i from d.π.gf i] at this
    exact this.no_step hi ⟨_, _, hs⟩
  rw [Bool.and_eq_true] at ha
  obtain ⟨ha, hb⟩ := ha
  split at ha
  case h_2 => cases ha
  rename_i r hr
  obtain ⟨ℓ₁, U₁⟩ := r
  have hstep := hF.computed hP hσ hr
  -- a computed step with the same kind of label is the one
  have done : ∀ {ℓ₂ : Label13} {U₂ : FState} {e : Option Edge}, TStep13 (P.spec cls lev) F.den ℓ₂ (d.π.f i) U₂.den → ℓ.isErr = ℓ₂.isErr →
      leadsTo ps exts l T (ℓ₂, U₂) e = true → ∃ (k : Nat) (F' : FState) (d' : Maps), l[k]? = some (F', T ++ seenLabels ℓ) ∧ Iso P.D d' U F'.den := by
    intro ℓ₂ U₂ e h₂ hk hlead
    obtain ⟨hin', k, F', d', hk', hiso'⟩ := leadsTo_sound hext hlead hl (hF.step hP hI h₂).inst
    obtain ⟨rfl, d'', h''⟩ := H.step (fixed_spec hP) tame hs h₂ hk hin hin'
    exact ⟨k, F', _, hk', h''.trans hiso'⟩
  by_cases hk : ℓ.isErr = ℓ₁.isErr
  · exact done hstep hk ha
  -- otherwise it is a send that could go either way
  have hnd : ¬ Doomed S i := by
    intro hd
    have h₁ := hs.doomed hd
    have h₂ := hstep.doomed ((hiso.doomed_iff hi).mpr hd)
    exact hk (h₁.trans h₂.symm)
  have hnd' : ¬ Doomed F.den (d.π.f i) := fun hd => hnd ((hiso.doomed_iff hi).mp hd)
  have hin₁ : ∀ c v, ℓ₁ ≠ .inp c v := (leadsTo_sound hext ha hl (hF.step hP hI hstep).inst).1
  obtain ⟨W, st⟩ := t
  obtain ⟨W', st'⟩ := t'
  cases he : ℓ.isErr with
  | false =>
    -- the rule goes on, and the function says that the send fails
    exfalso
    have he₁ : ℓ₁.isErr = true := by
      cases h : ℓ₁.isErr with
      | true => rfl
      | false => exact (hk (he.trans h.symm)).elim
    obtain ⟨_, e, hraise⟩ := hstep.raised he₁ hi'
    obtain ⟨o, Φ, M, t₂, hloc⟩ := hs.goes he hi hnd hsame hraise
    obtain ⟨hrun, ⟨⟨k, u, ws, Q⟩, hv⟩⟩ := H.only_send (fixed_spec hP) hi hsame hloc hin hraise
    have hrun : st = .run := hrun
    subst hrun
    obtain ⟨ρ, β, hβ, hp, hst⟩ := hsame
    cases st' <;> first | exact hst.elim | skip
    have hp : W' = W.ren ρ β := hp
    subst hp
    have hv' : (W.ren ρ β).sendView = some (k.ren ρ β, u.ren ρ β, ws.map (Cap.ren ρ β), Q.ren ρ β) := by
      rw [Proc.sendView_ren₂, show W.sendView = _ from hv]; rfl
    have hc := H.send_computed hR (ρ := ρ) hβ hv hloc
    rw [stepF_send (P := P) hR hv' hi'' hnd' hc hr] at he₁
    cases he₁
  | true =>
    -- the send fails by the rules, and the function has to be asked for it
    have he₁ : ℓ₁.isErr = false := by
      cases h : ℓ₁.isErr with
      | false => rfl
      | true => exact (hk (he.trans h.symm)).elim
    obtain ⟨_, e, hraise⟩ := hs.raised he hi
    have hsame' : Task.Same d.inv.ν ⟨W', st'⟩ ⟨W, st⟩ := hsame.symm
    obtain ⟨o, Φ, M, t₂, hloc⟩ := hstep.goes he₁ hi' hnd' hsame' hraise
    obtain ⟨hrun, ⟨v', hv'⟩⟩ := H.symm.only_send (fixed_spec hP) hi' hsame' hloc hin₁ hraise
    have hrun : st' = .run := hrun
    subst hrun
    obtain ⟨ρ, β, hβ, hp, hst⟩ := hsame
    cases st <;> first | exact hst.elim | skip
    have hp : W' = W.ren ρ β := hp
    subst hp
    have hv' : (W.ren ρ β).sendView = some v' := hv'
    obtain ⟨⟨k, u, ws, Q⟩, hv, _⟩ := Option.map_eq_some_iff.mp ((Proc.sendView_ren₂ ρ β W).symm.trans hv')
    have hg := H.gone_computed hR (ρ := ρ) hβ hv hraise
    split at hb
    · rename_i r hr₂
      obtain ⟨ℓ₂, U₂⟩ := r
      exact done (hF.computed hP hσ hr₂) (he.trans (stepF_gone hR hi'' hnd' hr₂).symm) hb
    · exfalso
      have : raisesF σ.rank F R ⟨W.ren ρ β, .run⟩ = some .closed := by
        unfold Proc.sendView at hv
        split at hv <;> cases hv <;> exact hg
      rw [this] at hb; cases hb

/-- **No run leads out of the chart.** -/
theorem steps_covered (hP : P.Standing13 cls lev) (hσ : ∀ Δ, σ.Ok (P.spec cls lev) Δ) (hI : P.InstOn cls ps)
    (hext : ∀ n, P.D.ext n ≠ none → n ∈ exts)
    (hl : ∀ (k : Nat) (p : FState × List Label13), l[k]? = some p → Reached P cls lev P₀ ps p.1.den p.2) {edge : Nat → Ident → Bool → Option Edge}
    (hok : ∀ (k : Nat) (p : FState × List Label13), l[k]? = some p → stateOk P σ ps exts l (edge k) p.1 p.2 = true) {S U : State13}
    {ls : List Label13} (hs : Steps13 (P.spec cls lev) S ls U) :
    ∀ {T : List Label13} {k : Nat} {F : FState} {d : Maps}, Reached P cls lev P₀ ps S T → l[k]? = some (F, T) → Iso P.D d S F.den →
      (∀ c v, .inp c v ∉ ls) → ∃ (k' : Nat) (F' : FState) (d' : Maps), l[k']? = some (F', T ++ ls.filter Label13.visible) ∧ Iso P.D d' U F'.den ∧
        Reached P cls lev P₀ ps U (T ++ ls.filter Label13.visible) := by
  induction hs with
  | nil => intro T k F d hS hk hi _; exact ⟨k, F, d, by rw [List.filter_nil, List.append_nil]; exact hk, hi, by rw [List.filter_nil, List.append_nil]; exact hS⟩
  | @cons S S₁ S' ℓ ls h₁ _ ih =>
    intro T k F d hS hk hi hin
    cases h₁ with
    | task hs =>
      obtain ⟨k₁, F₁, d₁, hk₁, hi₁⟩ := step_covered hP hσ hI hext hl hS (hl k _ hk) hi (hok k _ hk) hs
        (fun c v e => hin c v (by rw [e]; exact List.mem_cons_self))
      obtain ⟨k', F', d', hk', hi', hr⟩ := ih (hS.step hP hI hs) hk₁ hi₁ (fun c v h => hin c v (List.mem_cons_of_mem _ h))
      have e : T ++ seenLabels ℓ ++ ls.filter Label13.visible = T ++ (ℓ :: ls).filter Label13.visible := by
        rw [List.append_assoc]
        exact congrArg (T ++ ·) (List.filter_append (p := Label13.visible) [ℓ] ls).symm
      rw [e] at hk' hr
      exact ⟨k', F', d', hk', hi', hr⟩

/-- The beginning is the same as itself. -/
theorem Iso.initial (D : Decls) (P₀ : Proc) : Iso D ⟨Ren.id, Ren.id, Ren.id⟩ (State13.initial P₀ 0) (State13.initial P₀ 0) where
  ext := fun _ _ => rfl
  Φ := fun _ => rfl
  M := fun _ => rfl
  G := fun _ => rfl
  grp := fun _ _ => rfl
  T := fun i => by
    show Option.Rel _ (setAt (fun _ => none) 0 (some (⟨P₀, .run⟩ : Task)) i) (setAt (fun _ => none) 0 (some (⟨P₀, .run⟩ : Task)) i)
    by_cases h : i = 0
    · subst h; rw [setAt_same]; exact .some ⟨Ren.id, Ren.id, fun _ _ => rfl, (Proc.ren_id P₀).symm, trivial⟩
    · rw [setAt_other _ _ h]; exact .none

theorem State13.Alpha.of_eq (S : State13) : S.Alpha S := by
  refine ⟨fun _ => Ren.id, fun _ _ _ _ _ => rfl, ?_⟩
  have : S.T = fun i => (S.T i).map fun t => (⟨t.proc.ren Ren.id Ren.id, t.st⟩ : Task) := by
    funext i
    cases h : S.T i with
    | none => rfl
    | some t => simp only [Option.map_some, Proc.ren_id]
  show S = { S with T := _ }
  rw [← this]

/-- **Where the run is at its end, `endsF` says so** of the state of the chart. -/
theorem endsF_complete (hP : P.Standing13 cls lev) (hσ : ∀ Δ, σ.Ok (P.spec cls lev) Δ) {S : State13} {T T' : List Label13} {F : FState} {d : Maps}
    (hS : Reached P cls lev P₀ ps S T') (hF : Reached P cls lev P₀ ps F.den T) (hi : Iso P.D d S F.den) {edge : Ident → Bool → Option Edge}
    (hok : stateOk P σ ps exts l edge F T = true) {e : End} (he : AtEnd (P.spec cls lev) S e) : F.endsF = some e := by
  have back : ∀ j, S.T (d.π.g j) = none → F.den.T j = none := fun j h => by
    have := hi.T_none h
    rw [d.π.fg j] at this; exact this
  have he₀ := he S (State13.Alpha.of_eq S)
  cases e with
  | ok =>
    cases he₀ with
    | haltOk h =>
      have : ((F.T.map Prod.fst).filter (fun i => (F.T.lookup i).isSome)) = [] := by
        refine List.filter_eq_nil_iff.mpr (fun j _ => ?_)
        have : F.T.lookup j = none := back j (h _)
        rw [this]; exact fun h => by cases h
      unfold FState.endsF
      simp only [this, List.isEmpty_nil, ite_true]
  | dead =>
    cases he₀ with
    | haltDead hsome hno =>
      obtain ⟨Δ, hw⟩ := hS.typed
      -- every task sleeps
      have hsl : ∀ i t, S.T i = some t → AsleepAt S i t.st := by
        intro i t ht
        have hsus : t.st.Suspended := theorem2_dead_v13 hP.toCore13 hw (by
          rintro ⟨S₁, ha, hst⟩
          cases he S₁ ha with
          | haltDead _ hno => exact hno hst) ht
        exact suspended_asleep (P := P.spec cls lev) ht hsus (fun ⟨ℓ, S', h⟩ => hno ⟨ℓ, i, S', h⟩)
      unfold stateOk at hok
      split at hok
      case h_2 => cases hok
      rename_i R hR
      have hall : ∀ j u, F.T.lookup j = some u → F.asleep R j u = true := by
        intro j u hj
        have h := List.all_eq_true.mp hok j (key_of_lookup hj)
        rw [hj] at h
        have h : coveredF P σ ps exts l (edge j) F R T j u = true := h
        unfold coveredF at h
        rw [Bool.and_eq_true, Bool.or_eq_true] at h
        rcases h.2 with h | h
        · exact h
        · exfalso
          rw [Bool.and_eq_true] at h
          obtain ⟨h, _⟩ := h
          split at h
          case h_2 => cases h
          rename_i r hr
          cases ht : S.T (d.π.g j) with
          | none => rw [show F.T.lookup j = none from back j ht] at hj; cases hj
          | some t =>
            have hj' : F.den.T (d.π.f (d.π.g j)) = some u := by rw [d.π.fg j]; exact hj
            have := hi.asleep ht hj' (hsl _ _ ht)
            rw [d.π.fg j] at this
            exact this.no_step (P := P.spec cls lev) hj ⟨_, _, hF.computed hP hσ hr⟩
      obtain ⟨i, hi₀⟩ := hsome
      obtain ⟨t, ht⟩ := Option.ne_none_iff_exists'.mp hi₀
      obtain ⟨t', ht', _⟩ := hi.T_some ht
      have ht' : F.T.lookup (d.π.f i) = some t' := ht'
      have hne : ((F.T.map Prod.fst).filter (fun i => (F.T.lookup i).isSome)).isEmpty = false := by
        have : d.π.f i ∈ (F.T.map Prod.fst).filter (fun i => (F.T.lookup i).isSome) :=
          List.mem_filter.mpr ⟨key_of_lookup ht', by rw [ht']; rfl⟩
        cases h : (F.T.map Prod.fst).filter (fun i => (F.T.lookup i).isSome) with
        | nil => rw [h] at this; cases this
        | cons _ _ => rfl
      have hall' : ((F.T.map Prod.fst).filter (fun i => (F.T.lookup i).isSome)).all
          (fun i => match F.T.lookup i with | some t => F.asleep R i t | none => true) = true := by
        refine List.all_eq_true.mpr (fun j _ => ?_)
        cases hj : F.T.lookup j with
        | none => rfl
        | some u => exact hall j u hj
      unfold FState.endsF
      simp only [hne, hR, Bool.false_eq_true, ite_false]
      exact ite_eq_left hall'

/-- **`tracesF` finds exactly the traces that the specification allows**, of those without an input: for every program that satisfies the
standing hypotheses of §4 and every well-typed initial process, whoever has made the atlas. -/
theorem tracesF_exact (hP : P.Standing13 cls lev) (hσ : ∀ Δ, σ.Ok (P.spec cls lev) Δ) (hI : P.InstOn cls ps)
    (hext : ∀ n, P.D.ext n ≠ none → n ∈ exts) (ht : Typed P.D VSet.empty Ctx.empty P.D.ext PCtx.empty P₀) (hc : P₀.TClosed) (hv : P₀.ValInst)
    (hp : refsOn ps P₀.refs) {A : Atlas} {Ts : List (List Label13 × End)} (h : tracesF P σ P₀ ps exts A = some Ts) (T : List Label13) (e : End)
    (hin : ∀ c v, .inp c v ∉ T) : (T, e) ∈ Ts ↔ IsTrace (P.spec cls lev) P₀ T e := by
  have h0 : Reached P cls lev P₀ ps (State13.initial P₀ 0) [] :=
    ⟨⟨[], .nil, rfl⟩, ⟨_, initial_v13 hP.toCore13 ht hc hv 0⟩, initial_ends P₀ 0, initial_instOn hp 0⟩
  unfold tracesF at h
  split at h
  case h_2 => cases h
  rename_i l hchart
  split at h
  case isFalse => cases h
  rename_i hall
  cases h
  obtain ⟨hl, hfirst⟩ := chartF_reached (P₀ := P₀) hP hσ hI A.origins _ l (by
    intro k p hk
    cases k with
    | zero =>
      cases hk
      show Reached P cls lev P₀ ps (FState.initial P₀).den []
      rw [FState.initial_den]; exact h0
    | succ k => cases hk) hchart
  have hok : ∀ (k : Nat) (p : FState × List Label13), l[k]? = some p → stateOk P σ ps exts l (A.edge k) p.1 p.2 = true := by
    intro k p hk
    have hlt : k < l.size := by
      rcases Nat.lt_or_ge k l.size with h | h
      · exact h
      · rw [Array.getElem?_eq_none h] at hk; cases hk
    have := List.all_eq_true.mp hall k (List.mem_range.mpr hlt)
    rw [hk] at this; exact this
  have hfirst := hfirst (FState.initial P₀, []) rfl
  constructor
  · intro hm
    obtain ⟨⟨F, T'⟩, hF, he⟩ := List.mem_filterMap.mp hm
    obtain ⟨e', he', e₂⟩ := Option.map_eq_some_iff.mp he
    cases e₂
    obtain ⟨k, hk⟩ := Array.getElem?_of_mem (Array.mem_toList_iff.mp hF)
    obtain ⟨ls, hs, hT⟩ := (hl k _ hk).steps
    exact ⟨ls, F.den, hs, FState.endsF_sound he', hT⟩
  · rintro ⟨ls, S, hs, he, rfl⟩
    have hin' : ∀ c v, .inp c v ∉ ls := fun c v h => hin c v (List.mem_filter.mpr ⟨h, rfl⟩)
    obtain ⟨k, F, d, hk, hi, hS⟩ := steps_covered hP hσ hI hext hl hok hs h0 hfirst
      (d := ⟨Ren.id, Ren.id, Ren.id⟩) (by rw [FState.initial_den]; exact .initial P.D P₀) hin'
    rw [List.nil_append] at hk hS
    have := endsF_complete hP hσ hS (hl k _ hk) hi (hok k _ hk) he
    refine List.mem_filterMap.mpr ⟨(F, _), Array.mem_toList_iff.mpr (Array.mem_of_getElem? hk), ?_⟩
    simp only [this, Option.map_some]

end Exact

/-- **The theorem in one piece.** For a program that satisfies the standing hypotheses of §4, with the order of §1.2, and a well-typed initial
process: if `tracesF` accepts an exploration, whoever has made it and with whatever bounds, the traces that it names are exactly those that
the specification allows, of all traces without an input. `ps` are the type parameters that the instances in the program change, and `exts`
has the channels of the environment. -/
theorem traces_exact {P : Program} {cls : Sym → List (List Var × Goal)} {ℓ : Sym → Nat} {rank : Sym → Nat} (hP : P.Standing13 cls ℓ)
    (hlt : ∀ v w, P.lt v w ↔ Term.Prec rank v w) {cons : List Sym} (hcons : ∀ g, P.D.conSig g ≠ none → g ∈ cons)
    {okIn : Name → Term → Bool} (hin : InOk P okIn) {P₀ : Proc} (ht : Typed P.D VSet.empty Ctx.empty P.D.ext PCtx.empty P₀) (hc : P₀.TClosed)
    (hv : P₀.ValInst) {ps : List TParam} (hI : P.InstOn cls ps) (hp : refsOn ps P₀.refs) {exts : List Name}
    (hext : ∀ n, P.D.ext n ≠ none → n ∈ exts) {fuel depth low : Nat} {A : Atlas} {Ts : List (List Label13 × End)}
    (h : tracesF P (standard P cons rank cls fuel depth okIn ℓ low) P₀ ps exts A = some Ts) (T : List Label13) (e : End)
    (hT : ∀ c v, .inp c v ∉ T) : (T, e) ∈ Ts ↔ IsTrace (P.spec cls ℓ) P₀ T e :=
  tracesF_exact hP (standard_ok hP hlt hcons hin fuel depth low) hI hext ht hc hv hp h T e hT

end StreamLog
