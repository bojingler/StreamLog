/-
StreamLog v0.13.14, §3.3, §3.7: **a checker of runs**.

`runF` takes one step after another as it is told (`Choice`) and collects the labels. `endsF` says how a state ends: with `✓` if no
task is left, and with `δ` if every task waits and none can be woken; or that the program waits for the environment (§4.4). `checkTrace` runs a
program and compares what is visible with a trace.

`checkTrace_sound`: **if it accepts, the trace is one of an execution that the rules allow**, for every well-typed program that satisfies
the standing hypotheses of §4, whoever made the choices. So the program that looks for them need not be trusted.

The idea is older: R. McConnell, K. Mehlhorn, S. Näher and P. Schweitzer, *Certifying algorithms* (2011); for runs of programs against a
model H. Cirstea, M. Kuppe, B. Loillier and S. Merz, *Validating traces of distributed programs against TLA+ specifications* (2024).
-/
import StreamLog.Turn
import StreamLog.Aggregates
import StreamLog.Standing13
import StreamLog.Listens13

namespace StreamLog

/-! ### How a state ends -/

/-- The task waits, its group has no mark, and nothing wakes it. -/
def FState.asleep (S : FState) (R : List Name) (i : Ident) (t : Task) : Bool :=
  !S.doomedF i &&
  match t.st with
  | .waitf φ => match S.Φ.lookup φ with | some .unbound => true | none => true | _ => false
  | .waitc c => match S.M.lookup c with
    | some mb => mb.q.isEmpty && !S.closedF R c
    | none => true
  | .blk c => match S.M.lookup c with
    | some mb => decide (¬ mb.q.length < mb.κ) && !S.abandonedF R c
    | none => true
  | _ => false

/-- The channel of the environment that the task waits for, if it does. -/
def FState.listens (D : Decls) (S : FState) (i : Ident) (t : Task) : Option Name :=
  match t.st, t.proc.hears with
  | .run, some c => if (D.ext c).isSome && !S.doomedF i then some c else none
  | _, _ => none

/-- How a run ends, or not. -/
inductive End where
  | ok
  | dead
  /-- The environment gives nothing more, and the program can do nothing without it. Such an execution has no outcome, and counts as maximal
  (§3.2). -/
  | waits
  deriving DecidableEq, Repr

/-- `✓` if no task is left, `δ` if all sleep; and the run waits if all sleep but for some that listen. -/
def FState.endsF (D : Decls) (S : FState) : Option End :=
  let ids := (S.T.map Prod.fst).filter (fun i => (S.T.lookup i).isSome)
  if ids.isEmpty then some .ok
  else match S.reachF with
    | some R =>
      if ids.all (fun i => match S.T.lookup i with | some t => S.asleep R i t | none => true) then some .dead
      else if ids.all (fun i => match S.T.lookup i with | some t => S.asleep R i t || (S.listens D i t).isSome | none => true) then some .waits
      else none
    | none => none

/-- **The run is at its end, with `e`** (R-HALT-✓, R-HALT-δ), or it waits (§4.4). The rules speak of states up to the names of their
`ν`-binders (§1.4), so this has to hold of each of the representatives. Of a single one that would allow too much: two tasks that are about to
take the same name for a new channel wait for each other only in the way they are written (`RegressionWF13.twin_stuck`). -/
def AtEnd (P : Program) (S : State13) (e : End) : Prop := ∀ S₁, S.Alpha S₁ →
  match e with
  | .ok => Step13 P S₁ .ok none
  | .dead => Step13 P S₁ .dead none
  | .waits => Quiescent P S₁

/-- The task waits, its group has no mark, and nothing wakes it. -/
def AsleepAt (S : State13) (i : Ident) (s : Status) : Prop :=
  ¬ Doomed S i ∧
  match s with
  | .waitf φ => ∀ f, S.Φ φ = some f → f = .unbound
  | .waitc c => ∀ mb, S.M c = some mb → mb.q = [] ∧ ¬ Closed S c
  | .blk c => ∀ mb, S.M c = some mb → ¬ mb.q.length < mb.κ ∧ ¬ Abandoned S c
  | _ => False

/-- A task that sleeps has no step. -/
theorem AsleepAt.no_step {P : Program} {S : State13} {i : Ident} {t : Task} (hi : S.T i = some t) (ha : AsleepAt S i t.st) :
    ¬ ∃ ℓ S', TStep13 P S ℓ i S' := by
  rintro ⟨ℓ, S', S'', hr, _⟩
  have get : ∀ {t'}, S.T i = some t' → AsleepAt S i t'.st := fun h => by rw [hi] at h; cases h; exact ha
  cases hr with
  | «local» ht _ hl =>
    have ha := (get ht).2
    cases hl with
    | wakeF hφ hne => exact hne (ha _ hφ)
    | wakeC hm hc => exact hc.elim (fun h => h (ha _ hm).1) (ha _ hm).2
    | wakeB hm hc => exact hc.elim (ha _ hm).1 (ha _ hm).2
    | _ => exact ha
  | done ht _ => exact (get ht).2
  | par ht _ _ _ _ => exact (get ht).2
  | spawn ht _ _ => exact (get ht).2
  | group ht _ _ _ => exact (get ht).2
  | error ht _ hr _ => have ha := (get ht).2; cases hr <;> exact ha
  | caught ht _ hr _ => have ha := (get ht).2; cases hr <;> exact ha
  | wakeDoomed ht _ hd => exact (get ht).1 hd
  | kill ht _ hd => exact (get ht).1 hd

theorem AsleepAt.renTasks {S : State13} {f : Ident → Ren} (hf : ∀ i t, S.T i = some t → ∀ n, n ∈ t.proc.fn → (f i).f n = n)
    {i : Ident} {s : Status} (h : AsleepAt S i s) : AsleepAt (S.renTasks f) i s := by
  have hc : ∀ {c}, Closed (S.renTasks f) c ↔ Closed S c := by
    intro c
    unfold Closed
    simp only [reach_renTasks hf]
    exact Iff.rfl
  refine ⟨h.1, ?_⟩
  have h₂ := h.2
  cases s with
  | waitc c => exact fun mb hm => ⟨(h₂ mb hm).1, fun h => (h₂ mb hm).2 (hc.mp h)⟩
  | blk c => exact fun mb hm => ⟨(h₂ mb hm).1, fun h => (h₂ mb hm).2 ((abandoned_renTasks hf).mp h)⟩
  | waitf φ => exact h₂
  | run => exact h₂
  | srch _ _ => exact h₂

theorem asleepF_sound {F : FState} {R : List Name} (hR : F.reachF = some R) {i : Ident} {t : Task} (ha : F.asleep R i t = true) :
    AsleepAt F.den i t.st := by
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

theorem listensF_iff {D : Decls} {F : FState} {i : Ident} {t : Task} {c : Name} : F.listens D i t = some c ↔ Listens D F.den i t c := by
  have hd : F.doomedF i = false ↔ ¬ Doomed F.den i := by rw [← F.doomedF_iff i, Bool.not_eq_true]
  unfold FState.listens
  constructor
  · intro h
    split at h
    · rename_i hr hh
      split at h
      · rename_i hc
        cases h
        rw [Bool.and_eq_true, Bool.not_eq_true', hd] at hc
        exact ⟨hc.2, hr, hh, Option.isSome_iff_ne_none.mp hc.1⟩
      · cases h
    · cases h
  · intro h
    simp only [h.run, h.hears]
    rw [ite_eq_left]
    rw [Bool.and_eq_true, Bool.not_eq_true', hd]
    exact ⟨Option.isSome_iff_ne_none.mpr h.ext, h.free⟩

/-- **Where `endsF` says so, the run is at its end**, or waits. -/
theorem FState.endsF_sound {P : Program} (hP : P.Ok) (hinh : ExtInhabited P) {S : FState} {Δ : NCtx} {Pis : Ident → PCtx}
    (hw : WTW13U P Δ S.den Pis) {e : End} (h : S.endsF P.D = some e) : AtEnd P S.den e := by
  have hkey : ∀ {i t}, S.den.T i = some t → i ∈ (S.T.map Prod.fst).filter (fun i => (S.T.lookup i).isSome) := by
    intro i t ht
    have ht' : S.T.lookup i = some t := ht
    exact List.mem_filter.mpr ⟨key_of_lookup ht', by rw [ht']; rfl⟩
  rintro _ ⟨f, hf, rfl⟩
  unfold FState.endsF at h
  dsimp only at h
  split at h
  · rename_i hids
    cases h
    refine .haltOk (fun i => State13.renTasks_none.mpr ?_)
    cases ht : S.den.T i with
    | none => rfl
    | some t =>
      have := hkey ht
      rw [List.isEmpty_iff.mp hids] at this
      cases this
  · rename_i hids
    split at h
    · rename_i R hR
      split at h
      · rename_i hall
        cases h
        have hall := List.all_eq_true.mp hall
        refine .haltDead ?_ ?_
        · obtain ⟨i, hi⟩ := List.exists_mem_of_ne_nil _ (fun e => hids (List.isEmpty_iff.mpr e))
          obtain ⟨_, hi⟩ := List.mem_filter.mp hi
          obtain ⟨t, ht⟩ := Option.isSome_iff_exists.mp hi
          exact ⟨i, fun e => by have ht' : S.den.T i = some t := ht; rw [State13.renTasks_none.mp e] at ht'; cases ht'⟩
        · rintro ⟨ℓ, i, S', hs⟩
          obtain ⟨t', ht'⟩ := hs.actor
          obtain ⟨t, ht, rfl⟩ := State13.renTasks_some ht'
          have ha := hall i (hkey ht)
          rw [show S.T.lookup i = some t from ht] at ha
          exact ((asleepF_sound hR ha).renTasks hf).no_step ht' ⟨_, _, hs⟩
      · rename_i hnot
        split at h
        · rename_i hall
          cases h
          have hall := List.all_eq_true.mp hall
          show Quiescent P (S.den.renTasks f)
          refine quiescent_of (State13.Inner.renTasks (hw.inner hP) f) hP.extCh hinh (fun i t' ht' => ?_) ?_
          · obtain ⟨t, ht, rfl⟩ := State13.renTasks_some ht'
            have ha := hall i (hkey ht)
            rw [show S.T.lookup i = some t from ht] at ha
            rcases Bool.or_eq_true _ _ |>.mp ha with ha | ha
            · exact .inl (((asleepF_sound hR ha).renTasks hf).no_step ht')
            · obtain ⟨c, hc⟩ := Option.isSome_iff_exists.mp ha
              exact .inr ⟨c, (listens_renTasks hf ht).mpr (listensF_iff.mp hc)⟩
          · refine Classical.byContradiction fun hno => hnot (List.all_eq_true.mpr fun i hi => ?_)
            obtain ⟨_, hi'⟩ := List.mem_filter.mp hi
            obtain ⟨t, ht⟩ := Option.isSome_iff_exists.mp hi'
            have ha := hall i hi
            rw [ht] at ha ⊢
            rcases Bool.or_eq_true _ _ |>.mp ha with ha | ha
            · exact ha
            · obtain ⟨c, hc⟩ := Option.isSome_iff_exists.mp ha
              exact (hno ⟨i, _, c, State13.renTasks_of ht, (listens_renTasks hf ht).mpr (listensF_iff.mp hc)⟩).elim
        · cases h
    · cases h

/-! ### Runs -/

/-- `S —ℓ₁→ … —ℓₙ→ S'`. -/
inductive Steps13 (P : Program) : State13 → List Label13 → State13 → Prop where
  | nil {S : State13} : Steps13 P S [] S
  | cons {S S₁ S' : State13} {ℓ : Label13} {ls : List Label13} :
      Step13 P S ℓ (some S₁) → Steps13 P S₁ ls S' → Steps13 P S (ℓ :: ls) S'

/-- One step after another, as told. -/
def runsF (P : Program) (σ : Setting) : FState → List Choice → Option (List Label13 × FState)
  | S, [] => some ([], S)
  | S, ch :: chs =>
    match stepF P σ S ch with
    | some (ℓ, S₁) => (runsF P σ S₁ chs).map (fun r => (ℓ :: r.1, r.2))
    | none => none

/-- What a trace shows: everything but `τ` (§3.2). -/
def Label13.visible : Label13 → Bool
  | .tau => false
  | _ => true

deriving instance DecidableEq for Err
deriving instance DecidableEq for Label13

/-- The state at the beginning. -/
def FState.initial (P₀ : Proc) : FState := ⟨[], [], [(0, ⟨P₀, .run⟩)], [], []⟩

/-- **Runs the program from `P₀` as the choices say, and compares**: the visible labels are the trace, and the run ends with `e`. -/
def checkTrace (P : Program) (σ : Setting) (P₀ : Proc) (chs : List Choice) (trace : List Label13) (e : End) : Bool :=
  match runsF P σ (FState.initial P₀) chs with
  | some (ls, S) => decide (ls.filter Label13.visible = trace) && decide (S.endsF P.D = some e)
  | none => false

/-- `trace` and then `e` is the trace of a maximal execution of the program from `P₀` that is finite (§3.2): it starts from the initial state
and is at its end (`AtEnd`), or waits for the environment. -/
def IsTrace (P : Program) (P₀ : Proc) (trace : List Label13) (e : End) : Prop :=
  ∃ ls S, Steps13 P (State13.initial P₀ 0) ls S ∧ AtEnd P S e ∧ ls.filter Label13.visible = trace

theorem FState.initial_den (P₀ : Proc) : (FState.initial P₀).den = State13.initial P₀ 0 := by
  refine State13.eq_of rfl rfl ?_ rfl rfl
  exact lookup_setL [] 0 _

section Sound

variable {P : Program} {cls : Sym → List (List Var × Goal)} {ℓ : Sym → Nat}

/-- The functions read the declarations, the completions and the aggregates of a program, and nothing else. So they compute the same
for `P` and for the program of the specification, which has the same. -/
theorem stepF_spec (σ : Setting) (S : FState) (ch : Choice) :
    stepF (P.spec cls ℓ) σ S ch = stepF P σ S ch := by
  have h : ∀ u p ū, bulkF (P.spec cls ℓ) σ.rank σ.cls σ.neg σ.col σ.fuel u p ū =
      bulkF P σ.rank σ.cls σ.neg σ.col σ.fuel u p ū := fun u p ū => bulkF_congr (P := P) (Q := P.spec cls ℓ) rfl rfl rfl _ _ _ _ _ u p ū
  unfold stepF ruleF ruleAt localF bulkStepF bulkErrF bulkSet
  simp only [h]
  rfl

/-- The relation arguments of a query for an eligible predicate are values of their types. -/
theorem relArgs_typed (hP : P.Standing13 cls ℓ) {p : Ref} (he : P.D.gpuEligible p.sym) {Δ : NCtx} {Γ Γ₁ : Ctx} (hU : Γ.AllU)
    {ū : List Term} (hq : Query P.D Δ Γ (.user p) ū Γ₁) : RInst.Typed P.D (p.sym, P.D.relArgs p.sym ū) := by
  obtain ⟨sig, hs, ha, _⟩ := hq
  have hn := (hP.bulk he).inputs sig hs
  obtain ⟨sig₀, h₀, _, rfl⟩ := hs
  obtain ⟨ρ, F⟩ := hP.flat _ he
  obtain ⟨sig₁, h₁, hcl⟩ := F.sig _ .refl
  rw [h₀] at h₁; cases h₁
  rw [Schema.inst_of_closed hcl] at ha hn
  refine ⟨sig₀, h₀, ?_⟩
  rw [Decls.relArgs_eq h₀]
  have key : ∀ {sig : List (IO × Ty)} {ū : List Term}, QArgs P.D Δ Γ sig ū →
      (∀ e, e ∈ sig → e.1 = .inp → e.2.NameFree P.D) →
      TyL P.D NCtx.empty Ctx.empty (pick .inp (sig.map Prod.fst) ū) (pick .inp (sig.map Prod.fst) (sig.map Prod.snd)) := by
    intro sig ū ha
    induction ha with
    | nil => intro _; exact .nil
    | @cons m τ sig u ū hty hgr _ ih =>
      intro hn
      have ih := ih (fun e he => hn e (List.mem_cons_of_mem _ he))
      simp only [List.map_cons, pick]
      split
      · rename_i hm
        have hv : ∀ x, x ∉ u.vars := fun x hx => by
          rw [hU.gr_closed (hgr hm)] at hx; exact absurd hx List.not_mem_nil
        exact .cons (hty.to_empty_world hv (hn _ List.mem_cons_self hm)) ih
      · exact ih
  exact key ha hn

/-- The states of an execution are well-typed (Theorem 1). -/
theorem steps13_typed (hP : P.Standing13 cls ℓ) {S S' : State13} {ls : List Label13} (h : Steps13 (P.spec cls ℓ) S ls S') :
    ∀ {Δ}, WTS13 (P.spec cls ℓ) Δ S → ∃ Δ', WTS13 (P.spec cls ℓ) Δ' S' := by
  induction h with
  | nil => exact fun h => ⟨_, h⟩
  | cons hs _ ih =>
    intro Δ h
    cases hs with
    | task ht => obtain ⟨_, _, h'⟩ := theorem1_v13 hP.toCore13 h ht; exact ih h'

/-- **A trace that ends with `δ` is one of a run in which some task is left, and every task that is left is suspended.** -/
theorem IsTrace.suspended (hP : P.Standing13 cls ℓ) {P₀ : Proc} (ht : Typed P.D VSet.empty Ctx.empty P.D.ext PCtx.empty P₀)
    (hc : P₀.TClosed) (hv : P₀.ValInst) {trace : List Label13} (h : IsTrace (P.spec cls ℓ) P₀ trace .dead) :
    ∃ ls S, Steps13 (P.spec cls ℓ) (State13.initial P₀ 0) ls S ∧ ls.filter Label13.visible = trace ∧ (∃ i, S.T i ≠ none) ∧
      ∀ i t, S.T i = some t → t.st.Suspended := by
  obtain ⟨ls, S, hs, he, hl⟩ := h
  obtain ⟨Δ, hw⟩ := steps13_typed hP hs (initial_v13 hP.toCore13 ht hc hv 0)
  refine ⟨ls, S, hs, hl, ?_, fun i t hi => theorem2_dead_v13 hP.toCore13 hw ?_ hi⟩
  · obtain ⟨f, hf⟩ : ∃ f : Ident → Ren, f = fun _ => Ren.id := ⟨_, rfl⟩
    have := he (S.renTasks f) ⟨f, fun _ _ _ _ _ => by rw [hf]; rfl, rfl⟩
    cases this with
    | haltDead h _ => obtain ⟨i, hi⟩ := h; exact ⟨i, fun e => hi (State13.renTasks_none.mpr e)⟩
  · rintro ⟨S₁, ha, hstep⟩
    cases he S₁ ha with
    | haltDead _ hno => exact hno hstep

/-- The tasks of a well-typed state are as `stepF_sound` asks. -/
theorem taskOk_of_typed (hP : P.Standing13 cls ℓ) {Δ : NCtx} {S : State13} (h : WTS13 (P.spec cls ℓ) Δ S) {i : Ident}
    {t : Task} (ht : S.T i = some t) : TaskOk (P.spec cls ℓ) Δ t := by
  have hwt := h.typed.wt
  obtain ⟨Pis, hw, _, _⟩ := h.typed
  have hty := hw.tasks i t ht
  have hval := h.instances i t ht
  obtain ⟨Γ, hU, hT⟩ := hty.proc
  constructor
  · intro q es Q e
    rw [e] at hT hval
    cases hT with
    | call hs _ _ _ _ =>
      obtain ⟨_, _, hi, _⟩ := hs
      exact ⟨hi, hval q (by simp [Proc.qrefs, Action.qrefs])⟩
  · intro Ξ A e b Ξ' he
    obtain ⟨p, ū, ot, Y, hq, htr, _⟩ := hty.inv Ξ A e
    have hr := hq.realized hU hT
    obtain ⟨sig, _, hroot⟩ := lemma5_a hr
    have := (Trav.inv' hP.wf.ok.ok hroot htr).1 b (by rw [he]; exact List.mem_cons_self)
    exact ⟨_, _, this⟩
  · intro kd d u p ū Q hkd e
    subst e
    have he : P.D.gpuEligible p.sym := by
      cases hT with | all _ _ _ _ _ hel _ => exact hel hkd
    have hS : S.des i kd d u p ū Q = S := by
      unfold State13.des State13.put
      rw [← ht, setAt_of_eq]
    have hwt' : WT13 (P.spec cls ℓ) Δ (S.des i kd d u p ū Q) := by rw [hS]; exact hwt
    obtain ⟨Γ', Γ₁, hU', hq'⟩ := des_query hwt'
    obtain ⟨sig, _, hroot⟩ := lemma5_a (D := P.D) ⟨Γ', Γ₁, hU', hq'⟩
    exact ⟨des_collects (hP.bulk he) hwt', ⟨_, hroot⟩, he, relArgs_typed hP he hU' hq'⟩

/-- **The runs that `runsF` computes are executions by the rules**, and stay well-typed. -/
theorem runsF_sound (hP : P.Standing13 cls ℓ) {σ : Setting} (hσ : ∀ Δ, σ.Ok (P.spec cls ℓ) Δ) :
    ∀ (chs : List Choice) (S : FState) (ls : List Label13) (S' : FState) (Δ : NCtx),
      WTS13 (P.spec cls ℓ) Δ S.den → runsF P σ S chs = some (ls, S') → Steps13 (P.spec cls ℓ) S.den ls S'.den
  | [], S, ls, S', _, _, h => by cases h; exact .nil
  | ch :: chs, S, ls, S', Δ, hw, h => by
    unfold runsF at h
    split at h
    · rename_i l S₁ hs
      obtain ⟨⟨ls₁, S₂⟩, hr, e⟩ := of_map h
      cases e
      rw [← stepF_spec (cls := cls) (ℓ := ℓ)] at hs
      have hstep := stepF_sound hP.wf.ok.ok (hσ Δ) (fun i t ht => taskOk_of_typed hP hw ht) hs
      have htyped : ∃ Δ', WTS13 (P.spec cls ℓ) Δ' S₁.den := by
        cases hstep with
        | task hts =>
          obtain ⟨Δ', _, hw'⟩ := theorem1_v13 hP.toCore13 hw hts
          exact ⟨Δ', hw'⟩
      obtain ⟨Δ', hw'⟩ := htyped
      exact .cons hstep (runsF_sound hP hσ chs S₁ ls₁ _ Δ' hw' hr)
    · cases h

/-- **A trace that the checker accepts is one that the rules allow.** `P₀` is a well-typed initial process of the program, and the
program satisfies the standing hypotheses of §4. Who chose the steps does not matter. -/
theorem checkTrace_sound (hP : P.Standing13 cls ℓ) {σ : Setting} (hσ : ∀ Δ, σ.Ok (P.spec cls ℓ) Δ) {P₀ : Proc}
    (ht : Typed P.D VSet.empty Ctx.empty P.D.ext PCtx.empty P₀) (hc : P₀.TClosed) (hv : P₀.ValInst)
    {chs : List Choice} {trace : List Label13} {e : End} (h : checkTrace P σ P₀ chs trace e = true) :
    IsTrace (P.spec cls ℓ) P₀ trace e := by
  unfold checkTrace at h
  split at h
  · rename_i ls S hr
    rw [Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq] at h
    have hw : WTS13 (P.spec cls ℓ) P.D.ext (FState.initial P₀).den := by
      rw [FState.initial_den]
      exact initial_v13 hP.toCore13 ht hc hv 0
    have hs := runsF_sound hP hσ chs _ _ _ _ hw hr
    rw [FState.initial_den] at hs hw
    obtain ⟨Δ, ⟨Pis, hw', _⟩, _⟩ := steps13_typed hP hs hw
    exact ⟨ls, S.den, hs, FState.endsF_sound hP.wf.ok.ok hP.wf.extInhabited hw'.toWTW13U h.2, h.1⟩
  · cases h

end Sound

/-! ### The setting of the specification -/

/-- Searches below at most `depth` deep and with `fuel` steps each, and the inputs that `okIn` lets in. -/
def standard (P : Program) (cons : List Sym) (rank : Sym → Nat) (cls : Sym → List (List Var × Goal)) (fuel depth : Nat)
    (okIn : Name → Term → Bool) (lev : Sym → Nat := fun _ => 0) (low : Nat := 0) : Setting where
  rank := rank
  cls := cls
  neg := (outs P cls fuel depth).1
  col := (outs P cls fuel depth).2
  okIn := okIn
  rounds := byRoundsF P cons cls lev fuel
  fuel := fuel
  low := low

theorem walk_congr {P Q : Program} (hD : Q.D = P.D) (hc : Q.completions = P.completions) (ha : Q.aggregate = P.aggregate)
    (cls : Sym → List (List Var × Goal)) (neg : PredSym → List Term → Option NegOutcome)
    (col : PredSym → List Term → Nat → Option AggOutcome) (ū : List Term) (enough : List Subst → Bool) :
    ∀ (n : Nat) (c : IterCfg), walk Q cls neg col ū enough n c = walk P cls neg col ū enough n c := by
  intro n
  induction n with
  | zero =>
    intro c
    unfold walk
    rw [next_congr hD hc ha]
    cases next P cls neg col c.1 <;> rfl
  | succ n ih =>
    intro c
    unfold walk
    rw [next_congr hD hc ha]
    cases next P cls neg col c.1 <;> simp [ih]

theorem outs_congr {P Q : Program} (hD : Q.D = P.D) (hc : Q.completions = P.completions) (ha : Q.aggregate = P.aggregate)
    (cls : Sym → List (List Var × Goal)) (fuel : Nat) : ∀ d, outs Q cls fuel d = outs P cls fuel d := by
  intro d
  induction d with
  | zero => rfl
  | succ d ih => simp only [outs, ih, walk_congr hD hc ha]

/-- **The standard setting is right for every program that satisfies the standing hypotheses**, if its order is that of `rank`, its levels
those of the stratification, and the inputs that it lets in are values of their channels. -/
theorem standard_ok {P : Program} {cls : Sym → List (List Var × Goal)} {ℓ : Sym → Nat} {rank : Sym → Nat}
    (hP : P.Standing13 cls ℓ) (hlt : ∀ v w, P.lt v w ↔ Term.Prec rank v w) {cons : List Sym}
    (hcons : ∀ g, P.D.conSig g ≠ none → g ∈ cons) {okIn : Name → Term → Bool} (hin : InOk P okIn) (fuel depth low : Nat) (Δ : NCtx) : (standard P cons rank cls fuel depth okIn ℓ low).Ok (P.spec cls ℓ) Δ where
  lt := hlt
  clauses := hP.preds
  procs := hP.procs
  input := hin
  rounds := fun _ _ _ _ he hV h => byRoundsF_iff hP hcons he hV h
  knows := by
    have hW := hP.wf
    have hV : ((P.withExt (P.ExtOf cls ℓ)).withOutcomes (fun _ _ => .infinite) (fun _ _ _ => .infinite)).VariantsOf cls :=
      hP.okD.variants.withOutcomes _ _
    have e : outs P cls fuel depth = outs (P.spec cls ℓ) cls fuel depth := (outs_congr (P := P) (Q := P.spec cls ℓ) rfl rfl rfl cls fuel depth).symm
    show Knows (P.spec cls ℓ) Δ (outs P cls fuel depth).1 (outs P cls fuel depth).2
    rw [e]
    exact outs_knows hW.ok.ok hP.preds hP.interp (Program.leveled_negates hV hP.strat)
      (Program.leveled_collects hV hP.strat) fuel depth

/-- **The theorem in one piece.** For a program that satisfies the standing hypotheses of §4, with the order of §1.2, and a well-typed
initial process: if the checker accepts a trace, for whatever choices and bounds, the trace is one that the specification allows. -/
theorem trace_checked {P : Program} {cls : Sym → List (List Var × Goal)} {ℓ : Sym → Nat} {rank : Sym → Nat}
    (hP : P.Standing13 cls ℓ) (hlt : ∀ v w, P.lt v w ↔ Term.Prec rank v w) {cons : List Sym}
    (hcons : ∀ g, P.D.conSig g ≠ none → g ∈ cons) {okIn : Name → Term → Bool} (hin : InOk P okIn) {P₀ : Proc} (ht : Typed P.D VSet.empty Ctx.empty P.D.ext PCtx.empty P₀) (hc : P₀.TClosed) (hv : P₀.ValInst)
    {fuel depth low : Nat} {chs : List Choice} {trace : List Label13} {e : End}
    (h : checkTrace P (standard P cons rank cls fuel depth okIn ℓ low) P₀ chs trace e = true) :
    IsTrace (P.spec cls ℓ) P₀ trace e :=
  checkTrace_sound hP (standard_ok hP hlt hcons hin fuel depth low) ht hc hv h

/-! ### Values that may come in -/

/-- What may come in on a channel of the environment. -/
def okValue (D : Decls) (cons : List Sym) (c : Name) (v : Term) : Bool :=
  match D.ext c with
  | some (.ch τ) => valueTy D cons v τ
  | _ => false

theorem okValue_ok (P : Program) {cons : List Sym} (hcons : ∀ g, P.D.conSig g ≠ none → g ∈ cons) : InOk P (okValue P.D cons) := by
  intro c v h
  unfold okValue at h
  split at h
  · rename_i τ he; exact ⟨τ, he, valueTy_sound hcons v τ h⟩
  · cases h

end StreamLog
