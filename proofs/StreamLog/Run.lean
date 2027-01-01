/-
StreamLog v0.13.14, §3.3, §3.7: **a checker of runs**.

`runF` takes one step after another as it is told (`Choice`) and collects the labels. `endsF` says how a state ends: with `✓` if no
task is left, and with `δ` if every task waits and none can be woken. `checkTrace` runs a program and compares what is visible with a
trace.

`checkTrace_sound`: **if it accepts, the trace is one of an execution that the rules allow**, for every well-typed program that satisfies
the standing hypotheses of §4, whoever made the choices. So the program that looks for them need not be trusted.

The idea is older: R. McConnell, K. Mehlhorn, S. Näher and P. Schweitzer, *Certifying algorithms* (2011); for runs of programs against a
model H. Cirstea, M. Kuppe, B. Loillier and S. Merz, *Validating traces of distributed programs against TLA+ specifications* (2024).
-/
import StreamLog.Turn
import StreamLog.Aggregates
import StreamLog.Standing13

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

/-- How a run ends, or not. -/
inductive End where
  | ok
  | dead
  deriving DecidableEq, Repr

/-- `✓` if no task is left, `δ` if all sleep. -/
def FState.endsF (S : FState) : Option End :=
  let ids := (S.T.map Prod.fst).filter (fun i => (S.T.lookup i).isSome)
  if ids.isEmpty then some .ok
  else match S.reachF with
    | some R =>
      if ids.all (fun i => match S.T.lookup i with | some t => S.asleep R i t | none => true) then some .dead else none
    | none => none

/-- The label of an end. -/
def End.label : End → Label13
  | .ok => .ok
  | .dead => .dead

/-- **Where `endsF` says so, the run ends with this label.** -/
theorem FState.endsF_sound {P : Program} {S : FState} {e : End} (h : S.endsF = some e) :
    Step13 P S.den e.label none := by
  have hkey : ∀ {i t}, S.den.T i = some t → i ∈ (S.T.map Prod.fst).filter (fun i => (S.T.lookup i).isSome) := by
    intro i t ht
    have ht' : S.T.lookup i = some t := ht
    exact List.mem_filter.mpr ⟨key_of_lookup ht', by rw [ht']; rfl⟩
  unfold FState.endsF at h
  dsimp only at h
  split at h
  · rename_i hids
    cases h
    refine .haltOk (fun i => ?_)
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
        have hs : ∀ {i t}, S.den.T i = some t → S.asleep R i t = true := by
          intro i t ht
          have := hall i (hkey ht)
          have ht' : S.T.lookup i = some t := ht
          rw [ht'] at this
          exact this
        refine .haltDead ?_ ?_
        · obtain ⟨i, hi⟩ := List.exists_mem_of_ne_nil _ (fun e => hids (List.isEmpty_iff.mpr e))
          obtain ⟨_, hi⟩ := List.mem_filter.mp hi
          obtain ⟨t, ht⟩ := Option.isSome_iff_exists.mp hi
          exact ⟨i, fun e => by have ht' : S.den.T i = some t := ht; rw [e] at ht'; cases ht'⟩
        · rintro ⟨ℓ, i, S', S'', hr, _⟩
          have key : ∀ {t}, S.den.T i = some t → ¬ Doomed S.den i ∧ t.st ≠ .run ∧ (∀ Ξ A, t.st ≠ .srch Ξ A) := by
            intro t ht
            have := hs ht
            unfold FState.asleep at this
            rw [Bool.and_eq_true, Bool.not_eq_true'] at this
            refine ⟨fun hd => (by rw [(S.doomedF_iff i).mpr hd] at this; cases this.1), ?_, ?_⟩
            · intro e; rw [e] at this; cases this.2
            · intro Ξ A e; rw [e] at this; cases this.2
          cases hr with
          | «local» ht _ hl =>
            have hk := key ht
            have ha := hs ht
            unfold FState.asleep at ha
            rw [Bool.and_eq_true] at ha
            cases hl with
            | @wakeF Q φ f hφ hne =>
              have hφ' : S.Φ.lookup _ = some _ := hφ
              have := ha.2
              simp only [hφ'] at this
              cases f with
              | unbound => exact hne rfl
              | val _ => cases this
              | err _ => cases this
            | wakeC hm hc =>
              have hm' : S.M.lookup _ = some _ := hm
              have := ha.2
              simp only [hm', Bool.and_eq_true, List.isEmpty_iff, Bool.not_eq_true'] at this
              rcases hc with hc | hc
              · exact hc this.1
              · exact not_closed hR this.2 hc
            | wakeB hm hc =>
              have hm' : S.M.lookup _ = some _ := hm
              have := ha.2
              simp only [hm', Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at this
              rcases hc with hc | hc
              · exact this.1 hc
              · exact not_abandoned hR this.2 hc
            | search _ _ => exact hk.2.2 _ _ rfl
            | onceYes _ => exact hk.2.2 _ _ rfl
            | ifYes _ => exact hk.2.2 _ _ rfl
            | ifNo => exact hk.2.2 _ _ rfl
            | allAns _ => exact hk.2.2 _ _ rfl
            | allDone _ _ => exact hk.2.2 _ _ rfl
            | _ => exact hk.2.1 rfl
          | done ht _ => exact (key ht).2.1 rfl
          | par ht _ _ _ _ => exact (key ht).2.1 rfl
          | spawn ht _ _ => exact (key ht).2.1 rfl
          | group ht _ _ _ => exact (key ht).2.1 rfl
          | error ht _ hr _ =>
            have hk := key ht
            cases hr <;> first | exact hk.2.1 rfl | exact hk.2.2 _ _ rfl
          | caught ht _ hr _ =>
            have hk := key ht
            cases hr <;> first | exact hk.2.1 rfl | exact hk.2.2 _ _ rfl
          | wakeDoomed ht _ hd => exact (key ht).1 hd
          | kill ht _ hd => exact (key ht).1 hd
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
  | some (ls, S) => decide (ls.filter Label13.visible = trace) && decide (S.endsF = some e)
  | none => false

/-- `trace` and then `e` is a completed trace of the program from `P₀` (§3.2, §3.7): that of an execution from the initial state
that cannot go on. -/
def IsTrace (P : Program) (P₀ : Proc) (trace : List Label13) (e : End) : Prop :=
  ∃ ls S, Steps13 P (State13.initial P₀ 0) ls S ∧ Step13 P S e.label none ∧ ls.filter Label13.visible = trace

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
  unfold stepF ruleF localF bulkStepF bulkErrF
  simp only [h]
  rfl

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
    exact ⟨des_collects (hP.bulk he) hwt', _, hroot⟩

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
    rw [FState.initial_den] at hs
    exact ⟨ls, S.den, hs, FState.endsF_sound h.2, h.1⟩
  · cases h

end Sound

/-! ### The setting of the specification -/

/-- Searches below at most `depth` deep and with `fuel` steps each, and the inputs that `okIn` lets in. -/
def standard (P : Program) (rank : Sym → Nat) (cls : Sym → List (List Var × Goal)) (fuel depth : Nat)
    (okIn : Name → Term → Bool) (low : Nat := 0) : Setting where
  rank := rank
  cls := cls
  neg := (outs P cls fuel depth).1
  col := (outs P cls fuel depth).2
  okIn := okIn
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

/-- **The standard setting is right for every program that satisfies the standing hypotheses**, if its order is that of `rank` and the
inputs that it lets in are values of their channels. -/
theorem standard_ok {P : Program} {cls : Sym → List (List Var × Goal)} {ℓ : Sym → Nat} {rank : Sym → Nat}
    (hP : P.Core13 cls ℓ) (hlt : ∀ v w, P.lt v w ↔ Term.Prec rank v w) {okIn : Name → Term → Bool} (hin : InOk P okIn)
    (fuel depth low : Nat) (Δ : NCtx) : (standard P rank cls fuel depth okIn low).Ok (P.spec cls ℓ) Δ where
  lt := hlt
  clauses := hP.preds
  procs := hP.procs
  input := hin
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
    (hP : P.Standing13 cls ℓ) (hlt : ∀ v w, P.lt v w ↔ Term.Prec rank v w) {okIn : Name → Term → Bool} (hin : InOk P okIn)
    {P₀ : Proc} (ht : Typed P.D VSet.empty Ctx.empty P.D.ext PCtx.empty P₀) (hc : P₀.TClosed) (hv : P₀.ValInst)
    {fuel depth low : Nat} {chs : List Choice} {trace : List Label13} {e : End}
    (h : checkTrace P (standard P rank cls fuel depth okIn low) P₀ chs trace e = true) :
    IsTrace (P.spec cls ℓ) P₀ trace e :=
  checkTrace_sound hP (standard_ok hP.toCore13 hlt hin fuel depth low) ht hc hv h

/-! ### Values that may come in -/

/-- A base type, in which no name occurs. -/
def Ty.isBase : Ty → Bool
  | .base _ => true
  | _ => false

theorem Ty.NameFree.of_isBase {D : Decls} {τ : Ty} (h : τ.isBase = true) : τ.NameFree D := by
  cases τ <;> first | (cases h; done) | (intro hn; cases hn)

theorem instOf_base {D : Decls} : ∀ (πs : List TParam) (τs : List Ty), (∀ τ, τ ∈ τs → τ.isBase = true) →
    InstSubst D (instOf πs τs)
  | [], _, _ => fun π h => Ty.NameFree.param D h
  | _ :: _, [], _ => fun π h => Ty.NameFree.param D h
  | π' :: πs, τ :: τs, h => fun π hπ => by
    unfold instOf
    split
    · exact .of_isBase (h τ List.mem_cons_self)
    · exact instOf_base πs τs (fun t ht => h t (List.mem_cons_of_mem _ ht)) π hπ

mutual

/-- Whether the term is a value of the type: of a base type, of a data type at base types, or a set of a base type. -/
def valueTy (D : Decls) : Term → Ty → Bool
  | .const (.int _), .base .int => true
  | .const (.int _), .base .rat => true
  | .const (.rat q), .base .rat => decide (q.den ≠ 1)
  | .const (.str _), .base .string => true
  | .const (.sym a), .data δ targs =>
    decide (D.constOf a = some δ) && targs.all Ty.isBase &&
      (match D.dataParams δ with | some πs => decide (targs.length = πs.length) | none => false)
  | .con g args, .data δ targs =>
    targs.all Ty.isBase &&
      (match D.conSig g, D.dataParams δ with
       | some (τs, δ'), some πs =>
         decide (δ' = δ ∧ targs.length = πs.length ∧ args.length = τs.length) &&
           valueTyL D args (τs.map (Ty.isubst (instOf πs targs)))
       | _, _ => false)
  | .setv vs, .set τ => τ.isBase && valueTyA D vs τ
  | _, _ => false

def valueTyL (D : Decls) : List Term → List Ty → Bool
  | t :: ts, τ :: τs => valueTy D t τ && valueTyL D ts τs
  | [], _ => true
  | _ :: _, [] => false

def valueTyA (D : Decls) : List Term → Ty → Bool
  | [], _ => true
  | t :: ts, τ => valueTy D t τ && valueTyA D ts τ

end

mutual

theorem valueTy_sound {D : Decls} {Γ : Ctx} : ∀ (t : Term) (τ : Ty), valueTy D t τ = true →
    HasTy D NCtx.empty Γ t τ
  | .const c, τ, h => by
    unfold valueTy at h
    split at h
    · rename_i e; cases e; exact .const .int
    · rename_i e; cases e; exact .const .intRat
    · rename_i e; cases e; exact .const (.rat (by simpa using h))
    · rename_i e; cases e; exact .const .str
    · rename_i a δ targs e
      cases e
      simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
      obtain ⟨⟨h₁, h₂⟩, h₃⟩ := h
      split at h₃
      · rename_i πs hπ
        exact .const (.sym h₁ hπ (by simpa using h₃) (instOf_base πs targs h₂))
      · cases h₃
    · rename_i e; cases e
    · rename_i e; cases e
    · cases h
  | .con g args, τ, h => by
    unfold valueTy at h
    split at h <;> rename_i e <;> try (cases e; done)
    · rename_i δ targs
      cases e
      simp only [Bool.and_eq_true, List.all_eq_true] at h
      obtain ⟨h₂, h₃⟩ := h
      split at h₃
      · rename_i τs δ' πs hs hπ
        simp only [Bool.and_eq_true, decide_eq_true_eq] at h₃
        obtain ⟨⟨rfl, h₄, h₅⟩, h₆⟩ := h₃
        exact .con ⟨τs, πs, hs, hπ, h₄, instOf_base πs targs h₂, rfl⟩ (by simpa using h₅) (valueTyL_sound args _ h₆)
      · cases h₃
    · cases h
  | .setv vs, τ, h => by
    unfold valueTy at h
    split at h <;> rename_i e <;> try (cases e; done)
    · rename_i σ
      cases e
      rw [Bool.and_eq_true] at h
      exact .set (valueTyA_sound vs σ h.2) (.of_isBase h.1)
    · cases h
  | .var _, _, h => by unfold valueTy at h; cases h
  | .name _, _, h => by unfold valueTy at h; cases h

theorem valueTyL_sound {D : Decls} {Γ : Ctx} : ∀ (ts : List Term) (τs : List Ty), valueTyL D ts τs = true →
    ∀ p, p ∈ ts.zip τs → HasTy D NCtx.empty Γ p.1 p.2
  | [], _, _ => fun p hp => by simp at hp
  | _ :: _, [], h => by cases h
  | t :: ts, τ :: τs, h => fun p hp => by
    unfold valueTyL at h
    rw [Bool.and_eq_true] at h
    rcases List.mem_cons.mp hp with hp | hp
    · rw [hp]; exact valueTy_sound t τ h.1
    · exact valueTyL_sound ts τs h.2 p hp

theorem valueTyA_sound {D : Decls} {Γ : Ctx} : ∀ (ts : List Term) (τ : Ty), valueTyA D ts τ = true →
    ∀ v, v ∈ ts → HasTy D NCtx.empty Γ v τ
  | [], _, _ => fun v hv => by cases hv
  | t :: ts, τ, h => fun v hv => by
    unfold valueTyA at h
    rw [Bool.and_eq_true] at h
    rcases List.mem_cons.mp hv with hv | hv
    · rw [hv]; exact valueTy_sound t τ h.1
    · exact valueTyA_sound ts τ h.2 v hv

end

/-- What may come in on a channel of the environment. -/
def okValue (D : Decls) (c : Name) (v : Term) : Bool :=
  match D.ext c with
  | some (.ch τ) => valueTy D v τ
  | _ => false

theorem okValue_ok (P : Program) : InOk P (okValue P.D) := by
  intro c v h
  unfold okValue at h
  split at h
  · rename_i τ he; exact ⟨τ, he, valueTy_sound v τ h⟩
  · cases h

end StreamLog
