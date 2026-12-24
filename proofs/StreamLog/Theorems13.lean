/-
StreamLog v0.13.12, §4.3: **Theorems 1 to 3 on the standing hypotheses of §4**.

`Program.WF13 P cls` collects what the specification says about a program (§4, "Standing
hypotheses"), on the clauses as written; its fields name the sections. `WTS13 P Δ S` is
`Δ ⊢ S` with closed types (§4.1, item 1) and with every procedure referred to at an instance of
value types. Under these two alone:

* **Theorem 1**: `theorem1_13_spec` (one step), `theorem1_13_spec_star`, and
  `initial_reach_13_spec` for everything that an execution of a well-typed program reaches;
* **Theorem 2**: `theorem2_13_spec`. The state is taken up to the names of its `ν`-binders, as
  §1.7 takes processes: it has a representative (`State13.Alpha`) in which the task steps, and
  every representative whose binders are apart is one (`theorem2_13_spec_apart`);
  `theorem2_13_spec_dead` for R-HALT-δ;
* **Theorem 3**: `theorem3_a_13_spec`, `theorem3_b_13_spec`, `theorem3_c_13_spec`, and
  `stable13_spec`.

What a premise of the older statements is replaced by:

* `Program.OutcomesTyped` says that `std::done` and `std::failed(⌜e⌝)` have the type
  `std::outcome`. It is about the prelude (§1.9) and not about traversals, and follows from its
  two declarations (`Decls.HasOutcome`, `outcomesTyped_of_prelude`).
* `ExtInhabited`: "external" means closed, name-free and inhabited, and *inhabited* is an
  inductive condition on types (§1.2), `Ty.Inhab`; an inhabited type has a value
  (`Ty.Inhab.value`).
* `VariantsExist`, `ProcVariantsExist`, `SetValuesExist`, `BulkSetsExist`: `Variants`,
  `ProcVariants`, `Order`, `ProgressClauses13`.
* `State13.BindersApart`: `Alpha13`.

What is left of Lemma 7 are the two facts about `ext(p)` that the program structure takes as a
parameter: its rows are typed (`Program.OkC.bulkTyped`) and `ext(p)(V̄)` is finite
(`ExtFinite`).

`Program.OkC.aggTyped`, on the outcomes of the sub-searches of aggregates, is not a condition on
a program either: `Program.reference P ℓ` is the program `P` whose outcomes are those of its own
traversals, level by level, whatever the parameters of `P` were, and it satisfies the hypothesis
(`Program.reference_okC`).
-/
import StreamLog.ProgressClauses13
import StreamLog.Alpha13
import StreamLog.Theorem3v13
import StreamLog.Outcomes

namespace StreamLog

/-! ### The prelude types of an outcome (§1.9) -/

/-- The declarations of `std::error` and `std::outcome` of the prelude (§1.9). -/
structure Decls.HasOutcome (D : Decls) : Prop where
  error : D.dataParams "std::error" = some []
  outcome : D.dataParams "std::outcome" = some []
  fail : D.conSig "std::fail" = some ([], "std::error")
  poisoned : D.conSig "std::poisoned" = some ([.data "std::error" []], "std::error")
  closed : D.conSig "std::closed" = some ([], "std::error")
  dropped : D.conSig "std::dropped" = some ([], "std::error")
  aborted : D.conSig "std::aborted" = some ([], "std::error")
  done : D.conSig "std::done" = some ([], "std::outcome")
  failed : D.conSig "std::failed" = some ([.data "std::error" []], "std::outcome")

section Prelude

variable {D : Decls} {Δ : NCtx}

theorem instSubst_nil : InstSubst D (instOf [] []) := by
  intro π hπ hn
  cases hn with
  | param h => rw [hπ] at h; cases h

theorem HasTy.con_nil {g δ : Sym} (hg : D.conSig g = some ([], δ))
    (hδ : D.dataParams δ = some []) : HasTy D Δ Ctx.empty (.con g []) (.data δ []) :=
  .con (τs := []) ⟨[], [], hg, hδ, rfl, instSubst_nil, rfl⟩ rfl (fun _ h => by cases h)

theorem HasTy.con_error {g δ : Sym} {t : Term}
    (hg : D.conSig g = some ([.data "std::error" []], δ)) (hδ : D.dataParams δ = some [])
    (ht : HasTy D Δ Ctx.empty t (.data "std::error" [])) :
    HasTy D Δ Ctx.empty (.con g [t]) (.data δ []) :=
  .con (τs := [.data "std::error" []]) ⟨_, [], hg, hδ, rfl, instSubst_nil, rfl⟩ rfl
    (fun p hp => by cases List.mem_singleton.mp hp; exact ht)

/-- `⌜e⌝ : std::error`. -/
theorem Decls.HasOutcome.err (h : D.HasOutcome) :
    ∀ e : Err, HasTy D Δ Ctx.empty e.toTerm (.data "std::error" [])
  | .fail => .con_nil h.fail h.error
  | .closed => .con_nil h.closed h.error
  | .dropped => .con_nil h.dropped h.error
  | .aborted => .con_nil h.aborted h.error
  | .poisoned e => .con_error h.poisoned h.error (h.err e)

/-- **What a group reports is a value of `std::outcome`**, from the declarations of §1.9. -/
theorem outcomesTyped_of_prelude {P : Program} (h : P.D.HasOutcome) : P.OutcomesTyped := by
  intro Δ o
  cases o with
  | none => exact .con_nil h.done h.outcome
  | some e => exact .con_error h.failed h.outcome (h.err e)

end Prelude

/-- Terms typed in the empty world hold no names. -/
theorem TyL.names_nil {D : Decls} {Γ : Ctx} {ts : List Term} {τs : List Ty}
    (h : TyL D NCtx.empty Γ ts τs) : Term.namesL ts = [] := by
  induction h with
  | nil => rfl
  | cons ht _ ih => simp only [Term.namesL, ht.names_nil, ih, List.append_nil]

/-! ### Inhabited types (§1.2) -/

/-- The *inhabited* types: the least set with the base types, the set types, and the data
instances that have a constant or a constructor all of whose argument types are inhabited. -/
inductive Ty.Inhab (D : Decls) : Ty → Prop where
  | base (b : BaseTy) : Ty.Inhab D (.base b)
  | set (τ : Ty) : Ty.Inhab D (.set τ)
  | const {a δ : Sym} {πs : List TParam} {targs : List Ty} :
      D.constOf a = some δ → D.dataParams δ = some πs → targs.length = πs.length →
      InstSubst D (instOf πs targs) → Ty.Inhab D (.data δ targs)
  | con {g δ : Sym} {τs targs : List Ty} :
      D.ConInst g τs δ targs → (∀ τ, τ ∈ τs → Ty.Inhab D τ) → Ty.Inhab D (.data δ targs)

theorem exists_args {D : Decls} : ∀ τs : List Ty,
    (∀ τ, τ ∈ τs → ∃ v, HasTy D NCtx.empty Ctx.empty v τ) →
    ∃ vs : List Term, vs.length = τs.length ∧
      ∀ p, p ∈ vs.zip τs → HasTy D NCtx.empty Ctx.empty p.1 p.2
  | [], _ => ⟨[], rfl, fun _ h => by cases h⟩
  | τ :: τs, h => by
    obtain ⟨v, hv⟩ := h τ List.mem_cons_self
    obtain ⟨vs, hl, hvs⟩ := exists_args τs (fun τ' h' => h τ' (List.mem_cons_of_mem _ h'))
    refine ⟨v :: vs, by simp [hl], fun p hp => ?_⟩
    rcases List.mem_cons.mp hp with rfl | hp
    · exact hv
    · exact hvs p hp

/-- **An inhabited name-free type has a value**, in the empty world (§1.2). -/
theorem Ty.Inhab.value {D : Decls} {τ : Ty} (h : τ.Inhab D) :
    τ.NameFree D → ∃ v, HasTy D NCtx.empty Ctx.empty v τ := by
  induction h with
  | base b =>
    intro _
    cases b with
    | int => exact ⟨_, .const (.int (n := 0))⟩
    | rat => exact ⟨_, .const (.intRat (n := 0))⟩
    | string => exact ⟨_, .const (.str (s := ""))⟩
  | set τ => exact fun hn => ⟨.setv [], .set (fun _ h => by cases h) (fun h => hn (.set h))⟩
  | const hc hd hl hi => exact fun _ => ⟨_, .const (.sym hc hd hl hi)⟩
  | @con g δ τs targs hc _ ih =>
    intro hn
    obtain ⟨vs, hl, hvs⟩ := exists_args τs (fun τ hτ => ih τ hτ (fun hn' => by
      obtain ⟨τs₀, πs, hg, hd, hlen, _, rfl⟩ := hc
      obtain ⟨τ₀, hτ₀, rfl⟩ := List.mem_map.mp hτ
      exact hn (.data hg hd hlen hτ₀ hn')))
    exact ⟨_, .con hc hl hvs⟩

/-- The payload types of `Ext` are external (§1.2, §1.6): closed (`Decls.ExtClosed`), and
name-free and inhabited. -/
def Decls.ExtExternal (D : Decls) : Prop :=
  ∀ c τ, D.ext c = some (.ch τ) → τ.NameFree D ∧ τ.Inhab D

theorem extInhabited_of_external {P : Program} (h : P.D.ExtExternal) : ExtInhabited P :=
  fun c τ hc => (h c τ hc).2.value (h c τ hc).1

/-! ### The standing hypotheses -/

/-- **A well-formed and well-typed program** (§4, "Standing hypotheses"), on the clauses as
written. -/
structure Program.WF13 (P : Program) (cls : Sym → List (List Var × Goal)) : Prop where
  /-- the declarations are well-formed, every clause as written is well-typed (§2.4, §2.5), the
  built-ins satisfy (B1)–(B4) (§1.8), and the rows of `ext(p)` are typed (Lemma 7) -/
  ok : P.OkC cls
  /-- S-CALL takes the variants of §1.7 -/
  preds : ∀ p cs, P.predVariants p cs ↔ clauseVariants P.D cls p cs
  /-- R-PROC takes the variants of §1.7 -/
  procs : ∀ q ys B, P.procVariant q ys B ↔ procVariants P.D q ys B
  /-- every procedure has its clause (§1.6) -/
  defined : P.D.ProcsDefined
  /-- the instances written in the clauses are value types (§1.2, §1.9) -/
  instances : ∀ q ys B, P.D.procClause q = some (ys, B) → B.ValInst
  /-- the prelude declares `std::error` and `std::outcome` (§1.9) -/
  prelude : P.D.HasOutcome
  /-- the payload types of `Ext` are external (§1.2, §1.6) -/
  external : P.D.ExtExternal
  /-- `≺` is a strict total order on the name-free values of each type (§1.2) -/
  order : P.OrderOk
  /-- only declared predicates have an extension (§3.6) -/
  bulkDecl : ∀ p ā, P.bulkExt p ā → P.D.predSig p ≠ none
  /-- `ext(p)(V̄)` is finite (Lemma 7(a)) -/
  finite : ExtFinite P

/-- `Δ ⊢ S` of §4.1: with closed types, and with procedures at instances of value types. -/
structure WTS13 (P : Program) (Δ : NCtx) (S : State13) : Prop where
  typed : WTC13 P Δ S
  instances : S.ValInst

section Theorems

variable {P : Program} {cls : Sym → List (List Var × Goal)} {Δ : NCtx} {S S' : State13}

namespace Program.WF13

theorem outcomes (hP : P.WF13 cls) : P.OutcomesTyped := outcomesTyped_of_prelude hP.prelude

theorem variantsVal (hP : P.WF13 cls) : VariantsVal P :=
  variantsVal_of_clauses hP.ok.variants hP.instances

theorem predVariantsExist (hP : P.WF13 cls) : VariantsExist P :=
  variantsExist_of_clauses hP.preds

theorem procVariantsAt (hP : P.WF13 cls) : ProcVariantsAt P :=
  procVariantsAt_of_clauses hP.procs hP.ok.clauses hP.ok.extFin hP.defined

theorem extInhabited (hP : P.WF13 cls) : ExtInhabited P := extInhabited_of_external hP.external

/-- The rows of `ext(p)` hold no names. -/
theorem bulkNames (hP : P.WF13 cls) : P.BulkNames := by
  intro p ā hā n hn
  cases hs : P.D.predSig p with
  | none => exact absurd hs (hP.bulkDecl p ā hā)
  | some sig₀ =>
    have ht := hP.ok.bulkTyped ⟨p, Inst.id⟩ _ ā ⟨sig₀, hs, instSubst_nil, rfl⟩ hā
    rw [ht.names_nil] at hn
    cases hn

end Program.WF13

/-! ### Theorem 1 -/

/-- **Theorem 1 (preservation), v0.13.** If `Δ ⊢ S` and `S —ℓ→ S'`, then `Δ' ⊢ S'` for some
`Δ' ⊇ Δ`; the types stay closed. -/
theorem theorem1_13_spec (hP : P.WF13 cls) (h : WTS13 P Δ S) {ℓ : Label13} {i : Ident}
    (hs : TStep13 P S ℓ i S') : ∃ Δ', Δ.Le Δ' ∧ WTS13 P Δ' S' := by
  obtain ⟨Δ', hle, h'⟩ := theorem1_closed_13 hP.ok.ok hP.outcomes hP.ok.dataWF hP.ok.extClosed
    hP.ok.variants.closed h.typed hs
  exact ⟨Δ', hle, h', step13_valInst hP.variantsVal hs h.instances⟩

/-- Theorem 1 for the step relation with the outcomes `✓` and `δ`. -/
theorem theorem1_13_spec_step (hP : P.WF13 cls) (h : WTS13 P Δ S) {ℓ : Label13}
    {o : Option State13} (hs : Step13 P S ℓ o) :
    (o = none ∧ (ℓ = .ok ∨ ℓ = .dead)) ∨ ∃ S' Δ', o = some S' ∧ Δ.Le Δ' ∧ WTS13 P Δ' S' := by
  cases hs with
  | task hs =>
    obtain ⟨Δ', hle, h'⟩ := theorem1_13_spec hP h hs
    exact .inr ⟨_, Δ', rfl, hle, h'⟩
  | haltOk _ => exact .inl ⟨rfl, .inl rfl⟩
  | haltDead _ _ => exact .inl ⟨rfl, .inr rfl⟩

theorem theorem1_13_spec_star (hP : P.WF13 cls) (h : WTS13 P Δ S)
    (hs : Star (fun A B => ∃ ℓ i, TStep13 P A ℓ i B) S S') :
    ∃ Δ', Δ.Le Δ' ∧ WTS13 P Δ' S' := by
  induction hs with
  | refl => exact ⟨Δ, NCtx.Le.refl Δ, h⟩
  | tail _ hst ih =>
    obtain ⟨Δ₁, hle₁, h₁⟩ := ih
    obtain ⟨ℓ, i, hst'⟩ := hst
    obtain ⟨Δ₂, hle₂, h₂⟩ := theorem1_13_spec hP h₁ hst'
    exact ⟨Δ₂, fun n σ hn => hle₂ n σ (hle₁ n σ hn), h₂⟩

/-- `Δ₀ ⊢ S₀` for a main process that is typed under `Δ₀` and in which every written type is
closed and every procedure is taken at value types (§1.9, §2.5). -/
theorem initial_13_spec (hP : P.WF13 cls) {P₀ : Proc}
    (hmain : Typed P.D VSet.empty Ctx.empty P.D.ext PCtx.empty P₀) (h₀ : P₀.TClosed)
    (hv : P₀.ValInst) (i₀ : Ident) : WTS13 P P.D.ext (State13.initial P₀ i₀) :=
  ⟨initial_wtc_13 hP.ok.dataWF hP.ok.extClosed hmain h₀ i₀, initial_valInst hv i₀⟩

/-- **Every state that an execution of a well-typed program reaches is well-typed.** -/
theorem initial_reach_13_spec (hP : P.WF13 cls) {P₀ : Proc}
    (hmain : Typed P.D VSet.empty Ctx.empty P.D.ext PCtx.empty P₀) (h₀ : P₀.TClosed)
    (hv : P₀.ValInst) (i₀ : Ident)
    (hs : Star (fun A B => ∃ ℓ i, TStep13 P A ℓ i B) (State13.initial P₀ i₀) S) :
    ∃ Δ', P.D.ext.Le Δ' ∧ WTS13 P Δ' S :=
  theorem1_13_spec_star hP (initial_13_spec hP hmain h₀ hv i₀) hs

/-! ### Theorem 2 -/

/-- Theorem 2 for a representative whose binders are apart. -/
theorem theorem2_13_spec_apart (hP : P.WF13 cls) (h : WTS13 P Δ S) (hap : S.BindersApart)
    {i : Ident} {t : Task} (hi : S.T i = some t)
    (hst : t.st = .run ∨ ∃ Ξ A, t.st = .srch Ξ A) :
    ∃ ℓ S', TStep13 P S ℓ i S' ∧ ℓ ≠ .ok ∧ ℓ ≠ .dead := by
  obtain ⟨Pis, hw⟩ := h.typed.wt
  exact theorem2_13C hP.ok.ok hP.predVariantsExist hP.procVariantsAt hP.order hP.finite
    hP.extInhabited hw.toWTW13U h.instances hap hi hst

/-- **A well-typed state has a well-typed representative with the binders of distinct tasks
apart.** -/
theorem exists_apart_13_spec (hP : P.WF13 cls) (h : WTS13 P Δ S) :
    ∃ S₁, S.Alpha S₁ ∧ WTS13 P Δ S₁ ∧ S₁.BindersApart := by
  obtain ⟨Pis, hw⟩ := h.typed.wt
  obtain ⟨f, ha, hw', hap⟩ := exists_apart13 hP.ok.ok hw
  refine ⟨_, ha, ⟨WT13.toC hP.ok.dataWF hP.ok.extClosed ⟨Pis, hw'⟩ h.typed.closed ?_, ?_⟩, hap⟩
  · intro i t hi
    obtain ⟨t₀, ht₀, rfl⟩ := State13.renTasks_some hi
    exact (h.typed.tclosed i t₀ ht₀).ren _ _
  · intro i t hi
    obtain ⟨t₀, ht₀, rfl⟩ := State13.renTasks_some hi
    exact (h.instances i t₀ ht₀).ren _ _

/-- **Theorem 2 (progress), v0.13.** If `Δ ⊢ S` and the task `i` is in status `run` or `srch`,
then `S`, up to the names of its `ν`-binders, has a step of `i` with a program label. -/
theorem theorem2_13_spec (hP : P.WF13 cls) (h : WTS13 P Δ S) {i : Ident} {t : Task}
    (hi : S.T i = some t) (hst : t.st = .run ∨ ∃ Ξ A, t.st = .srch Ξ A) :
    ∃ S₁, S.Alpha S₁ ∧ WTS13 P Δ S₁ ∧
      ∃ ℓ S', TStep13 P S₁ ℓ i S' ∧ ℓ ≠ .ok ∧ ℓ ≠ .dead := by
  obtain ⟨S₁, ha, h₁, hap⟩ := exists_apart_13_spec hP h
  obtain ⟨f, _, rfl⟩ := id ha
  exact ⟨_, ha, h₁, theorem2_13_spec_apart hP h₁ hap (State13.renTasks_of hi) hst⟩

/-- **R-HALT-δ applies only when every task is suspended**: if no representative of a
well-typed state has a step, no task is in status `run` or `srch`. -/
theorem theorem2_13_spec_dead (hP : P.WF13 cls) (h : WTS13 P Δ S)
    (hno : ¬ ∃ S₁, S.Alpha S₁ ∧ ∃ ℓ i S', TStep13 P S₁ ℓ i S') {i : Ident} {t : Task}
    (hi : S.T i = some t) : t.st.Suspended := by
  have key : ¬ (t.st = .run ∨ ∃ Ξ A, t.st = .srch Ξ A) := fun hst => by
    obtain ⟨S₁, ha, _, ℓ, S', hs, _⟩ := theorem2_13_spec hP h hi hst
    exact hno ⟨S₁, ha, ℓ, i, S', hs⟩
  cases hs : t.st with
  | run => exact absurd (.inl hs) key
  | srch Ξ A => exact absurd (.inr ⟨Ξ, A, hs⟩) key
  | waitf _ => trivial
  | waitc _ => trivial
  | blk _ => trivial

/-! ### Theorem 3 -/

/-- **Theorem 3(a), v0.13**, in every state reachable from a well-typed one: a task whose head
is a bind binds a concrete `φ!` with `Φ(φ) = None`. -/
theorem theorem3_a_13_spec (hP : P.WF13 cls) (h : WTS13 P Δ S)
    (hst : Star (fun A B => ∃ ℓ i, TStep13 P A ℓ i B) S S') {i : Ident} {w : Cap} {t : Term}
    {Q : Proc} {s : Status} (hi : S'.T i = some ⟨.act (.bind w t) Q, s⟩) :
    ∃ φ, w = .fut φ ∧ S'.Φ φ = some .unbound :=
  theorem3_a_13_reach hP.ok.ok hP.outcomes h.typed.wt hst hi

/-- **Theorem 3(b), v0.13**, in every state reachable from a well-typed one: each unresolved
future has exactly one owner. -/
theorem theorem3_b_13_spec (hP : P.WF13 cls) (h : WTS13 P Δ S)
    (hst : Star (fun A B => ∃ ℓ i, TStep13 P A ℓ i B) S S') {φ : Name}
    (hφ : S'.Φ φ = some .unbound) : ∃ Δ' Pis', WTW13 P Δ' S' Pis' ∧ OneOwner13 S' Pis' φ :=
  theorem3_b_13_reach hP.ok.ok hP.outcomes h.typed.wt hst hφ

/-- **Theorem 3(c), v0.13**: in a fair maximal execution from a well-typed state, a task that
stays in `waitf(φ)` sees `φ` unresolved, with exactly one owner, from then on. -/
theorem theorem3_c_13_spec (hP : P.WF13 cls) (E : AExec13 P) (h0 : WTS13 P Δ (E.S 0))
    (hmax : E.Maximal) (hfair : E.Fair) {i : Ident} {k : Nat} {φ : Name}
    (hstay : ∀ n, k ≤ n → E.InRange n → ∃ Q, (E.S n).T i = some ⟨Q, .waitf φ⟩) :
    ∀ n, k ≤ n → E.InRange n → (E.S n).Φ φ = some .unbound ∧
      ∃ Δ' Pis, WTW13 P Δ' (E.S n) Pis ∧ OneOwner13 (E.S n) Pis φ :=
  theorem3_c_13 hP.ok.ok hP.outcomes E h0.typed.wt hmax hfair hstay

/-- **The three stable conditions of §3.7**: a closed channel stays closed, an abandoned one
abandoned, a doomed task doomed. -/
theorem stable13_spec (hP : P.WF13 cls) (h : WTS13 P Δ S) {ℓ : Label13} {j : Ident}
    (hs : TStep13 P S ℓ j S') :
    (∀ c, Closed S c → Closed S' c) ∧ (∀ c, Abandoned S c → Abandoned S' c) ∧
      (∀ i, Doomed S i → S.T i ≠ none → S'.T i ≠ none → Doomed S' i) :=
  stable13 hP.ok.ok hP.bulkNames h.typed.wt hs

end Theorems

/-! ### The program whose sub-searches are its own traversals -/

/-- `P` with the outcomes of negated calls and aggregates taken from the traversals, level by
level (§3.4: the rules are well-defined, level by level), whatever the outcomes were that `P`
came with. -/
noncomputable def Program.reference (P : Program) (ℓ : Sym → Nat) : Program :=
  (P.withOutcomes (fun _ _ => .infinite) (fun _ _ _ => .infinite)).leveled ℓ

section Reference

variable {P : Program} {cls : Sym → List (List Var × Goal)} {ℓ : Sym → Nat}

/-- The hypotheses of `Program.OkC` without the one on the outcomes of aggregates
(`Program.AggTyped`). -/
structure Program.OkD (P : Program) (cls : Sym → List (List Var × Goal)) : Prop where
  extCh : ∀ c σ, P.D.ext c = some σ → ∃ τ, σ = .ch τ
  extFin : ∃ l : List Name, ∀ c, P.D.ext c ≠ none → c ∈ l
  dataWF : P.D.DataWF
  extClosed : P.D.ExtClosed
  clauses : P.ClausesOk cls
  variants : P.VariantsOf cls
  bulkTyped : ∀ p sig ā, HasPredSig P.D (.user p) sig → P.bulkExt p.sym ā →
    TyL P.D NCtx.empty Ctx.empty ā (sig.map Prod.snd)
  builtins : BuiltinsOk P

/-- Where no aggregate has an outcome the hypothesis on them is void. -/
theorem Program.OkD.base (h : P.OkD cls) :
    (P.withOutcomes (fun _ _ => .infinite) (fun _ _ _ => .infinite)).OkC cls where
  extCh := h.extCh
  extFin := h.extFin
  dataWF := h.dataWF
  extClosed := h.extClosed
  clauses := ⟨h.clauses.pred, h.clauses.proc⟩
  variants := h.variants.withOutcomes _ _
  bulkTyped := h.bulkTyped
  builtins := h.builtins.withOutcomes _ _
  aggTyped := by
    intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hc _
    exact nomatch hc

/-- **The hypothesis on the outcomes of aggregates holds** of the program whose outcomes are
those of its traversals: for stratified clauses, `agg` of §3.4 (`AggValues`), and built-ins
that are sets of tuples of values. -/
theorem Program.reference_okC (h : P.OkD cls) (hI : P.InterpGround)
    (hvar : ∀ p cs, P.predVariants p cs ↔ clauseVariants P.D cls p cs) (hAV : P.AggValues)
    (hs : Stratified cls ℓ) : (P.reference ℓ).OkC cls :=
  Program.leveled_okC h.base hI hvar hAV hs

end Reference

end StreamLog
