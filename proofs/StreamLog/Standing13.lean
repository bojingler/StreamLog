/-
StreamLog v0.13.12, §4: **Theorems 1 to 3 on the standing hypotheses alone**.

`Program.WF13` (`Theorems13.lean`) still has three fields that are results of the
specification and not hypotheses of §4: the rows of `ext(p)` are typed and finitely many
(Lemma 7), and the outcomes of aggregates are typed. This file proves them.

* `Program.ExtOf`: the extension `ext(p)(V̄)` of §3.6. By Lemma 7(b) (`lemma7_v12`) it is the
  perfect model of the empty world, at relation arguments that are values of their types.
* `Program.spec`: the program of the specification. Its bulk queries read `ext(p)`, and its
  negated calls and aggregates have the outcomes of the traversals of the levels below (§3.4),
  whatever a given `P` had in these places.
* `Program.Core13`: the standing hypotheses of §4 on the declarations, the clauses as written, the
  built-ins, the order and the levels, with eligibility as far as finiteness needs it (`FlatFor`)
  and of `agg(S)` only that its values are typed. No field speaks of an extension, of an outcome,
  of a reachable state, or of a traversal.
* **`Program.Standing13`: the standing hypotheses of §4**: `Program.Core13`, the definition of
  *flat* of §3.6 as it is written (`Flat36`, `Flat13.lean`), and two facts of the definition of
  `agg(S)` (§3.4): it is a function of the set `S` (`Program.AggSet`), and `min(S)` and `max(S)`
  are first components of tuples of `S` (`Program.AggPicks`). The proofs of Theorem 4(b), of
  Theorem 5(a), (b) and of the rounds of Lemma 7(a) use the first two of these three, the proof
  that the rows of `ext(p)` hold constants (`Constants13.lean`) the first and the third.
* `Program.Core13.wf`: the program of the specification satisfies `Program.WF13`.
* `theorem1_v13`, `theorem2_v13`, `theorem2_dead_v13`, `theorem3_a_v13`, `theorem3_b_v13`,
  `theorem3_c_v13`; `initial_v13` and `reachable_v13` give the typed states they start from. They
  need `Program.Core13` only, so they hold under `Program.Standing13` (`Standing13.toCore13`).
-/
import StreamLog.Flat13
import StreamLog.Theorem4v12

namespace StreamLog

/-- **`ext(p)(V̄)`** (§3.6), as the set of rows `ā` with `V̄` at the relation positions: `p` is
eligible, `V̄` are values of the types of the relation positions, and the atom is in the
perfect model built with name-free witnesses, which is the model of every world (Lemma 7(b)). -/
def Program.ExtOf (P : Program) (cls : Sym → List (List Var × Goal)) (ℓ : Sym → Nat) (p : Sym)
    (ā : List Term) : Prop :=
  P.D.gpuEligible p ∧ ∃ sig, P.D.predSig p = some sig ∧ ā.length = sig.length ∧
    InpVW P.D NCtx.empty sig ā ∧ PerfectModel P cls NCtx.empty ℓ ⟨p, Inst.id⟩ ā

/-- `P` with the extensions `E`. -/
def Program.withExt (P : Program) (E : Sym → List Term → Prop) : Program := { P with bulkExt := E }

section Ext

variable {P : Program} {cls : Sym → List (List Var × Goal)} {ℓ : Sym → Nat}

theorem instSubst_id {D : Decls} : InstSubst D Inst.id := fun _ h => Ty.NameFree.param D h

/-- **Lemma 7(a), the rows are constants of their types**: a row of `ext(p)` is typed in the
empty world. -/
theorem extOf_typed (hok : P.ClausesOk cls) (hD : P.D.DataWF) (hB : BuiltinsOk P)
    (hAV : P.AggValues) (hs : Stratified cls ℓ)
    (hF : ∀ p, P.D.gpuEligible p → ∃ ρ, FlatFor P.D cls ρ p) {p : Ref} {sig : List (IO × Ty)}
    {ā : List Term} (hsig : HasPredSig P.D (.user p) sig) (h : P.ExtOf cls ℓ p.sym ā) :
    TyL P.D NCtx.empty Ctx.empty ā (sig.map Prod.snd) := by
  obtain ⟨sig₀, hsig₀, _, rfl⟩ := hsig
  obtain ⟨hel, sig', hsig', hl, hin, hm⟩ := h
  rw [hsig₀] at hsig'
  cases hsig'
  obtain ⟨ρ, F⟩ := hF p.sym hel
  obtain ⟨sig', hsig', hcl⟩ := F.sig p.sym .refl
  rw [hsig₀] at hsig'
  cases hsig'
  rw [Schema.inst_of_closed hcl]
  exact AllVW.tyL hl ((lemma7_v12 hok hD hB hAV hs NCtx.empty (r := ⟨p.sym, Inst.id⟩)
    ⟨sig₀, hsig₀, instSubst_id, (Schema.inst_id sig₀).symm⟩ hl hin).2 hm)

theorem BuiltinsOk.withModel' {M : Interp} (h : BuiltinsOk P) : BuiltinsOk (P.withModel M) :=
  h.withOutcomes _ _

/-- The tuple with `vin` at the `+` positions and `wout` at the `−` positions. -/
def weave : List IO → List Term → List Term → List Term
  | .inp :: ms, v :: vs, ws => v :: weave ms vs ws
  | .out :: ms, vs, w :: ws => w :: weave ms vs ws
  | _, _, _ => []

theorem weave_pick : ∀ (ms : List IO) (as : List Term), as.length = ms.length →
    weave ms (pick .inp ms as) (pick .out ms as) = as
  | [], [], _ => rfl
  | .inp :: ms, a :: as, h => by
    simp only [pick, ite_true, reduceCtorEq, ite_false, weave]
    rw [weave_pick ms as (by simpa using h)]
  | .out :: ms, a :: as, h => by
    simp only [pick, ite_true, reduceCtorEq, ite_false, weave]
    rw [weave_pick ms as (by simpa using h)]
  | [], _ :: _, h => by simp at h
  | _ :: _, [], h => by simp at h

/-- **Lemma 7(a), finiteness**: `ext(p)(V̄)` is finite, for every eligible `p` of §3.6 and all
relation arguments `V̄`. -/
theorem extOf_finite (hok : P.ClausesOk cls) (hB : BuiltinsOk P) (hs : Stratified cls ℓ)
    (hfp : ∃ l : List Sym, ∀ q, cls q ≠ [] → q ∈ l)
    (hF : ∀ p, P.D.gpuEligible p → ∃ ρ, FlatFor P.D cls ρ p) {p : Sym} {sig : List (IO × Ty)}
    (hsig : P.D.predSig p = some sig) (hel : P.D.gpuEligible p) (V : List Term) :
    ∃ l : List (List Term), ∀ ā, P.ExtOf cls ℓ p ā → pick .inp (sig.map Prod.fst) ā = V →
      ā ∈ l := by
  obtain ⟨ρ, F⟩ := hF p hel
  have hfin := flat_finite (P := P.withModel (PerfectModel P cls NCtx.empty ℓ)) (Δ := NCtx.empty)
    hok.withModel hB.withModel' hfp F (ρ p) p rfl .refl
  obtain ⟨l, hl⟩ := hfin sig hsig V
  refine ⟨l.map (weave (sig.map Prod.fst) V), fun ā h hV => ?_⟩
  obtain ⟨_, sig', hsig', hlen, _, hm⟩ := h
  rw [hsig] at hsig'
  cases hsig'
  refine List.mem_map.2 ⟨_, hl ā ((PerfectModel.fixpoint hs _ ā).1 hm) hV, ?_⟩
  rw [← hV]
  exact weave_pick _ _ (by rw [hlen, List.length_map])

/-! ### The perfect model does not read the extensions -/

theorem Derives.withExt (E : Sym → List Term → Prop) {W : Ty → Term → Prop} {σ : Subst}
    {G : Goal} (h : Derives P cls W σ G) : Derives (P.withExt E) cls W σ G := by
  induction h with
  | nil => exact .nil
  | unify he _ ih => exact .unify he ih
  | ex v hv _ ih => exact .ex v hv ih
  | builtin hb hc _ ih => exact .builtin hb hc ih
  | call σ' hc hlen hpar _ _ ihb ihg => exact .call σ' hc hlen hpar ihb ihg
  | neg hn _ ih => exact .neg hn ih
  | agg ha _ ih => exact .agg ha ih

theorem ModelAt.withExt (E : Sym → List Term → Prop) (Δ : NCtx) :
    ModelAt (P.withExt E) cls Δ = ModelAt P cls Δ := by
  funext p vs
  exact propext ⟨fun h => Derives.withExt (P := P.withExt E) P.bulkExt h,
    fun h => Derives.withExt E h⟩

theorem Perf.withExt (E : Sym → List Term → Prop) (Δ : NCtx) :
    ∀ n, Perf (P.withExt E) cls Δ n = Perf P cls Δ n
  | 0 => rfl
  | n + 1 => by
    show ModelAt ((P.withModel (Perf (P.withExt E) cls Δ n)).withExt E) cls Δ =
      ModelAt (P.withModel (Perf P cls Δ n)) cls Δ
    rw [ModelAt.withExt, Perf.withExt E Δ n]

theorem PerfectModel.withExt (E : Sym → List Term → Prop) (Δ : NCtx) :
    PerfectModel (P.withExt E) cls Δ ℓ = PerfectModel P cls Δ ℓ := by
  funext q vs
  show Perf (P.withExt E) cls Δ _ q vs = Perf P cls Δ _ q vs
  rw [Perf.withExt]

theorem Program.IsValue.of_lt {P' : Program} (hlt : P'.lt = P.lt) {t : Term}
    (h : P'.IsValue t) : P.IsValue t := by
  induction h with
  | const => exact .const
  | name => exact .name
  | con _ ih => exact .con ih
  | setv hc _ ih => exact .setv (by unfold Program.canonical at hc ⊢; rwa [hlt] at hc) ih

end Ext

/-! ### The program of the specification -/

/-- **The program of the specification** for the declarations, clauses, variants, order and
built-ins of `P`: `tabled all` and `@gpu all` read `ext(p)` (§3.6), and S-NOT and S-AGG the
traversals of the levels below (§3.4). -/
noncomputable def Program.spec (P : Program) (cls : Sym → List (List Var × Goal))
    (ℓ : Sym → Nat) : Program :=
  (P.withExt (P.ExtOf cls ℓ)).reference ℓ

/-- **The core of the standing hypotheses of §4**, on the clauses as written: what Theorems 1 to 3
need. `ℓ` numbers the levels of the stratification (§1.6). -/
structure Program.Core13 (P : Program) (cls : Sym → List (List Var × Goal))
    (ℓ : Sym → Nat) : Prop where
  /-- `Ext` is a finite set of channels (§1.6), -/
  extCh : ∀ c σ, P.D.ext c = some σ → ∃ τ, σ = .ch τ
  extFin : ∃ l : List Name, ∀ c, P.D.ext c ≠ none → c ∈ l
  /-- whose payload types are closed and external (§1.2, §1.6). -/
  extClosed : P.D.ExtClosed
  external : P.D.ExtExternal
  /-- The data declarations are well-formed (§1.2, §1.9), -/
  dataWF : P.D.DataWF
  /-- the prelude is there (§1.9), -/
  prelude : P.D.HasOutcome
  /-- every procedure has its clause (§1.6), -/
  defined : P.D.ProcsDefined
  /-- and the program has finitely many clauses (§1.6). -/
  finite : ∃ l : List Sym, ∀ q, cls q ≠ [] → q ∈ l
  /-- Every clause as written is well-typed and well-moded (§2.4, §2.5), -/
  clauses : P.ClausesOk cls
  /-- with value types for the type parameters at its calls (§1.2, §1.9). -/
  instances : ∀ q ys B, P.D.procClause q = some (ys, B) → B.ValInst
  /-- Negated calls and aggregates are stratified (§1.6). -/
  strat : Stratified cls ℓ
  /-- What is declared eligible creates values outside recursion only (§3.6), which is what the
  finiteness of its extension needs. -/
  flat : ∀ p, P.D.gpuEligible p → ∃ ρ, FlatFor P.D cls ρ p
  /-- S-CALL and R-PROC take the variants of §1.7. -/
  preds : ∀ p cs, P.predVariants p cs ↔ clauseVariants P.D cls p cs
  procs : ∀ q ys B, P.procVariant q ys B ↔ procVariants P.D q ys B
  /-- `≺` is a strict total order on the name-free values of each type (§1.2). -/
  order : P.OrderOk
  /-- The built-ins satisfy (B1) to (B4) and relate values (§1.8), -/
  builtins : BuiltinsOk P
  interp : P.InterpGround
  /-- and `agg(S)` is a value of the result type (§2.4, §3.4). -/
  aggregates : P.AggValues

/-- `min(S)` and `max(S)` are first components of tuples of `S` (§3.4: "the `≺`-least first
component", "the `≺`-greatest first component"). -/
def Program.AggPicks (P : Program) : Prop :=
  ∀ k S v, k = .min ∨ k = .max → P.aggregate k S = some v → ∃ w ws, w :: ws ∈ S ∧ w = v

/-- **The standing hypotheses of §4**, on the clauses as written. `ℓ` numbers the levels of the
stratification (§1.6). (`flat` of `Program.Core13` follows from `eligible`: `Flat36.flatFor`.) -/
structure Program.Standing13 (P : Program) (cls : Sym → List (List Var × Goal))
    (ℓ : Sym → Nat) : Prop extends Program.Core13 P cls ℓ where
  /-- What is declared eligible is flat, with everything that is reachable from it (§3.6). -/
  eligible : ∀ p, P.D.gpuEligible p → ∃ ρ, Flat36 P.D cls ρ p
  /-- `agg(S)` is a function of the *set* `S` (§3.4), -/
  aggSet : P.AggSet
  /-- and `min(S)` and `max(S)` are first components of tuples of `S` (§3.4). -/
  aggPicks : P.AggPicks

section Standing

variable {P : Program} {cls : Sym → List (List Var × Goal)} {ℓ : Sym → Nat}

theorem Program.Core13.okD (h : P.Core13 cls ℓ) :
    (P.withExt (P.ExtOf cls ℓ)).OkD cls where
  extCh := h.extCh
  extFin := h.extFin
  dataWF := h.dataWF
  extClosed := h.extClosed
  clauses := ⟨h.clauses.pred, h.clauses.proc⟩
  variants := variantsOf_of_clauses h.preds h.procs
  bulkTyped := fun _ _ _ hsig hb =>
    extOf_typed h.clauses h.dataWF h.builtins h.aggregates h.strat h.flat hsig hb
  builtins := fun b sch hb =>
    let h' := h.builtins b sch hb
    ⟨h'.nameFree, h'.complete, fun vin hv => h'.sorted vin (fun v hv' =>
      Program.IsValue.of_lt (P := P) (P' := P.withExt (P.ExtOf cls ℓ)) rfl (hv v hv')), h'.typed⟩

/-- **The program of the specification satisfies the hypotheses of `Theorems13`**: that the
rows of `ext(p)` are typed and finitely many is Lemma 7, and that the outcomes of aggregates
are typed is Theorem 5(a) for the levels below. -/
theorem Program.Core13.wf (h : P.Core13 cls ℓ) : (P.spec cls ℓ).WF13 cls where
  ok := Program.reference_okC h.okD h.interp h.preds h.aggregates h.strat
  preds := h.preds
  procs := h.procs
  defined := h.defined
  instances := h.instances
  prelude := h.prelude
  external := h.external
  order := fun τ => ⟨(h.order τ).irrefl, (h.order τ).trans, (h.order τ).total⟩
  bulkDecl := fun _ _ ⟨_, _, hs, _⟩ e => by cases hs.symm.trans e
  finite := fun _ _ hsig hel V =>
    extOf_finite h.clauses h.builtins h.strat h.finite h.flat hsig hel V

/-- What the program of the specification reads for `ext(p)` is its own extension: `spec`
changes neither the declarations nor the model. -/
theorem Program.spec_ext {p : Sym} {ā : List Term} :
    (P.spec cls ℓ).bulkExt p ā ↔ (P.spec cls ℓ).ExtOf cls ℓ p ā := by
  have e : PerfectModel (P.spec cls ℓ) cls NCtx.empty ℓ = PerfectModel P cls NCtx.empty ℓ := by
    unfold Program.spec Program.reference Program.leveled
    rw [PerfectModel.withOutcomes, PerfectModel.withOutcomes, PerfectModel.withExt]
  unfold Program.ExtOf
  rw [e]
  exact Iff.rfl

variable {Δ : NCtx} {S S' : State13}

/-- **Theorem 1 (preservation)** of v0.13. -/
theorem theorem1_v13 (hP : P.Core13 cls ℓ) (h : WTS13 (P.spec cls ℓ) Δ S) {l : Label13}
    {i : Ident} (hs : TStep13 (P.spec cls ℓ) S l i S') :
    ∃ Δ', Δ.Le Δ' ∧ WTS13 (P.spec cls ℓ) Δ' S' :=
  theorem1_13_spec hP.wf h hs

/-- The initial configuration of a program whose main process is well-typed under `Δ₀ = Ext`,
with value types written in it (§1.2, §1.9), is well-typed (§4.1). -/
theorem initial_v13 (hP : P.Core13 cls ℓ) {P₀ : Proc}
    (ht : Typed P.D VSet.empty Ctx.empty P.D.ext PCtx.empty P₀) (hc : P₀.TClosed)
    (hv : P₀.ValInst) (i₀ : Ident) :
    WTS13 (P.spec cls ℓ) P.D.ext (State13.initial P₀ i₀) :=
  initial_13_spec hP.wf ht hc hv i₀

/-- **Every state that an execution of a well-typed program reaches is well-typed.** -/
theorem reachable_v13 (hP : P.Core13 cls ℓ) {P₀ : Proc}
    (ht : Typed P.D VSet.empty Ctx.empty P.D.ext PCtx.empty P₀) (hc : P₀.TClosed)
    (hv : P₀.ValInst) (i₀ : Ident)
    (hs : Star (fun A B => ∃ l i, TStep13 (P.spec cls ℓ) A l i B) (State13.initial P₀ i₀) S) :
    ∃ Δ', P.D.ext.Le Δ' ∧ WTS13 (P.spec cls ℓ) Δ' S :=
  initial_reach_13_spec hP.wf ht hc hv i₀ hs

/-- **Theorem 2 (progress)** of v0.13, for states up to α-conversion (§1.4): a task in status
`run` or `srch` of a well-typed state has a step, with a label of the program. -/
theorem theorem2_v13 (hP : P.Core13 cls ℓ) (h : WTS13 (P.spec cls ℓ) Δ S) {i : Ident}
    {t : Task} (hi : S.T i = some t) (hst : t.st = .run ∨ ∃ Ξ A, t.st = .srch Ξ A) :
    ∃ S₁, S.Alpha S₁ ∧ WTS13 (P.spec cls ℓ) Δ S₁ ∧
      ∃ l S', TStep13 (P.spec cls ℓ) S₁ l i S' ∧ l ≠ .ok ∧ l ≠ .dead :=
  theorem2_13_spec hP.wf h hi hst

/-- R-HALT-δ applies only when every task is suspended. -/
theorem theorem2_dead_v13 (hP : P.Core13 cls ℓ) (h : WTS13 (P.spec cls ℓ) Δ S)
    (hno : ¬ ∃ S₁, S.Alpha S₁ ∧ ∃ l i S', TStep13 (P.spec cls ℓ) S₁ l i S') {i : Ident} {t : Task}
    (hi : S.T i = some t) : t.st.Suspended :=
  theorem2_13_spec_dead hP.wf h hno hi

/-- **Theorem 3(a)** of v0.13: in every reachable state a bind at the head of a task binds a
concrete, unbound future. -/
theorem theorem3_a_v13 (hP : P.Core13 cls ℓ) (h : WTS13 (P.spec cls ℓ) Δ S)
    (hst : Star (fun A B => ∃ l i, TStep13 (P.spec cls ℓ) A l i B) S S') {i : Ident} {w : Cap}
    {t : Term} {Q : Proc} {s : Status} (hi : S'.T i = some ⟨.act (.bind w t) Q, s⟩) :
    ∃ φ, w = .fut φ ∧ S'.Φ φ = some .unbound :=
  theorem3_a_13_spec hP.wf h hst hi

/-- **Theorem 3(b)** of v0.13: in every reachable state an unbound future has exactly one
owner. -/
theorem theorem3_b_v13 (hP : P.Core13 cls ℓ) (h : WTS13 (P.spec cls ℓ) Δ S)
    (hst : Star (fun A B => ∃ l i, TStep13 (P.spec cls ℓ) A l i B) S S') {φ : Name}
    (hφ : S'.Φ φ = some .unbound) :
    ∃ Δ' Pis', WTW13 (P.spec cls ℓ) Δ' S' Pis' ∧ OneOwner13 S' Pis' φ :=
  theorem3_b_13_spec hP.wf h hst hφ

/-- **Theorem 3(c)** of v0.13: in a fair maximal execution, a task that waits for `φ` for ever
sees `φ` unbound, with exactly one owner, for ever. -/
theorem theorem3_c_v13 (hP : P.Core13 cls ℓ) (E : AExec13 (P.spec cls ℓ))
    (h0 : WTS13 (P.spec cls ℓ) Δ (E.S 0)) (hmax : E.Maximal) (hfair : E.Fair) {i : Ident}
    {k : Nat} {φ : Name}
    (hstay : ∀ n, k ≤ n → E.InRange n → ∃ Q, (E.S n).T i = some ⟨Q, .waitf φ⟩) :
    ∀ n, k ≤ n → E.InRange n → (E.S n).Φ φ = some .unbound ∧
      ∃ Δ' Pis, WTW13 (P.spec cls ℓ) Δ' (E.S n) Pis ∧ OneOwner13 (E.S n) Pis φ :=
  theorem3_c_13_spec hP.wf E h0 hmax hfair hstay

end Standing

end StreamLog
