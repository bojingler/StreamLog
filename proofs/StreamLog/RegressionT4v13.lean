/-
StreamLog v0.13, §4.3: regression cases for Theorem 4 with groups and settling, as tests of
the statement before its proof. One program (`Pt`): `nos : −int` without clauses, whose
search is finite, and `loop : −int` with `loop(x) :- loop(x) . 0`, whose search diverges;
`ext` of both is empty. It satisfies the standing hypotheses `P.Ok` and `P.OutcomesTyped`.

* **T4-1.** Theorem 4 needs a *settled* state (§3.1), not only a well-typed one. In the
  well-typed state `S` an abandoned channel still holds a message with the capability `φ!`,
  another task waits on `φ`, and the destination of the designated task does not unify with
  `A_fix = {}`. The first step of `S_all`, R-QUERY, settles the state and poisons `φ`, so
  the waiting task can fail before the designated one: `err(poisoned(dropped))` is a trace of
  `S_all`. The only step of `S_tab` is R-TAB-FAIL, so each of its non-empty traces begins with
  `err(fail)`. This holds for `nos` (part (b)) and for `loop` (the inclusion of traces of part
  (c)). In a settled state the abandoned channel is empty, and settling is the identity.
* **T4-2.** "The program never halts" and "`Tr(S_Ω)` contains no outcome label" (part (c))
  need a designated task whose group is not marked. In a group whose other member fails the
  divergent search is killed: `caught(fail) ✓` is a trace of `S_all`, and of `S_Ω`.
-/
import StreamLog.Omega13
import StreamLog.RegressionDyn13
import StreamLog.Traverse

namespace StreamLog

namespace RT4

open Fx

/-! ### The program -/

/-- The declarations: the two predicates and the prelude's `std::error`, `std::outcome`. -/
def Dt : Decls where
  dataParams := fun δ => if δ = "std::outcome" ∨ δ = "std::error" then some [] else none
  constOf := fun _ => none
  conSig := fun g =>
    if g = "std::done" then some ([], "std::outcome")
    else if g = "std::failed" then some ([.data "std::error" []], "std::outcome")
    else if g = "std::poisoned" then some ([.data "std::error" []], "std::error")
    else if g = "std::fail" ∨ g = "std::closed" ∨ g = "std::dropped" ∨ g = "std::aborted" then
      some ([], "std::error")
    else none
  predSig := fun p => if p = "nos" ∨ p = "loop" then some [(.out, int)] else none
  procSig := fun _ => none
  gpuEligible := fun p => p = "nos" ∨ p = "loop"
  ext := NCtx.empty
  procClause := fun _ => none
  builtinSig := fun _ => none

/-- `nos` has no clauses, `loop(x) :- loop(x) . 0`; no tuple is in an extension. -/
def Pt : Program where
  D := Dt
  predVariants := fun p cs =>
    (p = .plain "nos" ∧ cs = []) ∨
    (p = .plain "loop" ∧ ∃ y, cs = [([y], .call (.user (.plain "loop")) [.var y] .nil)])
  procVariant := fun _ _ _ => False
  lt := fun _ _ => False
  bulkExt := fun _ _ => False
  interp := fun _ _ => False
  completions := fun _ _ => []

theorem hasSig {n : Sym} (h : n = "nos" ∨ n = "loop") :
    HasPredSig Dt (.user (.plain n)) [(.out, int)] := by
  refine ⟨[(.out, int)], ?_, ?_, rfl⟩
  · show (if n = "nos" ∨ n = "loop" then some [(IO.out, int)] else none) = _
    simp only [h, ite_true]
  · intro π hπ hn
    cases hn with
    | param h' => rw [hπ] at h'; cases h'

theorem isQuery {n : Sym} (h : n = "nos" ∨ n = "loop") {Δ : NCtx} {Γ : Ctx} {x : Var} {m : Mode}
    (hx : Γ x = some (int, m)) :
    Query Dt Δ Γ (.user (.plain n)) [.var x] (Γ.mark [x]) :=
  ⟨[(.out, int)], hasSig h, .cons (.var hx) (fun e => by cases e) .nil, rfl⟩

theorem pt_ok : Pt.Ok where
  extCh := fun c σ h => by cases h
  extFin := ⟨[], fun c h => absurd rfl h⟩
  pureOk := by
    rintro p cs (⟨rfl, rfl⟩ | ⟨rfl, y, rfl⟩)
    · exact ⟨_, hasSig (Or.inl rfl), fun c hc => absurd hc List.not_mem_nil⟩
    · refine ⟨_, hasSig (Or.inr rfl), fun c hc => ?_⟩
      cases List.mem_singleton.mp hc
      refine ⟨rfl, List.nodup_cons.mpr ⟨List.not_mem_nil, List.nodup_nil⟩, ?_⟩
      have hy : qparamCtx [(.out, int)] [y] y = some (int, .u) := by
        simp [qparamCtx, Ctx.ext]
      refine .call (isQuery (Or.inr rfl) hy) (.nil fun z hz => ?_)
      have hz' : z = y := by
        rcases hz with hz | hz
        · exact hz
        · exact hz.elim
      subst hz'
      simp [Ctx.isG, Ctx.mark, hy]
  procOk := fun _ _ _ h => h.elim
  bulkTyped := fun _ _ _ _ h => h.elim
  builtins := fun _ _ h => by cases h
  aggTyped := by
    intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h
    cases h

/-- A constructor of the prelude without arguments, or with an error. -/
theorem con_ty {Δ : NCtx} {g δ : Sym} {ts : List Term} {τs : List Ty}
    (hg : Dt.conSig g = some (τs, δ)) (hδ : δ = "std::outcome" ∨ δ = "std::error")
    (hτ : ∀ τ, τ ∈ τs → τ.isubst (instOf [] []) = τ) (hl : ts.length = τs.length)
    (h : ∀ p, p ∈ ts.zip τs → HasTy Dt Δ Ctx.empty p.1 p.2) :
    HasTy Dt Δ Ctx.empty (.con g ts) (.data δ []) := by
  refine .con (τs := τs) ⟨τs, [], hg, ?_, rfl, ?_, ?_⟩ hl h
  · show (if δ = "std::outcome" ∨ δ = "std::error" then some ([] : List TParam) else none) = _
    simp only [hδ, ite_true]
  · intro π hπ hn
    cases hn with
    | param h' => rw [hπ] at h'; cases h'
  · exact (List.map_congr_left (g := id) hτ).symm ▸ (List.map_id τs).symm

theorem err_ty {Δ : NCtx} : ∀ e : Err, HasTy Dt Δ Ctx.empty e.toTerm (.data "std::error" [])
  | .fail => con_ty (τs := []) rfl (Or.inr rfl) (by simp) rfl (by simp)
  | .closed => con_ty (τs := []) rfl (Or.inr rfl) (by simp) rfl (by simp)
  | .dropped => con_ty (τs := []) rfl (Or.inr rfl) (by simp) rfl (by simp)
  | .aborted => con_ty (τs := []) rfl (Or.inr rfl) (by simp) rfl (by simp)
  | .poisoned e => by
    refine con_ty (τs := [.data "std::error" []]) rfl (Or.inr rfl) ?_ rfl ?_
    · intro τ hτ; cases List.mem_singleton.mp hτ; rfl
    · intro p hp
      cases List.mem_singleton.mp hp
      exact err_ty e

theorem pt_outcomes : Pt.OutcomesTyped := by
  intro Δ o
  cases o with
  | none => exact con_ty (τs := []) rfl (Or.inl rfl) (by simp) rfl (by simp)
  | some e =>
    refine con_ty (τs := [.data "std::error" []]) rfl (Or.inl rfl) ?_ rfl ?_
    · intro τ hτ; cases List.mem_singleton.mp hτ; rfl
    · intro p hp
      cases List.mem_singleton.mp hp
      exact err_ty e

/-- The query variable. -/
def x : Var := 0

/-- The only node of the tree of `nos(x)` is the root: the search is finite. -/
theorem nos_finite : FiniteAt Pt (rootBranch (.user (.plain "nos")) [.var x]) [] := by
  refine ⟨[[]], fun τ h => ?_⟩
  obtain ⟨b, hb⟩ := h
  have h : ∀ π b, Node Pt (rootBranch (.user (.plain "nos")) [.var x]) π b →
      π = [] ∧ b = rootBranch (.user (.plain "nos")) [.var x] := by
    intro π b hb
    induction hb with
    | root => exact ⟨rfl, rfl⟩
    | child _ hc ih =>
      exfalso
      obtain ⟨_, rfl⟩ := ih
      obtain ⟨Ξ', hs, hi⟩ := hc
      cases hs with
      | call hv _ =>
        rcases hv with ⟨_, rfl⟩ | ⟨e, _⟩
        · simp at hi
        · exact absurd (congrArg Ref.sym e) (by decide)
  rw [(h _ _ hb).1]
  exact List.mem_singleton_self _

/-- The search for `loop(x)` never ends: its traversal never leaves the root configuration. -/
theorem loop_diverges {Y : List Subst} : ¬ Trav Pt (.user (.plain "loop")) [.var x] ([], Y) := by
  have h : ∀ c, Trav Pt (.user (.plain "loop")) [.var x] c →
      c = ([rootBranch (.user (.plain "loop")) [.var x]], []) := by
    intro c h
    unfold Trav at h
    induction h with
    | refl => rfl
    | tail _ hstep ih =>
      subst ih
      cases hstep with
      | step hs =>
        cases hs with
        | call hv _ =>
          rcases hv with ⟨e, _⟩ | ⟨_, y, rfl⟩
          · exact absurd (congrArg Ref.sym e) (by decide)
          · simp [rootBranch, Subst.zip, Subst.upd, Subst.app, Goal.thread, Goal.subst,
              Term.substL, Term.subst, Ref.plain]
  intro ht
  cases h _ ht

/-- `A_fix = {}`. -/
theorem no_bulk {P : Program} (hP : ∀ p ā, ¬ P.bulkExt p ā) {t : Term} {n : Sym}
    {ū : List Term} (v : Term) : ¬ BulkAns P t n ū v :=
  fun ⟨_, _, h, _⟩ => hP _ _ h

theorem setOf_empty {P : Program} {X : Term → Prop} (h : ∀ v, ¬ X v) {s : Term}
    (hs : SetOf P X s) :
    s = .setv [] := by
  obtain ⟨ws, rfl, _, hw⟩ := hs
  cases ws with
  | nil => rfl
  | cons w ws => exact absurd ((hw w).1 List.mem_cons_self) (h w)

theorem not_unif {σ : Subst} : (Term.setv [lit 1]).subst σ ≠ (Term.setv []).subst σ := by
  simp [Term.subst, Term.substL]

/-! ### T4-1: a state that is not settled -/

namespace T1

def c : Name := 1
def φ : Name := 4
def z : Var := 1

/-- `φ(z) . 0` -/
def waiter : Proc := .act (.wait (.name φ) z) .nil
/-- `⟨0 ; φ!⟩` in the queue of `c` -/
def mb : MBox := ⟨[⟨lit 0, [φ]⟩], 1, none, none⟩
/-- `Φ(φ) = None`; nobody holds `c`; one task waits on `φ`. -/
def S₀ : State13 :=
  ⟨setAt (fun _ => none) φ (some .unbound), setAt (fun _ => none) c (some mb),
    setAt (fun _ => none) 1 (some ⟨waiter, .waitf φ⟩), fun _ => none, fun _ => none⟩
/-- `S_all`, `S_tab`, `S_gpu`: the designated task is `({1} = kd all(x : n(x))) . 0`. -/
def S (kd : AllKind) (n : Sym) : State13 :=
  S₀.des 0 kd (.setv [lit 1]) (.var x) (.plain n) [.var x] .nil

variable {kd : AllKind} {n : Sym} {P : Program}

theorem T_some {i : Ident} {t : Task} (h : (S kd n).T i = some t) :
    (i = 0 ∧ t = ⟨.act (.all kd (.setv [lit 1]) (.var x) (.user (.plain n)) [.var x]) .nil, .run⟩) ∨
      (i = 1 ∧ t = ⟨waiter, .waitf φ⟩) := by
  by_cases hi : i = 0
  · subst hi
    exact Or.inl ⟨rfl, (Option.some.inj ((put_T_same (S := S₀)).symm.trans h)).symm⟩
  · have h' : S₀.T i = some t := (put_T_other (S := S₀) hi).symm.trans h
    exact Or.inr (RD13.setAt_some (f := fun _ => none) (fun _ => rfl) h')

theorem Φ_some {k : Name} {f : FutVal} (h : (S kd n).Φ k = some f) : k = φ ∧ f = .unbound :=
  RD13.setAt_some (f := fun _ => none) (fun _ => rfl) h

theorem M_some {k : Name} {mb' : MBox} (h : (S kd n).M k = some mb') : k = c ∧ mb' = mb :=
  RD13.setAt_some (f := fun _ => none) (fun _ => rfl) h

/-- Only `φ` is reachable, from the waiting task. -/
theorem reach_only {k : Name} (h : Reach (S kd n) k) : k = φ := by
  induction h with
  | proc hT hn =>
    rcases T_some hT with ⟨_, rfl⟩ | ⟨_, rfl⟩
    · simp [Proc.fn, Action.names, Term.names, Term.namesL, lit] at hn
    · simpa [waiter, Proc.fn, Action.names, Term.names] using hn
  | fut _ hΦ _ _ => cases (Φ_some hΦ).2
  | msgC _ hM _ _ ih => rw [(M_some hM).1] at ih; exact absurd ih (by decide)
  | msgM _ hM he _ _ _ => rw [(M_some hM).2] at he; cases he

theorem abandoned : Abandoned (S kd n) c :=
  ⟨mb, rfl, fun h => absurd (reach_only h) (by decide), fun _ _ e => by cases e⟩

/-- The state is not settled. -/
example : ¬ (S kd n).Settled := fun h => by cases h c mb rfl abandoned

theorem not_doomed {S' : State13} (hG : S'.grp = fun _ => none) {i : Ident} : ¬ Doomed S' i :=
  fun ⟨_, _, _, h, _⟩ => by rw [hG] at h; cases h

/-- Every step of `S_tab` fails with `fail`: the waiting task has no step, and the bulk set
`{}` does not unify with `{1}`. -/
theorem tab_first (hP : ∀ p ā, ¬ P.bulkExt p ā) {kd : AllKind} (hk : kd ≠ .dfs) {ℓ : Label13}
    {o : Option State13} (h : Step13 P (S kd n) ℓ o) : ℓ = .err .fail := by
  cases h with
  | haltOk h => cases (put_T_same (S := S₀)).symm.trans (h 0)
  | haltDead _ hno =>
    refine absurd ⟨_, 0, _, _, Rule13.error (put_T_same (S := S₀)) (not_doomed rfl)
      (.bulkFail (s := .setv []) hk ⟨[], rfl, List.Pairwise.nil, fun v => ?_⟩ ?_) rfl, rfl⟩ hno
    · exact ⟨fun h => absurd h List.not_mem_nil, fun h => absurd h (no_bulk hP v)⟩
    · rintro ⟨σ, h⟩; exact not_unif (List.head_eq_of_cons_eq h)
  | task h =>
    obtain ⟨_, hr, _⟩ := h
    cases hr with
    | «local» hT _ hl =>
      rcases T_some hT with ⟨_, rfl⟩ | ⟨_, rfl⟩
      · cases hl with
        | query hq => cases hq; exact absurd rfl hk
        | bulkAll _ hs hθ =>
          cases setOf_empty (no_bulk hP) hs
          exact absurd (List.head_eq_of_cons_eq hθ.unif) not_unif
        | send hv => cases hv
        | sendBlk hv => cases hv
        | out hv => cases hv
        | recv hv => cases hv
        | recvEmpty hv => cases hv
        | inp hv => cases hv
      · cases hl with
        | wakeF hΦ hne => exact absurd (Φ_some hΦ).2 hne
    | done hT => rcases T_some hT with ⟨_, e⟩ | ⟨_, e⟩ <;> cases e
    | par hT => rcases T_some hT with ⟨_, e⟩ | ⟨_, e⟩ <;> cases e
    | spawn hT => rcases T_some hT with ⟨_, e⟩ | ⟨_, e⟩ <;> cases e
    | group hT => rcases T_some hT with ⟨_, e⟩ | ⟨_, e⟩ <;> cases e
    | error hT _ hr _ =>
      rcases T_some hT with ⟨_, rfl⟩ | ⟨_, rfl⟩
      · cases hr with
        | bulkFail => rfl
        | sendGone hv => cases hv
        | recvEnd hv => cases hv
        | recvEndErr hv => cases hv
      · cases hr
    | caught _ _ _ hg => cases hg
    | wakeDoomed _ _ hd => exact absurd hd (not_doomed rfl)
    | kill _ _ hd => exact absurd hd (not_doomed rfl)

/-- So `err(poisoned(dropped))` is no trace of `S_tab` ... -/
theorem tab_no_trace (hP : ∀ p ā, ¬ P.bulkExt p ā) {kd : AllKind} (hk : kd ≠ .dfs) :
    ¬ Tr (CStep P) (some (S kd n)) [.err (.poisoned .dropped)] := by
  rintro ⟨_, h⟩
  cases h with
  | tau hs _ => cases hs with | mk hs => cases tab_first hP hk hs
  | vis hs _ _ => cases hs with | mk hs => cases tab_first hP hk hs

/-- ... but it is one of `S_all`: R-QUERY settles the state. -/
theorem all_trace : Tr (CStep P) (some (S .dfs n)) [.err (.poisoned .dropped)] := by
  have hi : (S .dfs n).T 0 = some ⟨_, .run⟩ := put_T_same (S := S₀)
  -- R-QUERY: the message to `c` is dropped
  have s₁ : TStep13 P (S .dfs n) .tau 0 (settle ((S .dfs n).put 0 ⟨_, .srch _ []⟩)) :=
    ⟨_, .local hi (not_doomed rfl) (.query .all), rfl⟩
  have hR := reach_put (t := ⟨_, .srch [rootBranch (.user (.plain n)) [.var x]] []⟩) hi rfl
  generalize hS₁ : (S .dfs n).put 0 ⟨_, .srch _ []⟩ = S₁ at s₁
  have hΦ₁ : (settle S₁).Φ φ = some (.err .dropped) := by
    subst hS₁
    refine settle_Φ_drops (fun ⟨_, _, h, _⟩ => by cases h) ⟨c, mb, _, rfl, ?_, List.mem_cons_self,
      List.mem_singleton_self _⟩
    exact ⟨mb, rfl, fun h => abandoned.elim (fun _ ⟨_, hn, _⟩ => hn (hR ▸ h)), fun _ _ e => by cases e⟩
  have hT₁ : (settle S₁).T 1 = some ⟨waiter, .waitf φ⟩ := by subst hS₁; rfl
  have hg₁ : (settle S₁).grp = fun _ => none := by subst hS₁; rfl
  have hG₁ : ∀ g, (settle S₁).G g = none := by
    subst hS₁
    intro g
    rw [settle_G]
    split <;> rfl
  -- R-WAKE: `φ` is an error
  have s₂ : TStep13 P (settle S₁) .tau 1 (settle ((settle S₁).put 1 ⟨waiter, .run⟩)) :=
    ⟨_, .local hT₁ (not_doomed hg₁) (.wakeF hΦ₁ (by simp)), rfl⟩
  have hΦ₂ : (settle ((settle S₁).put 1 ⟨waiter, .run⟩)).Φ φ = some (.err .dropped) := by
    have hE : ¬ Ends ((settle S₁).put 1 ⟨waiter, .run⟩) φ := fun ⟨g, _, h, _⟩ => by
      cases (hG₁ g).symm.trans h
    by_cases hD : Drops ((settle S₁).put 1 ⟨waiter, .run⟩) φ
    · exact settle_Φ_drops hE hD
    · exact (settle_Φ_keep hE hD).trans hΦ₁
  -- R-WAIT-ERR
  have hT₂ : (settle ((settle S₁).put 1 ⟨waiter, .run⟩)).T 1 = some ⟨waiter, .run⟩ := by
    show ((settle S₁).put 1 ⟨waiter, .run⟩).T 1 = _
    exact put_T_same
  have hg₂ : (settle ((settle S₁).put 1 ⟨waiter, .run⟩)).grp = fun _ => none := hg₁
  have hr₃ := Rule13.error (P := P) hT₂ (not_doomed hg₂) (.waitErr hΦ₂) (congrFun hg₂ 1)
  have s₃ : TStep13 P _ (.err (.poisoned .dropped)) 1 _ := ⟨_, hr₃, rfl⟩
  exact ⟨_, .tau (.mk (.task s₁)) (.tau (.mk (.task s₂)) (.vis (.mk (.task s₃)) (by simp) .refl))⟩

/-- `c : ch(int ; prom(int))`, `φ : fut(int)`. -/
def Δ : NCtx := (NCtx.empty.ext c (.ch (.msg int [int]))).ext φ (.fut int)

theorem Δ_some {k : Name} (h : Δ k ≠ none) : k = φ ∨ k = c := by
  by_cases h₁ : k = φ
  · exact Or.inl h₁
  · by_cases h₂ : k = c
    · exact Or.inr h₂
    · exact absurd (by simp [Δ, NCtx.ext, h₁, h₂, NCtx.empty]) h

/-- The context of the designated task: `x : int`, not yet ground. -/
def Γ : Ctx := Ctx.empty.ext x int .u

theorem Γ_allU : Γ.AllU := by
  intro z τ m h
  unfold Γ Ctx.ext at h
  split at h
  · cases h; rfl
  · cases h

theorem desig_typed (h : n = "nos" ∨ n = "loop") {Δ : NCtx} {vs : List Term} {Pi : PCtx}
    (hv : ∀ v, v ∈ vs → HasTy Dt Δ Ctx.empty v int) (hPi : ∀ w, Pi w = none) :
    Typed Dt VSet.empty Γ Δ Pi
      (.act (.all kd (.setv vs) (.var x) (.user (.plain n)) [.var x]) .nil) := by
  have hx : Γ x = some (int, .u) := by simp [Γ, Ctx.ext]
  have hx' : (Γ.mark [x]) x = some (int, .g) := by simp [Ctx.mark, hx]
  have hf : int.NameFree Dt := fun hn => by cases hn
  refine .all (isQuery h hx) (.var hx') (fun z hz => ?_) (.set hv hf) hf (fun _ => h)
    (.nil (fun _ h => h.elim) hPi)
  cases List.mem_singleton.mp hz
  simp [Ctx.isG, hx']

/-- The state is well-typed: the message owns `φ!`. -/
theorem wt (h : n = "nos" ∨ n = "loop") : WTW13 Pt Δ (S kd n) (fun _ => PCtx.empty) where
  finΦ := ⟨[φ], fun k h => by
    cases hk : (S kd n).Φ k with
    | none => exact absurd hk h
    | some f => rw [(Φ_some hk).1]; exact List.mem_singleton_self _⟩
  finM := ⟨[c], fun k h => by
    cases hk : (S kd n).M k with
    | none => exact absurd hk h
    | some mb' => rw [(M_some hk).1]; exact List.mem_singleton_self _⟩
  finT := ⟨[0, 1], fun i h => by
    cases hi : (S kd n).T i with
    | none => exact absurd hi h
    | some t => rcases T_some hi with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> simp⟩
  finG := ⟨[], fun _ h => absurd rfl h⟩
  dom := by
    intro k
    constructor
    · intro h
      rcases Δ_some h with rfl | rfl
      · exact Or.inl (by simp [S, State13.des, State13.put, S₀, setAt])
      · exact Or.inr (Or.inl (by simp [S, State13.des, State13.put, S₀, setAt]))
    · rintro (h | h | ⟨c', mb', hc, _, _, he, _⟩ | h)
      · cases hk : (S kd n).Φ k with
        | none => exact absurd hk h
        | some f => rw [(Φ_some hk).1]; simp [Δ, NCtx.ext]
      · cases hk : (S kd n).M k with
        | none => exact absurd hk h
        | some mb' => rw [(M_some hk).1]; decide
      · rw [(M_some hc).2] at he; cases he
      · exact absurd rfl h
  disj := fun _ _ => rfl
  agree := fun _ _ h => by cases h
  store := fun k f h => by
    obtain ⟨rfl, rfl⟩ := Φ_some h
    exact ⟨int, rfl, fun v e => by cases e⟩
  mbox := fun c' mb' h => by
    obtain ⟨rfl, rfl⟩ := M_some h
    refine ⟨int, [int], rfl, by decide, (fun _ _ e => by cases e), fun m hm => ?_⟩
    cases List.mem_singleton.mp hm
    refine ⟨.const .int, List.nodup_cons.mpr ⟨List.not_mem_nil, List.nodup_nil⟩, rfl, ?_⟩
    intro ψ σ hz
    cases List.mem_singleton.mp (show (ψ, σ) ∈ [(φ, int)] from hz)
    rfl
  grpTop := fun _ _ h => by cases h
  grpMember := fun _ _ h => by cases h
  grpCap := fun _ _ h => by cases h
  grpOfTask := fun _ _ _ _ h => by cases h
  grpMarked := fun _ _ _ _ _ h => by cases h
  tasks := fun i t ht => by
    rcases T_some ht with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · refine ⟨⟨Γ, Γ_allU, desig_typed h (fun v hv => ?_) (fun _ => rfl)⟩, trivial,
        (fun _ _ e => by cases e)⟩
      cases List.mem_singleton.mp hv
      exact .const .int
    · refine ⟨⟨Ctx.empty, (fun _ _ _ h => by cases h), ?_⟩, ⟨z, .nil, rfl⟩,
        (fun _ _ e => by cases e)⟩
      exact .wait (.fut rfl) (gr_name _ _) rfl rfl (.nil (fun _ h => h.elim) (fun _ => rfl))
  empty := fun _ _ _ => rfl
  pvar := fun _ _ => rfl
  taskOwn := fun _ _ _ h => by cases h
  msgOwn := fun ψ ⟨c', mb', m, hc, hm, hψ⟩ => by
    obtain ⟨rfl, rfl⟩ := M_some hc
    cases List.mem_singleton.mp hm
    cases List.mem_singleton.mp hψ
    rfl
  grpOwn := fun _ ⟨_, _, h, _⟩ => by cases h
  owned := fun ψ h => by
    obtain ⟨rfl, _⟩ := Φ_some h
    exact Or.inr (Or.inl ⟨c, mb, _, rfl, List.mem_cons_self, List.mem_singleton_self _⟩)
  tt := fun _ _ _ _ h => absurd rfl h
  tm := fun _ _ h => absurd rfl h
  tg := fun _ _ h => absurd rfl h
  mg := fun _ _ ⟨_, _, h, _⟩ => by cases h
  mm := fun c₁ c₂ mb₁ mb₂ k₁ k₂ m₁ m₂ _ h₁ hk₁ _ h₂ hk₂ _ => by
    obtain ⟨rfl, rfl⟩ := M_some h₁
    obtain ⟨rfl, rfl⟩ := M_some h₂
    refine ⟨rfl, ?_⟩
    cases k₁ with
    | zero => cases k₂ with
      | zero => rfl
      | succ k => cases hk₂
    | succ k => cases hk₁
  gg := fun _ _ _ _ h => by cases h

/-- Theorem 4(b) fails in this state (`nos`, a finite search), and so does the inclusion of
traces of Theorem 4(c) (`loop`, a divergent one). -/
theorem not_traceEq (hP : ∀ p ā, ¬ P.bulkExt p ā) {kd : AllKind} (hk : kd ≠ .dfs) :
    ¬ TraceEq (CStep P) (CStep P) (some (S .dfs n)) (some (S kd n)) :=
  fun h => tab_no_trace hP hk ((h _).1 all_trace)

end T1

/-! ### T4-2: a designated task in a group whose other member fails -/

namespace T2

def φ : Name := 4

/-- `(0 = 1) . 0` -/
def failing : Proc := .act (.unify (lit 0) (lit 1)) .nil
/-- `({} = all(x : loop(x))) . 0`, a search that diverges -/
def searching : Proc :=
  .act (.all .dfs (.setv []) (.var x) (.user (.plain "loop")) [.var x]) .nil
/-- The group `0` with the capability `φ!` and the failing task `1` as a member. -/
def S₀ : State13 :=
  ⟨setAt (fun _ => none) φ (some .unbound), fun _ => none,
    setAt (fun _ => none) 1 (some ⟨failing, .run⟩),
    setAt (fun _ => none) 0 (some ⟨none, φ, none⟩), fun _ => some 0⟩
/-- `S_all`: the designated task `0` is the other member. -/
def S : State13 := S₀.des 0 .dfs (.setv []) (.var x) (.plain "loop") [.var x] .nil

theorem T_some {i : Ident} {t : Task} (h : S.T i = some t) :
    (i = 0 ∧ t = ⟨searching, .run⟩) ∨ (i = 1 ∧ t = ⟨failing, .run⟩) := by
  by_cases hi : i = 0
  · subst hi
    exact Or.inl ⟨rfl, (Option.some.inj ((put_T_same (S := S₀)).symm.trans h)).symm⟩
  · have h' : S₀.T i = some t := (put_T_other (S := S₀) hi).symm.trans h
    exact Or.inr (RD13.setAt_some (f := fun _ => none) (fun _ => rfl) h')

theorem Φ_some {k : Name} {f : FutVal} (h : S.Φ k = some f) : k = φ ∧ f = .unbound :=
  RD13.setAt_some (f := fun _ => none) (fun _ => rfl) h

theorem G_some {g : GName} {ge : GEntry} (h : S.G g = some ge) : g = 0 ∧ ge = ⟨none, φ, none⟩ :=
  RD13.setAt_some (f := fun _ => none) (fun _ => rfl) h

def Δ : NCtx := NCtx.empty.ext φ (.fut outcomeTy)

/-- The state is well-typed ... -/
theorem wt : WTW13 Pt Δ S (fun _ => PCtx.empty) where
  finΦ := ⟨[φ], fun k h => by
    cases hk : S.Φ k with
    | none => exact absurd hk h
    | some f => rw [(Φ_some hk).1]; exact List.mem_singleton_self _⟩
  finM := ⟨[], fun _ h => absurd rfl h⟩
  finT := ⟨[0, 1], fun i h => by
    cases hi : S.T i with
    | none => exact absurd hi h
    | some t => rcases T_some hi with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> simp⟩
  finG := ⟨[0], fun g h => by
    cases hg : S.G g with
    | none => exact absurd hg h
    | some ge => rw [(G_some hg).1]; exact List.mem_singleton_self _⟩
  dom := by
    intro k
    constructor
    · intro h
      by_cases hk : k = φ
      · subst hk; exact Or.inl (by simp [S, State13.des, State13.put, S₀, setAt])
      · exact absurd (by simp [Δ, NCtx.ext, hk, NCtx.empty]) h
    · rintro (h | h | ⟨_, _, hc, _⟩ | h)
      · cases hk : S.Φ k with
        | none => exact absurd hk h
        | some f => rw [(Φ_some hk).1]; simp [Δ, NCtx.ext]
      · exact absurd rfl h
      · cases hc
      · exact absurd rfl h
  disj := fun _ _ => rfl
  agree := fun _ _ h => by cases h
  store := fun k f h => by
    obtain ⟨rfl, rfl⟩ := Φ_some h
    exact ⟨outcomeTy, by simp [Δ, NCtx.ext], fun v e => by cases e⟩
  mbox := fun _ _ h => by cases h
  grpTop := fun _ _ h => .top h (by rw [(G_some h).2])
  grpMember := fun g _ h => by
    rw [(G_some h).1]
    exact ⟨0, _, 0, put_T_same (S := S₀), rfl, .refl 0⟩
  grpCap := fun _ _ h => by rw [(G_some h).2]; simp [Δ, NCtx.ext]
  grpOfTask := fun _ _ g _ h => by
    cases h
    show setAt (fun _ => none) 0 _ 0 ≠ none
    rw [setAt_same]; exact Option.some_ne_none _
  grpMarked := fun _ _ _ _ _ h hm => by rw [(G_some h).2] at hm; exact absurd rfl hm
  tasks := fun i t ht => by
    rcases T_some ht with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨⟨T1.Γ, T1.Γ_allU, T1.desig_typed (Or.inr rfl) (fun _ hv => absurd hv List.not_mem_nil)
        (fun _ => rfl)⟩, trivial, (fun _ _ e => by cases e)⟩
    · exact ⟨⟨Ctx.empty, (fun _ _ _ h => by cases h),
        .unify (.const .int) (.const .int) (.nil (fun _ h => h.elim) (fun _ => rfl))⟩, trivial,
        (fun _ _ e => by cases e)⟩
  empty := fun _ _ _ => rfl
  pvar := fun _ _ => rfl
  taskOwn := fun _ _ _ h => by cases h
  msgOwn := fun _ ⟨_, _, _, hc, _⟩ => by cases hc
  grpOwn := fun ψ ⟨_, _, h, e⟩ => by
    rw [(G_some h).2] at e
    subst e
    rfl
  owned := fun ψ h => by
    obtain ⟨rfl, _⟩ := Φ_some h
    exact Or.inr (Or.inr ⟨0, ⟨none, φ, none⟩, rfl, rfl⟩)
  tt := fun _ _ _ _ h => absurd rfl h
  tm := fun _ _ h => absurd rfl h
  tg := fun _ _ h => absurd rfl h
  mg := fun _ ⟨_, _, _, h, _⟩ => by cases h
  mm := fun _ _ _ _ _ _ _ _ _ h => by cases h
  gg := fun _ _ _ _ h₁ h₂ _ => by rw [(G_some h₁).1, (G_some h₂).1]

/-- ... and settled. -/
theorem settled : S.Settled := fun _ _ h => by cases h

theorem no_ab {g : GName} (h : HasMember S g) : g = 0 := by
  obtain ⟨_, _, _, _, hg, ha⟩ := h
  cases hg
  cases ha with
  | refl => rfl
  | up h₁ h₂ _ => rw [(G_some h₁).2] at h₂; cases h₂

/-- The failing member marks the group, and only the searching task is left, doomed. -/
theorem first {P : Program} : ∃ S₁, TStep13 P S (.caught .fail) 1 S₁ ∧ S₁.T 0 = some ⟨searching, .run⟩ ∧
    (∀ i, i ≠ 0 → S₁.T i = none) ∧ Doomed S₁ 0 := by
  have hnd : ¬ Doomed S 1 := fun ⟨g, ge, e, _, hG, hm⟩ => by
    rw [(G_some hG).2] at hm; cases hm
  have hT₁ : S.T 1 = some ⟨failing, .run⟩ := rfl
  have hr₁ := Rule13.caught (P := P) (g := 0) hT₁ hnd (.unifyFail (by
    rintro ⟨σ, h⟩
    have h' := List.head_eq_of_cons_eq h
    simp [Term.subst, lit] at h')) rfl
  generalize hS₁ : ({ S with Φ := _, M := _, T := _, G := _ } : State13) = S₁ at hr₁
  have s₁ : TStep13 P S (.caught .fail) 1 (settle S₁) := ⟨_, hr₁, rfl⟩
  have hT₀ : (settle S₁).T 0 = some ⟨searching, .run⟩ := by
    subst hS₁
    rfl
  have hTo : ∀ i, i ≠ 0 → (settle S₁).T i = none := by
    subst hS₁
    intro i hi
    show setAt S.T 1 none i = none
    by_cases h₁ : i = 1
    · subst h₁; exact setAt_same _ _ _
    · rw [setAt_other _ _ h₁]
      cases hT : S.T i with
      | none => rfl
      | some t => rcases T_some hT with ⟨e, _⟩ | ⟨e, _⟩ <;> contradiction
  have hd : Doomed (settle S₁) 0 := by
    have hG : S₁.G 0 = some ⟨none, φ, some .fail⟩ := by
      subst hS₁
      show markG S 0 .fail 0 = _
      have hG₀ : S.G 0 = some ⟨none, φ, none⟩ := rfl
      simp [markG, hG₀]
    refine ⟨0, _, .fail, by subst hS₁; rfl, settle_G_some.2 ⟨hG, 0, _, 0, hT₀, by subst hS₁; rfl,
      .refl 0⟩, rfl⟩
  exact ⟨_, s₁, hT₀, hTo, hd⟩

/-- `S_all` halts: the divergent search is killed, the group ends, and nothing is left. -/
theorem halts {P : Program} : Tr (CStep P) (some S) [.caught .fail, .ok] := by
  obtain ⟨S₁, s₁, hT₀, hTo, hd⟩ := first
  have hr₂ := Rule13.kill (P := P) hT₀ (Or.inl rfl) hd
  have s₂ : TStep13 P S₁ .tau 0 _ := ⟨_, hr₂, rfl⟩
  refine ⟨none, .vis (.mk (.task s₁)) (by simp) (.tau (.mk (.task s₂)) (.vis (.mk (.haltOk ?_))
    (by simp) .refl))⟩
  intro i
  show setAt S₁.T 0 none i = none
  by_cases hi : i = 0
  · subst hi; exact setAt_same _ _ _
  · rw [setAt_other _ _ hi]; exact hTo i hi

/-- So does `S_Ω`: `Ω` is killed like the task it stands for. -/
theorem omega_halts {P : Program} : Tr (OStep P 0) (.omega S) [.caught .fail, .ok] := by
  obtain ⟨S₁, s₁, hT₀, hTo, hd⟩ := first
  refine ⟨.halted, .vis (.other (by decide) s₁) (by simp) (.tau (.kill hT₀ hd)
    (.vis (.halt (.haltOk ?_)) (by simp) .refl))⟩
  intro i
  show setAt S₁.T 0 none i = none
  by_cases hi : i = 0
  · subst hi; exact setAt_same _ _ _
  · rw [setAt_other _ _ hi]; exact hTo i hi

end T2

end RT4

end StreamLog
