/-
StreamLog v0.13.12, §4: the standing hypotheses of `Theorems13` hold together.

The program `W` has a table `one` with the row `1`, a procedure `p(y) :- νc:ch(int)¹ . 0!y . 0`
with a `ν`-binder, and one environment channel `0 : ch(int)`; its order is the one that §1.2
defines (`Term.Prec`), its variants are those of §1.7, and `ext(one) = {(1)}`.

* `wf`: it satisfies `Program.WF13`.
* `S_twin`: two tasks with the same pending binder. The state is well-typed, its binders are not
  apart, and neither task has a step in this representative (`twin_stuck`): without the reading
  up to α-conversion progress is false. `twin_progress` is Theorem 2 for it.
-/
import StreamLog.Theorems13
import StreamLog.Theorem4v13Witness

namespace StreamLog

namespace RWF

open Fx

/-- `νc:ch(int)¹ . 0!y . 0`, the body of `p`, with `y` the variable `0` and `c` the name `1`. -/
def body : Proc := .newc 1 int 1 (.act (.send (.name 0) (.var 0)) .nil)

/-- The declarations: the prelude, the table `one`, the procedure `p`, the channel `0`. -/
def D : Decls :=
  { RT4.Dt with
    predSig := fun q => if q = "one" then some [(.out, int)] else none
    procSig := fun q => if q = "p" then some [.val .inp int] else none
    gpuEligible := fun q => q = "one"
    ext := NCtx.empty.ext 0 (.ch int)
    procClause := fun q => if q = "p" then some ([0], body) else none }

/-- The row clause of the table: `one(y) :- (y = 1) . 0`. -/
def cls : Sym → List (List Var × Goal) := fun q =>
  if q = "one" then [([0], .unify (.var 0) (lit 1) .nil)] else []

/-- The declaration order of the constructors of `std::error` and `std::outcome`. -/
def rank : Sym → Nat := fun g =>
  if g = "std::failed" ∨ g = "std::poisoned" then 1 else if g = "std::closed" then 2
  else if g = "std::dropped" then 3 else if g = "std::aborted" then 4 else 0

def W : Program where
  D := D
  predVariants := clauseVariants D cls
  procVariant := procVariants D
  lt := Term.Prec rank
  bulkExt := fun q ā => q = "one" ∧ ā = [lit 1]
  interp := fun _ _ => False
  completions := fun _ _ => []

/-! ### The hypotheses -/

theorem conSig_mem {g δ : Sym} {τs : List Ty} (h : D.conSig g = some (τs, δ)) :
    (g, δ) ∈ [("std::done", "std::outcome"), ("std::failed", "std::outcome"),
      ("std::poisoned", "std::error"), ("std::fail", "std::error"), ("std::closed", "std::error"),
      ("std::dropped", "std::error"), ("std::aborted", "std::error")] := by
  have h' : (if g = "std::done" then some (([] : List Ty), "std::outcome")
    else if g = "std::failed" then some ([.data "std::error" []], "std::outcome")
    else if g = "std::poisoned" then some ([.data "std::error" []], "std::error")
    else if g = "std::fail" ∨ g = "std::closed" ∨ g = "std::dropped" ∨ g = "std::aborted" then
      some ([], "std::error")
    else none) = some (τs, δ) := h
  split at h'
  · rename_i e; cases h'; subst e; decide
  · split at h'
    · rename_i e; cases h'; subst e; decide
    · split at h'
      · rename_i e; cases h'; subst e; decide
      · split at h'
        · rename_i e; cases h'
          rcases e with rfl | rfl | rfl | rfl <;> decide
        · cases h'

theorem rankOk : D.RankOk rank where
  consts := fun _ _ _ h => by cases h
  cons := fun g g' δ τs τs' h h' e => by
    have key : ∀ a, a ∈ [("std::done", "std::outcome"), ("std::failed", "std::outcome"),
        ("std::poisoned", "std::error"), ("std::fail", "std::error"),
        ("std::closed", "std::error"), ("std::dropped", "std::error"),
        ("std::aborted", "std::error")] → ∀ b, b ∈ [("std::done", "std::outcome"),
        ("std::failed", "std::outcome"), ("std::poisoned", "std::error"),
        ("std::fail", "std::error"), ("std::closed", "std::error"),
        ("std::dropped", "std::error"), ("std::aborted", "std::error")] →
        a.2 = b.2 → rank a.1 = rank b.1 → a.1 = b.1 := by decide
    exact key _ (conSig_mem h) _ (conSig_mem h') rfl e
  mixed := fun _ _ _ _ h => by cases h

theorem predSig_some {q : Sym} {sig : List (IO × Ty)} (h : D.predSig q = some sig) :
    q = "one" ∧ sig = [(.out, int)] := by
  have h' : (if q = "one" then some [(IO.out, int)] else none) = some sig := h
  split at h'
  · rename_i e; exact ⟨e, (Option.some.inj h').symm⟩
  · cases h'

theorem procSig_some {q : Sym} {sig : List ParamTy} (h : D.procSig q = some sig) :
    q = "p" ∧ sig = [.val .inp int] := by
  have h' : (if q = "p" then some [ParamTy.val .inp int] else none) = some sig := h
  split at h'
  · rename_i e; exact ⟨e, (Option.some.inj h').symm⟩
  · cases h'

theorem procClause_some {q : Sym} {ys : List Var} {B : Proc}
    (h : D.procClause q = some (ys, B)) : q = "p" ∧ ys = [0] ∧ B = body := by
  have h' : (if q = "p" then some ([0], body) else none) = some (ys, B) := h
  split at h'
  · rename_i e; cases h'; exact ⟨e, rfl, rfl⟩
  · cases h'

theorem ext_some {c : Name} {σ : Ty} (h : D.ext c = some σ) : c = 0 ∧ σ = .ch int := by
  have h' : (if c = 0 then some (Ty.ch int) else NCtx.empty c) = some σ := h
  split at h'
  · rename_i e; exact ⟨e, (Option.some.inj h').symm⟩
  · cases h'

theorem int_nameFree : int.NameFree D := Ty.NameFree.base D .int

theorem clause_ok : PureClauseOk D [(.out, int)] [0] (.unify (.var 0) (lit 1) .nil) where
  arity := rfl
  linear := List.nodup_cons.mpr ⟨List.not_mem_nil, List.nodup_nil⟩
  typed := by
    refine .unify (τ := int) (.var (m := .u) (by simp [qparamCtx, Ctx.ext])) (.const .int) ?_
    refine .nil fun z hz => ?_
    have hz' : z = 0 := hz.elim id False.elim
    subst hz'
    decide

theorem body_ok : ProcClauseOk D [.val .inp int] [0] body where
  arity := rfl
  linear := List.nodup_cons.mpr ⟨List.not_mem_nil, List.nodup_nil⟩
  seq := trivial
  typed := by
    refine .newc (by decide) ?_
    refine .send (τ := int) (.chan (by simp [D, NCtx.ext])) ?_ (.var (m := .g) ?_) ?_ ?_
    · intro x hx; cases hx
    · simp [paramCtx, Ctx.ext]
    · intro x hx
      cases List.mem_singleton.mp hx
      simp [Ctx.isG, paramCtx, Ctx.ext]
    · exact .nil (fun x hx => hx.elim) (fun _ => rfl)

theorem okC : W.OkC cls where
  extCh := fun c σ h => ⟨int, (ext_some h).2⟩
  extFin := ⟨[0], fun c h => by
    cases hc : D.ext c with
    | none => exact absurd hc h
    | some σ => rw [(ext_some hc).1]; exact List.mem_singleton_self _⟩
  dataWF := RT4.pv_okC.dataWF
  extClosed := fun c τ h => by rw [(ext_some h).2]; rfl
  clauses :=
    ⟨fun q sig₀ hq c hc => by
      obtain ⟨rfl, rfl⟩ := predSig_some hq
      cases List.mem_singleton.mp hc
      exact clause_ok,
    fun q ys B h => by
      obtain ⟨rfl, rfl, rfl⟩ := procClause_some h
      exact ⟨_, rfl, body_ok⟩⟩
  variants := variantsOf_of_clauses (fun _ _ => Iff.rfl) (fun _ _ _ => Iff.rfl)
  bulkTyped := fun q sig ā hs hb => by
    obtain ⟨sig₀, h₀, _, rfl⟩ := hs
    obtain ⟨_, rfl⟩ := predSig_some h₀
    obtain ⟨_, rfl⟩ := hb
    exact .cons (.const .int) .nil
  builtins := fun _ _ h => by cases h
  aggTyped := by
    intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h
    cases h

/-- **The hypotheses hold together.** -/
theorem wf : W.WF13 cls where
  ok := okC
  preds := fun _ _ => Iff.rfl
  procs := fun _ _ _ => Iff.rfl
  defined := fun q sig h => by
    obtain ⟨rfl, _⟩ := procSig_some h
    exact ⟨_, _, rfl⟩
  instances := fun q ys B h => by
    obtain ⟨_, _, rfl⟩ := procClause_some h
    intro r hr
    exact absurd hr List.not_mem_nil
  prelude := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  external := fun c τ h => by
    cases (ext_some h).2
    exact ⟨int_nameFree, .base .int⟩
  order := orderOk_of_prec rankOk (fun _ _ => Iff.rfl)
  bulkDecl := fun q ā h => by
    obtain ⟨rfl, _⟩ := h
    exact fun h' => by cases h'
  finite := fun _ _ _ _ _ => ⟨[[lit 1]], fun ā h _ => by rw [h.2]; exact List.mem_singleton_self _⟩

/-! ### Two tasks with one pending binder -/

/-- `νc:ch(int)¹ . 0`. -/
def Q : Proc := .newc 1 int 1 .nil

/-- The main process: `νc . 0 | νc . 0`, one name for two binders. -/
def P₀ : Proc := .par Q Q

theorem q_typed : Typed D VSet.empty Ctx.empty D.ext PCtx.empty Q :=
  .newc (by decide) (.nil (fun _ hx => hx.elim) (fun _ => rfl))

theorem p₀_typed : Typed D VSet.empty Ctx.empty D.ext PCtx.empty P₀ :=
  .par (fun _ => Or.inl ⟨rfl, rfl⟩) q_typed q_typed

/-- The state after R-PAR: two tasks with the same pending binder. -/
noncomputable def S_twin : State13 :=
  settle { State13.initial P₀ 0 with
    T := setAt (setAt (setAt (State13.initial P₀ 0).T 0 none) 1 (some ⟨Q, .run⟩)) 2
      (some ⟨Q, .run⟩),
    grp := setAt (setAt (State13.initial P₀ 0).grp 1 none) 2 none }

theorem twin_step : TStep13 W (State13.initial P₀ 0) .tau 0 S_twin :=
  ⟨_, .par rfl (fun ⟨_, _, _, h, _⟩ => by cases h) rfl rfl (by decide), rfl⟩

/-- The state is well-typed. -/
theorem twin_wt : ∃ Δ, WTS13 W Δ S_twin := by
  obtain ⟨Δ, _, h⟩ := initial_reach_13_spec wf p₀_typed ⟨⟨rfl, trivial⟩, rfl, trivial⟩
    (fun _ h => absurd h List.not_mem_nil) 0 (.tail .refl ⟨_, _, twin_step⟩)
  exact ⟨Δ, h⟩

theorem twin_T {i : Ident} {t : Task} (h : S_twin.T i = some t) :
    (i = 1 ∨ i = 2) ∧ t = ⟨Q, .run⟩ := by
  have h' : setAt (setAt (setAt (State13.initial P₀ 0).T 0 none) 1 (some ⟨Q, .run⟩)) 2
      (some ⟨Q, .run⟩) i = some t := h
  by_cases h₂ : i = 2
  · subst h₂; rw [setAt_same] at h'; cases h'; exact ⟨.inr rfl, rfl⟩
  · rw [setAt_other _ _ h₂] at h'
    by_cases h₁ : i = 1
    · subst h₁; rw [setAt_same] at h'; cases h'; exact ⟨.inl rfl, rfl⟩
    · rw [setAt_other _ _ h₁] at h'
      by_cases h₀ : i = 0
      · subst h₀; rw [setAt_same] at h'; cases h'
      · rw [setAt_other _ _ h₀] at h'
        have h'' : setAt (fun _ => none) 0 (some (⟨P₀, .run⟩ : Task)) i = some t := h'
        rw [setAt_other _ _ h₀] at h''; cases h''

theorem twin_not_doomed (i : Ident) : ¬ Doomed S_twin i := by
  rintro ⟨g, _, _, h, _⟩
  have h' : setAt (setAt (fun _ => none) 1 none) 2 none i = some g := h
  by_cases h₂ : i = 2
  · subst h₂; rw [setAt_same] at h'; cases h'
  · rw [setAt_other _ _ h₂] at h'
    by_cases h₁ : i = 1
    · subst h₁; rw [setAt_same] at h'; cases h'
    · rw [setAt_other _ _ h₁] at h'; cases h'

theorem twin_no_error {e : Err} (h : Raises13 W S_twin ⟨Q, .run⟩ e) : False := by
  cases h <;> rename_i hv <;> cases hv

/-- **This representative has no step at all**: each task would allocate the name that the
other one binds. -/
theorem twin_stuck : ¬ ∃ ℓ i S', TStep13 W S_twin ℓ i S' := by
  rintro ⟨ℓ, i, S', S'', hr, _⟩
  have others : ∀ i, (i = 1 ∨ i = 2) → Others13 S_twin i 1 := by
    rintro i (rfl | rfl)
    · exact ⟨2, ⟨Q, .run⟩, by decide, rfl, by decide⟩
    · exact ⟨1, ⟨Q, .run⟩, by decide, rfl, by decide⟩
  cases hr with
  | «local» hi _ hl =>
    obtain ⟨h12, rfl⟩ := twin_T hi
    cases hl with
    | newc _ hn => exact hn (others i h12)
    | send hv => cases hv
    | sendBlk hv => cases hv
    | out hv => cases hv
    | recv hv => cases hv
    | recvEmpty hv => cases hv
    | inp hv => cases hv
    | query hq => cases hq
  | done hi _ => cases (twin_T hi).2
  | par hi _ _ _ _ => cases (twin_T hi).2
  | spawn hi _ _ => cases (twin_T hi).2
  | group hi _ _ _ => cases (twin_T hi).2
  | error hi _ hr _ => obtain ⟨_, rfl⟩ := twin_T hi; exact twin_no_error hr
  | caught hi _ hr _ => obtain ⟨_, rfl⟩ := twin_T hi; exact twin_no_error hr
  | wakeDoomed _ _ hd => exact twin_not_doomed _ hd
  | kill _ _ hd => exact twin_not_doomed _ hd

/-- **Theorem 2 for it**: up to the names of the binders, both tasks have a step. -/
theorem twin_progress {i : Ident} (h : i = 1 ∨ i = 2) :
    ∃ S₁, S_twin.Alpha S₁ ∧ ∃ ℓ S', TStep13 W S₁ ℓ i S' ∧ ℓ ≠ .ok ∧ ℓ ≠ .dead := by
  obtain ⟨Δ, hw⟩ := twin_wt
  have hi : S_twin.T i = some ⟨Q, .run⟩ := by rcases h with rfl | rfl <;> rfl
  obtain ⟨S₁, ha, _, hs⟩ := theorem2_13_spec wf hw hi (.inl rfl)
  exact ⟨S₁, ha, hs⟩

end RWF

end StreamLog
