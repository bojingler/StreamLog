/-
StreamLog v0.13.16: **the hypotheses of the main theorems can be met, all together.**

A theorem whose hypotheses contradict each other is true and says nothing. For a form of Theorem 4 with hypotheses on the predicate `Theorem4v13Witness` shows that
they hold together, and for the theorems on traces `RegressionChecked`. Here are witnesses for the others, for programs of which the kernel computes that
they are well-typed (`Written.checked`):

* Theorems 1 and 2: a well-typed state with a task that calls a procedure, and its step (`state_typed`, `state_steps`).
* Theorem 5 asks for a realized query besides (`query_realized`); that its search may be finite or not, `Theorem4v13Witness` shows.
* Theorem 3(c): a fair and maximal execution in which a task waits for a future for ever (`waits_for_ever`): `νf:int . wait f(x) . f! := x`.
* `traces_exact`: the same program with an exploration that is accepted; its only trace is `δ` (`only_deadlock`).
* Corollary 1.1: a call in a state that the program reaches, with an output, and an execution in which it returns (`call_returns`):
  `give(X) :- X = 1`.
* Theorem 4(b) and (c), as they are stated: a query by `tabled all` whose depth-first search ends (`bulk_same`), and one by `all` whose search has
  no end (`bulk_endless`).
-/
import StreamLog.RegressionChecked
import StreamLog.Theorems45v13

namespace StreamLog.RMet

open RChecked

/-! ### Theorems 1, 2 and 5 -/

/-- The first state of the program of `RegressionChecked` is well-typed. -/
theorem state_typed : WTS13 W.spec W.decls.ext (State13.initial W.start 0) :=
  have ⟨a, b, c⟩ := Written.start_ok checked_yes
  initial_v13 (Written.standing checked_yes).toCore13 a b c 0

/-- So Theorem 2 speaks of it: its task, which calls a procedure, has a step. -/
theorem state_steps : ∃ S₁, (State13.initial W.start 0).Alpha S₁ ∧ WTS13 W.spec W.decls.ext S₁ ∧
    ∃ l S', TStep13 W.spec S₁ l 0 S' ∧ l ≠ .ok ∧ l ≠ .dead :=
  theorem2_v13 (Written.standing checked_yes).toCore13 state_typed (i := 0) (t := ⟨W.start, .run⟩) rfl (.inl rfl)

/-- `full(cons(7, nil))` at `α ↦ int`. -/
def asked : PredSym := .user ⟨"full", atInt⟩

theorem query_realized : Realized W.decls NCtx.empty asked full := by
  have h : (queryB W.decls W.conNames [] NCtx.empty Ctx.empty asked full).isSome = true := by decide +kernel
  obtain ⟨Γ₁, h⟩ := Option.isSome_iff_exists.mp h
  refine ⟨Ctx.empty, Γ₁, Ctx.allU_empty, queryB_sound W.conNames_all (fun q hq => ?_) h⟩
  cases List.mem_singleton.mp hq
  exact fun _ _ => .inr rfl

/-! ### A task that waits for ever: Theorem 3(c) and `traces_exact` -/

/-- `νf:int . wait f(x) . f! := x . 0`, with the declarations of `RegressionChecked`; the name `1` is `f`. -/
def V : Written := { W with main := .newf 1 (.base .int) (.act (.wait (.name 1) 0) (.act (.bind (.fut 1) (.var 0)) .nil)) }

theorem V_checked : V.checked = true := by decide +kernel

/-- What the functions are given. -/
def σ : Setting := V.setting 50 3 2

theorem σ_ok (Δ : NCtx) : σ.Ok V.spec Δ :=
  standard_ok (Written.standing V_checked) (fun _ _ => Iff.rfl) V.conNames_all (okValue_ok V.program V.conNames_all) 50 3 2 Δ

/-- The state after the next step of the only task. -/
def after (F : FState) : FState := ((stepF V.program σ F { task := 0 }).map Prod.snd).getD F

def F₀ : FState := .initial V.start
def F₁ : FState := after F₀
def F₂ : FState := after F₁

/-- Whether the only task can go on, without showing anything. -/
def goes (F : FState) : Bool := (stepF V.program σ F { task := 0 }).any (fun r => decide (r.1 = .tau))

theorem goes_step {F : FState} (h : goes F = true) : stepF V.program σ F { task := 0 } = some (.tau, after F) := by
  unfold goes at h
  unfold after
  cases e : stepF V.program σ F { task := 0 } with
  | none => rw [e] at h; cases h
  | some r =>
    rw [e] at h
    have h : r.1 = .tau := by simpa using h
    obtain ⟨ℓ, U⟩ := r
    cases h; rfl

theorem goes₀ : goes F₀ = true := by decide +kernel
theorem goes₁ : goes F₁ = true := by decide +kernel
/-- The end is a deadlock. -/
theorem ends₂ : F₂.endsF V.decls = some .dead := by decide +kernel
theorem waits₂ : (F₂.T.lookup 0).any (fun t => match t.st with | .waitf φ => decide (φ = 1) | _ => false) = true := by decide +kernel

theorem reached₀ : Reached V.program V.cls V.level true V.start [] V.ps F₀.den [] [] := by
  have ⟨a, b, c⟩ := Written.start_ok V_checked
  rw [show F₀.den = State13.initial V.start 0 from FState.initial_den V.start]
  exact ⟨⟨[], .nil, rfl⟩, ⟨_, initial_v13 (Written.standing V_checked).toCore13 a b c 0⟩, initial_ends V.start 0, initial_instOn Written.start_on 0,
    fun _ h => by cases h⟩

theorem step₀ : TStep13 V.spec F₀.den .tau 0 F₁.den := reached₀.computed (Written.standing V_checked) σ_ok (goes_step goes₀)

theorem reached₁ : Reached V.program V.cls V.level true V.start [] V.ps F₁.den [] [] :=
  reached₀.own (Written.standing V_checked) Written.instOn step₀ (fun _ _ h => by cases h)

theorem step₁ : TStep13 V.spec F₁.den .tau 0 F₂.den := reached₁.computed (Written.standing V_checked) σ_ok (goes_step goes₁)

theorem reached₂ : Reached V.program V.cls V.level true V.start [] V.ps F₂.den [] [] :=
  reached₁.own (Written.standing V_checked) Written.instOn step₁ (fun _ _ h => by cases h)

/-- The execution: two steps, and then nothing more is possible. -/
def E : AExec13 V.spec where
  S := fun n => match n with | 0 => F₀.den | 1 => F₁.den | _ => F₂.den
  len := some 2
  ℓ := fun _ => .tau
  a := fun _ => 0
  step := fun n hn => by
    have := hn 2 rfl
    match n, this with
    | 0, _ => exact step₀
    | 1, _ => exact step₁

/-- **Every hypothesis of Theorem 3(c) holds of it**: the execution begins in a well-typed state, is fair and maximal, and from its second step
on the task waits for the future. So the theorem speaks of it, and says that the future stays unresolved, with one owner. -/
theorem waits_for_ever : E.Maximal ∧ E.Fair ∧ (∀ n, 2 ≤ n → E.InRange n → ∃ Q, (E.S n).T 0 = some ⟨Q, .waitf 1⟩) ∧
    F₂.den.Φ 1 = some .unbound ∧ ∃ Δ' Pis, WTW13 V.spec Δ' F₂.den Pis ∧ OneOwner13 F₂.den Pis 1 := by
  have hmax : E.Maximal := by
    intro L hL ℓ j S' hs
    cases hL
    cases (show Step13 V.spec F₂.den .dead none from reached₂.endsF (Written.standing V_checked) ends₂ _ (State13.Alpha.of_eq _)) with
    | haltDead _ hno => exact (hno ⟨_, _, _, hs⟩).elim
  have hlen : E.len ≠ none := by intro h; cases h
  have hfair : E.Fair := ⟨fun h => (hlen h).elim, fun h => (hlen h).elim, fun h => (hlen h).elim⟩
  have hstay : ∀ n, 2 ≤ n → E.InRange n → ∃ Q, (E.S n).T 0 = some ⟨Q, .waitf 1⟩ := by
    intro n h₁ h₂
    have h₂ := h₂ 2 rfl
    obtain rfl : n = 2 := Nat.le_antisymm h₂ h₁
    have h := waits₂
    show ∃ Q, F₂.T.lookup 0 = _
    cases e : F₂.T.lookup 0 with
    | none => rw [e] at h; cases h
    | some t =>
      rw [e] at h
      obtain ⟨Q, st⟩ := t
      cases st with
      | waitf φ =>
        have : φ = 1 := by simpa using h
        subst this; exact ⟨Q, rfl⟩
      | _ => cases h
  obtain ⟨Δ, h0⟩ := reached₀.typed
  have := theorem3_c_v13 (Written.standing V_checked).toCore13 E h0 hmax hfair hstay 2 (Nat.le_refl _) (fun m h => by cases h; exact Nat.le_refl _)
  exact ⟨hmax, hfair, hstay, this⟩

/-- The exploration of the program: three states, one after the other. -/
def atlas : Atlas where
  origins := [(0, some { task := 0 }), (1, some { task := 0 })]
  edge := fun k _ _ => some ⟨k + 1, ⟨⟨Ren.id, Ren.id, Ren.id⟩, [(0, Ren.id, Ren.id, [])]⟩⟩
  skip := fun _ => none

/-- `tracesF` accepts it, computed by the kernel, and names one trace: that of a run that shows nothing and ends with `δ`. -/
theorem accepted : tracesF V.program σ true V.start [] V.ps (V.ext.map Prod.fst) atlas = some [([], .dead)] := by decide +kernel

/-- **So every hypothesis of `traces_exact` holds, and the specification allows this program exactly one trace, `δ`.** -/
theorem only_deadlock (T : List Label13) (e : End) : IsTrace V.spec V.start T e ∧ inputs T = [] ↔ T = [] ∧ e = .dead := by
  have h := Written.traces_exact V_checked accepted T e
  rw [List.prefix_nil] at h
  rw [← h, List.mem_singleton, Prod.mk.injEq]

/-! ### A call that returns: Corollary 1.1 -/

def give : Ref := ⟨"give", Inst.close W.ps atInt⟩
def rest (v : Var) : Proc := .act (.sendc (.name 0) (.var v) []) .nil
def asks (v : Var) : Proc := .act (.call give [.tm (.var v)]) (rest v)
def one : Term := .const (.int 1)

/-- `give(X) :- X = 1`, and `∃x:int . give(x) . out!x . 0`. -/
def R : Written := { W with
  procs := ("give", [.val .out (.base .int)], [0], .act (.unify (.var 0) one) .nil) :: W.procs
  main := .ex 10 (.base .int) (.act (.call ⟨"give", atInt⟩ [.tm (.var 10)]) (rest 10)) }

theorem R_checked : R.checked = true := by decide +kernel

theorem R_start : R.start = .ex 10 (.base .int) (asks 10) := rfl

/-- At the call. The variable is `11` now. -/
noncomputable def S₁ : State13 := settle { State13.initial R.start 0 with T := setAt (State13.initial R.start 0).T 0 (some ⟨asks 11, .run⟩) }

theorem not_doomed {S : State13} (h : S.grp 0 = none) : ¬ Doomed S 0 := by
  rintro ⟨g, _, _, hg, _⟩; rw [h] at hg; cases hg

theorem to_call : TStep13 R.spec (State13.initial R.start 0) .tau 0 S₁ :=
  ⟨_, .local (t := ⟨.ex 10 (.base .int) (asks 10), .run⟩) rfl (not_doomed rfl) (.ex (x' := 11) (by decide) (by decide)), rfl⟩

/-- The body of `give`, and what is left of it when the call returns. -/
def body : Proc := .act (.unify (.var 11) one) .nil

/-- After the call, and after its return. -/
noncomputable def S₂ : State13 := settle { S₁ with Φ := S₁.Φ, M := S₁.M, T := setAt S₁.T 0 (some ⟨rep [11] (rest 11) [.var 11] body, .run⟩) }
noncomputable def S₃ : State13 := settle { S₂ with Φ := S₂.Φ, M := S₂.M, T := setAt S₂.T 0 (some ⟨rep [11] (rest 11) [one] .nil, .run⟩) }

theorem one_mgu : IsMgu (Subst.single 11 one) [.var 11] [one] := by
  have h := IsMgu.elim (x := 11) (s := one) (ts := []) (us := []) (by decide) .nil
  rwa [show (Subst.single 11 one).comp Subst.empty = Subst.single 11 one from by
    funext z; by_cases hz : z = 11 <;> simp [Subst.comp, Subst.single, Subst.empty, hz, one, Term.subst]] at h

theorem int_free (D : Decls) : InstSubst D give.inst := by
  intro π _
  show Ty.NameFree D (if π ∈ W.ps then Ty.base .int else Ty.base .int)
  split <;> exact Ty.NameFree.base D _

theorem int_noMsg : give.inst.NoMsg := by
  intro π
  show Ty.NotMsg (if π ∈ W.ps then Ty.base .int else Ty.base .int)
  split <;> exact fun _ _ h => by cases h

/-- What the process after the call is, with its variable still open. -/
def after₁ : Proc := (rest 11).subst (Subst.zip [11] [.var 11])

theorem calls : OwnStep13 R.spec 0 [11] (rest 11) S₁ [.var 11] (.act (.call give [.tm (.var 11)]) .nil) .tau S₂ [.var 11] body := by
  have hb : BStep13 R.spec S₁ (Others13 S₁ 0) ⟨.act (.call give [.tm (.var 11)]) .nil, .run⟩ .tau Subst.empty [20, 20] [] S₁.Φ S₁.M ⟨body, .run⟩ :=
    .proc (ys := [20]) (Bq := .act (.unify (.var 20) one) .nil)
      ⟨int_free _, int_noMsg, [0], .act (.unify (.var 0) one) .nil, rfl, Ren.swap 0 20, Ren.id, fun _ _ => rfl, rfl, rfl⟩ (by decide) (fun c h => by cases h)
  have hl := bstep13_sound (Q := after₁) hb (by decide) (by decide) (by decide) (fun y h => by cases h)
  exact ⟨_, .local (θ := Subst.empty) (zs := [20, 20]) (ns := []) rfl (not_doomed rfl) hb hl (by unfold FreshTuple; decide), rfl⟩

theorem returns : OwnStep13 R.spec 0 [11] (rest 11) S₂ [.var 11] body .tau S₃ [one] .nil := by
  have hb : BStep13 R.spec S₂ (Others13 S₂ 0) ⟨body, .run⟩ .tau (Subst.single 11 one) [] [] S₂.Φ S₂.M ⟨.nil, .run⟩ := .unify one_mgu
  have hl := bstep13_sound (Q := after₁) hb (by decide) (by decide) (by decide) (fun y h => by cases h)
  exact ⟨_, .local (θ := Subst.single 11 one) (zs := []) (ns := []) rfl (not_doomed rfl) hb hl (by unfold FreshTuple; decide), rfl⟩

/-- The context at the call: the variable, of which nothing is known yet. -/
def Γ₁ : Ctx := fun x => if x = 11 then some (.base .int, .u) else none

/-- **Every hypothesis of Corollary 1.1 holds of the call of `give`**, in a state that the program reaches, and the call returns. So the corollary
speaks of it: the output is ground, of its type, and the task goes on with `out!1`. -/
theorem call_returns : ∃ Δ Pis, WTW13 R.spec Δ S₁ Pis ∧ Γ₁.AllU ∧ S₁.T 0 = some ⟨.act (.call give [.tm (.var 11)]) (rest 11), .run⟩ ∧
    Typed R.decls VSet.empty Γ₁ Δ (Pis 0) (.act (.call give [.tm (.var 11)]) (rest 11)) ∧
    TExec13 R.spec 0 [11] (rest 11) S₁ [.var 11] (.act (.call give [.tm (.var 11)]) .nil) S₃ [one] .nil ∧
    Returned13 R.spec Δ Γ₁ 0 [11] (rest 11) [.var 11] S₃ [one] := by
  have hP := (Written.standing R_checked).toCore13
  have ⟨a, b, c⟩ := Written.start_ok R_checked
  obtain ⟨Δ, hle, hw⟩ := theorem1_v13 hP (initial_v13 hP a b c 0) to_call
  obtain ⟨Pis, hw, _⟩ := hw.typed
  have hT : S₁.T 0 = some ⟨asks 11, .run⟩ := rfl
  have hno : Pis 0 = PCtx.empty := by
    obtain ⟨Γ, _, ht⟩ := (hw.tasks 0 _ hT).proc
    funext w
    cases e : Pis 0 w with
    | none => rfl
    | some τ => exact absurd ((lemma2_iii ht w).mpr (by rw [e]; exact fun h => by cases h)) (by rw [show (asks 11).fcaps = [] from rfl]; exact fun h => by cases h)
  have hsig : R.decls.HasProcSig give [.val .out (.base .int)] := ⟨_, rfl, int_free _, rfl⟩
  have hU : Γ₁.AllU := by
    intro x τ m h
    unfold Γ₁ at h
    split at h <;> cases h; rfl
  have hty₀ : Typed R.decls VSet.empty Γ₁ R.decls.ext (capsOf []) (asks 11) :=
    procB_sound (O := []) (el := fun _ => false) (ps := R.ps) R.conNames_all (fun _ h => by cases h) (fun _ h => by cases h) _
      (fun r hr π hπ => by
        cases List.mem_singleton.mp (show r ∈ [give] from hr)
        exact .inr (by show (if π ∈ W.ps then _ else _) = _; split <;> rfl)) (by decide +kernel)
  have hty : Typed R.decls VSet.empty Γ₁ Δ (Pis 0) (asks 11) := by
    rw [hno]
    exact hty₀.weaken (fun _ _ m h => ⟨m, h, id⟩) hle (fun x h => by cases h) (fun x h => by cases h)
  have hexec := TExec13.own calls (TExec13.own returns .refl)
  have hx : ∀ x, Γ₁ x ≠ none ↔ x ∈ [11] := by
    intro x; unfold Γ₁; by_cases h : x = 11 <;> simp [h]
  exact ⟨Δ, Pis, hw, hU, hT, hty, hexec, corollary1_1_v13 hP hw hU hT hty hx (τs := [.base .int]) (.cons (.var (m := .u) rfl) .nil) hsig hexec⟩

/-! ### A bulk query whose search ends: Theorem 4(b) -/

def found : Ref := ⟨"some", Inst.close W.ps atInt⟩
/-- `{1} = k all(x : some(x)) . 0`. -/
def bulk (k : AllKind) (v : Var) : Proc := .act (.all k (.setv [one]) (.var v) (.user found) [.var v]) .nil

/-- `some(X) :- X = 1`, and a process that asks for all `X` by `tabled all`. -/
def B : Written := { W with
  sigs := ("some", [(.out, .base .int)]) :: W.sigs
  clauses := ("some", [([0], .unify (.var 0) one .nil)]) :: W.clauses
  levels := ("some", 0) :: W.levels
  groups := ("some", 2) :: W.groups
  bulk := [("some", ["some"])]
  main := .ex 10 (.base .int) (.act (.all .tabled (.setv [one]) (.var 10) (.user ⟨"some", atInt⟩) [.var 10]) .nil) }

theorem B_checked : B.checked = true := by decide +kernel

noncomputable def T₁ : State13 := settle { State13.initial B.start 0 with T := setAt (State13.initial B.start 0).T 0 (some ⟨bulk .tabled 11, .run⟩) }

theorem to_bulk : TStep13 B.spec (State13.initial B.start 0) .tau 0 T₁ :=
  ⟨_, .local (t := ⟨.ex 10 (.base .int) (bulk .tabled 10), .run⟩) rfl (not_doomed rfl) (.ex (x' := 11) (by decide) (by decide)), rfl⟩

/-- The state has the form of which the theorem speaks. -/
theorem T₁_form : T₁.des 0 .tabled (.setv [one]) (.var 11) found [.var 11] .nil = T₁ := by
  refine State13.eq_of rfl rfl (funext fun j => ?_) rfl rfl
  show setAt (setAt _ 0 _) 0 _ j = setAt _ 0 _ j
  by_cases h : j = 0 <;> simp [setAt, h, bulk]

/-- The tree of the search has three nodes at most, one below the other. -/
theorem some_finite : FiniteAt B.spec (rootBranch (.user found) [.var 11]) [] := by
  refine ⟨[[], [0], [0, 0]], fun τ h => ?_⟩
  obtain ⟨b, hb⟩ := h
  have h : ∀ π b, Node B.spec (rootBranch (.user found) [.var 11]) π b → (π = [] ∧ b = rootBranch (.user found) [.var 11]) ∨
      (π = [0] ∧ ∃ r t u, b = (r, .unify t u .nil)) ∨ (π = [0, 0] ∧ ∃ r, b = (r, .nil)) := by
    intro π b hb
    induction hb with
    | root => exact .inl ⟨rfl, rfl⟩
    | @child π b i b' _ hc ih =>
      obtain ⟨Ξ, hs, hi⟩ := hc
      rcases ih with ⟨rfl, rfl⟩ | ⟨rfl, r, t, u, rfl⟩ | ⟨rfl, r, rfl⟩
      · cases hs with
        | @call _ _ _ _ _ cs hv _ =>
          have hl : VariantList found.inst cs [([0], .unify (.var 0) one .nil)] := hv.2.2
          match cs, hl with
          | [c], hl =>
            obtain ⟨⟨ρ, rfl⟩, _⟩ := hl
            cases i with
            | zero => cases hi; exact .inr (.inl ⟨rfl, _, _, _, rfl⟩)
            | succ i => simp at hi
      · cases hs with
        | unify _ =>
          cases i with
          | zero => cases hi; exact .inr (.inr ⟨rfl, _, rfl⟩)
          | succ i => simp at hi
        | fail _ => simp at hi
      · cases hs
  rcases h _ _ hb with ⟨e, _⟩ | ⟨e, _⟩ | ⟨e, _⟩ <;> rw [e] <;> decide

/-- **Every hypothesis of Theorem 4(b) holds of this query**, as the theorem is stated, in a state that the program reaches. So the same process with
`all` does the same as with `tabled all`. -/
theorem bulk_same : (∃ Δ, WT13 B.spec Δ T₁) ∧ FiniteAt B.spec (rootBranch (.user found) [.var 11]) [] ∧
    TraceEq (CStep B.spec) (CStep B.spec) (some (T₁.des 0 .dfs (.setv [one]) (.var 11) found [.var 11] .nil)) (some T₁) := by
  have hP := Written.standing B_checked
  have ⟨a, b, c⟩ := Written.start_ok B_checked
  obtain ⟨Δ, _, hw⟩ := theorem1_v13 hP.toCore13 (initial_v13 hP.toCore13 a b c 0) to_bulk
  have hw : WT13 B.spec Δ (T₁.des 0 .tabled (.setv [one]) (.var 11) found [.var 11] .nil) := by rw [T₁_form]; exact hw.typed.wt
  have h := (theorem4_b_v13 hP (k := .tabled) (show found.sym ∈ B.bulk.map Prod.fst from .head _) (by decide) hw some_finite).2
  rw [T₁_form] at h hw
  exact ⟨⟨Δ, hw⟩, some_finite, h⟩

/-! ### A bulk query whose search has no end: Theorem 4(c) -/

def round : Ref := ⟨"loop", Inst.close W.ps atInt⟩
def turns (k : AllKind) (v : Var) : Proc := .act (.all k (.setv [one]) (.var v) (.user round) [.var v]) .nil

/-- `loop(X) :- loop(X)`, and a process that asks for all `X` by `all`. -/
def L : Written := { W with
  sigs := ("loop", [(.out, .base .int)]) :: W.sigs
  clauses := ("loop", [([0], .call (.user ⟨"loop", same⟩) [.var 0] .nil)]) :: W.clauses
  levels := ("loop", 0) :: W.levels
  groups := ("loop", 2) :: W.groups
  bulk := [("loop", ["loop"])]
  main := .ex 10 (.base .int) (.act (.all .dfs (.setv [one]) (.var 10) (.user ⟨"loop", atInt⟩) [.var 10]) .nil) }

theorem L_checked : L.checked = true := by decide +kernel

noncomputable def L₁ : State13 := settle { State13.initial L.start 0 with T := setAt (State13.initial L.start 0).T 0 (some ⟨turns .dfs 11, .run⟩) }

theorem to_loop : TStep13 L.spec (State13.initial L.start 0) .tau 0 L₁ :=
  ⟨_, .local (t := ⟨.ex 10 (.base .int) (turns .dfs 10), .run⟩) rfl (not_doomed rfl) (.ex (x' := 11) (by decide) (by decide)), rfl⟩

theorem L₁_form : L₁.des 0 .dfs (.setv [one]) (.var 11) round [.var 11] .nil = L₁ := by
  refine State13.eq_of rfl rfl (funext fun j => ?_) rfl rfl
  show setAt (setAt _ 0 _) 0 _ j = setAt _ 0 _ j
  by_cases h : j = 0 <;> simp [setAt, h, turns]

/-- The query leads to itself. -/
theorem loop_child : Child L.spec (rootBranch (.user round) [.var 11]) 0 (rootBranch (.user round) [.var 11]) := by
  have hi : (Inst.leave W.ps same).comp round.inst = round.inst := by
    funext π
    show ((if π ∈ W.ps then Ty.param π else Ty.param π)).isubst round.inst = round.inst π
    split <;> rfl
  refine ⟨_, .call (cs := [([20], .call (.user ⟨"loop", (Inst.leave W.ps same).comp round.inst⟩) [.var 20] .nil)])
    ⟨⟨_, rfl⟩, int_free _, ⟨Ren.swap 0 20, rfl⟩, trivial⟩ ?_, ?_⟩
  · intro c hc z hz
    cases List.mem_singleton.mp hc
    have hz' : z = 20 := by simpa [Goal.vars, Term.varsL, Term.vars] using hz
    subst hz'; decide
  · rw [hi]; rfl

theorem loop_endless : ¬ FiniteAt L.spec (rootBranch (.user round) [.var 11]) [] := by
  have hnode : ∀ k : Nat, IsNode L.spec (rootBranch (.user round) [.var 11]) (List.replicate k 0) := by
    intro k
    refine ⟨rootBranch (.user round) [.var 11], ?_⟩
    induction k with
    | zero => exact .root
    | succ k ih => rw [List.replicate_succ']; exact .child ih loop_child
  rintro ⟨l, hl⟩
  have hlen : ∀ (l : List (List Nat)) τ, τ ∈ l → τ.length ≤ (l.map List.length).sum := by
    intro l
    induction l with
    | nil => intro _ h; exact absurd h List.not_mem_nil
    | cons a l ih =>
      intro τ h
      simp only [List.map_cons, List.sum_cons]
      rcases List.mem_cons.mp h with rfl | h
      · omega
      · have := ih τ h; omega
  have h := hlen l _ (hl (List.replicate ((l.map List.length).sum + 1) 0) (hnode _))
  simp at h
  omega

/-- **Every hypothesis of Theorem 4(c) holds of this query**, as the theorem is stated, in a state that the program reaches. -/
theorem bulk_endless : (∃ Δ, WT13 L.spec Δ L₁) ∧ ¬ FiniteAt L.spec (rootBranch (.user round) [.var 11]) [] ∧
    TraceEq (CStep L.spec) (OStep L.spec 0) (some L₁) (.omega L₁) := by
  have hP := (Written.standing L_checked).toCore13
  have ⟨a, b, c⟩ := Written.start_ok L_checked
  obtain ⟨Δ, _, hw⟩ := theorem1_v13 hP (initial_v13 hP a b c 0) to_loop
  have hw : WT13 L.spec Δ (L₁.des 0 .dfs (.setv [one]) (.var 11) round [.var 11] .nil) := by rw [L₁_form]; exact hw.typed.wt
  have h := (theorem4_c_v13 hP (show round.sym ∈ L.bulk.map Prod.fst from .head _) hw loop_endless).2.1
  rw [L₁_form] at h hw
  exact ⟨⟨Δ, hw⟩, loop_endless, h⟩

end StreamLog.RMet
