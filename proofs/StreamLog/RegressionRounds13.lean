/-
StreamLog v0.13.12, §3.6 and §4.2: **the rounds of Lemma 7(a) on concrete programs**.

* `RExt.reach_rounds`: for the program of `RegressionExt`, which satisfies `Program.Standing13`, the
  evaluation of `reach[{1}]` ends, and has found the row `2`.
* `RFlat`: **a program that the definition of *flat* refuses, and has to.** In

  ```
  pred q(+set(int), -int)       q(s, x) :- x = 1 . 0
  pred p(-int)                  p(x) :- (∃s:set(int)) s = {1} . q(s, x) . 0
  ```

  `p` is not eligible by §3.6: the relation argument of its call of `q` is not a relation parameter
  of the clause, and the clause has a term that is a set (`RFlat.not_flat`, `RFlat.not_standing`).
  The program satisfies `Program.Core13` (`RFlat.core`), `Program.AggSet` and `Program.AggPicks`:
  the call is outside recursion and `ext(p)` is finite. But `Inst(p)` has no instance `q[{1}]`, so
  no evaluation finds the row `1` of `ext(p)` (`RFlat.p_one`, `RFlat.rounds_miss`): the rounds of
  Lemma 7(a) need the definition of §3.6 and not only `Program.Core13`.
-/
import StreamLog.Evaluation13
import StreamLog.RegressionExt

namespace StreamLog

namespace RExt

open Fx FxT

theorem one_typed : RInst.Typed W.D ("reach", [one]) := by
  refine ⟨reachSig, rfl, .cons (.set ?_ (Ty.NameFree.base D .int)) .nil⟩
  intro v hv
  cases List.mem_singleton.1 hv
  exact .const .int

/-- **The evaluation of `reach[{1}]` ends, and every complete one has the row `2`.** -/
theorem reach_rounds :
    (∃ Cs E, Eval W cls ("reach", [one]) Cs E ∧ AllDone W cls ("reach", [one]) Cs) ∧
    ∀ Cs E, Eval W cls ("reach", [one]) Cs E → AllDone W cls ("reach", [one]) Cs →
      E "reach" [one, lit 2] := by
  have h := lemma7_a_rounds_v13 standing (.inr (.inl rfl)) one_typed
  exact ⟨h.1, fun Cs E he hd => (h.2 Cs E he hd [one, lit 2] rfl).2 reach_two⟩

end RExt

/-- An evaluation has atoms of the instances of `Inst(r)` only. -/
theorem eval_insts {P : Program} {cls : Sym → List (List Var × Goal)} {r : RInst}
    {Cs : List (RInst → Prop)} {E : AtomSet} (h : Eval P cls r Cs E) :
    ∀ q vs, E q vs → Insts P cls r (P.D.instOf q vs) := by
  induction h with
  | start => exact fun _ _ h => h.elim
  | @comp Cs E C n _ hC _ _ _ ih =>
    rintro q vs (h | h)
    · exact ih q vs h
    · cases n with
      | zero => exact h.elim
      | succ n => exact hC.insts h.1

namespace RFlat

open Fx FxT

def setInt : Ty := .set int
def one : Term := .setv [lit 1]
def pSig : List (IO × Ty) := [(.out, int)]
def qSig : List (IO × Ty) := [(.inp, setInt), (.out, int)]

def D : Decls :=
  { RWF.D with
    predSig := fun q => if q = "p" then some pSig else if q = "q" then some qSig else none
    builtinSig := fun _ => none
    gpuEligible := fun q => q = "p" ∨ q = "q" }

def pBody : Goal := .ex 1 setInt (.unify (.var 1) one
  (.call (.user (.plain "q")) [.var 1, .var 0] .nil))
def qBody : Goal := .unify (.var 1) (lit 1) .nil

def cls (q : Sym) : List (List Var × Goal) :=
  if q = "p" then [([0], pBody)] else if q = "q" then [([0, 1], qBody)] else []

def lev : Sym → Nat := fun _ => 0
def grp (q : Sym) : Nat := if q = "p" then 1 else 0

def P : Program where
  D := D
  predVariants := clauseVariants D cls
  procVariant := procVariants D
  lt := Term.Prec RWF.rank
  bulkExt := fun _ _ => False
  interp := fun _ _ => False
  completions := fun _ _ => []
  aggregate := fun _ _ => none

theorem cls_mem {q : Sym} {c : List Var × Goal} (h : c ∈ cls q) :
    (q = "p" ∧ c = ([0], pBody)) ∨ (q = "q" ∧ c = ([0, 1], qBody)) := by
  unfold cls at h
  split at h
  · rename_i e; exact .inl ⟨e, List.mem_singleton.1 h⟩
  · split at h
    · rename_i e; exact .inr ⟨e, List.mem_singleton.1 h⟩
    · cases h

theorem predSig_some {q : Sym} {sig : List (IO × Ty)} (h : D.predSig q = some sig) :
    (q = "p" ∧ sig = pSig) ∨ (q = "q" ∧ sig = qSig) := by
  have h' : (if q = "p" then some pSig else if q = "q" then some qSig else none) = some sig := h
  split at h'
  · rename_i e; exact .inl ⟨e, (Option.some.inj h').symm⟩
  · split at h'
    · rename_i e; exact .inr ⟨e, (Option.some.inj h').symm⟩
    · cases h'

theorem one_ty (Δ : NCtx) (Γ : Ctx) : HasTy D Δ Γ one setInt := by
  refine .set (fun v hv => ?_) (Ty.NameFree.base D .int)
  cases List.mem_singleton.1 hv
  exact .const .int

theorem pBody_ok : PureClauseOk D pSig [0] pBody where
  arity := rfl
  linear := by decide
  typed := by
    refine .ex rfl (.unify (τ := setInt) (.var (m := .u) rfl) (one_ty _ _)
      (.call ⟨qSig, ⟨qSig, rfl, instSubst_id, (Schema.inst_id qSig).symm⟩,
        .cons (.var (m := .g) rfl) (fun _ x hx => ?_)
          (.cons (.var (m := .u) rfl) (fun e => by cases e) .nil), rfl⟩ (.nil fun z hz => ?_)))
    · simp only [Term.vars, List.mem_singleton] at hx
      subst hx; rfl
    · rcases hz with (rfl | hz) | rfl
      · rfl
      · exact hz.elim
      · rfl

theorem qBody_ok : PureClauseOk D qSig [0, 1] qBody where
  arity := rfl
  linear := by decide
  typed := by
    refine .unify (τ := int) (.var (m := .u) rfl) (.const .int) (.nil fun z hz => ?_)
    rcases hz with rfl | hz
    · rfl
    · exact hz.elim

theorem clauses : P.ClausesOk cls where
  pred := fun q sig₀ hq c hc => by
    rcases predSig_some hq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · cases List.mem_singleton.1 (hc : c ∈ [([0], pBody)])
      exact pBody_ok
    · cases List.mem_singleton.1 (hc : c ∈ [([0, 1], qBody)])
      exact qBody_ok
  proc := fun q ys B h => by
    obtain ⟨rfl, rfl, rfl⟩ := RWF.procClause_some h
    refine ⟨[.val .inp int], rfl, ⟨rfl, List.nodup_cons.mpr ⟨List.not_mem_nil, List.nodup_nil⟩,
      trivial, ?_⟩⟩
    refine .newc (show D.ext 1 = none by decide) ?_
    refine .send (τ := int) (.chan rfl) ?_ (.var (m := .g) rfl) ?_ ?_
    · intro x hx; cases hx
    · intro x hx
      cases List.mem_singleton.mp hx
      rfl
    · exact .nil (fun x hx => hx.elim) (fun _ => rfl)

theorem calls_mem {q q' : Sym} {c : List Var × Goal} (h : c ∈ cls q) (hq : c.2.Calls q') :
    q = "p" ∧ q' = "q" := by
  rcases cls_mem h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rcases hq with rfl | hq
    · exact ⟨rfl, rfl⟩
    · exact hq.elim
  · exact hq.elim

theorem reachable {root q : Sym} (hroot : D.gpuEligible root) (h : PReach cls root q) :
    q = "p" ∨ q = "q" := by
  induction h with
  | refl => exact hroot
  | step _ hc hq _ => exact .inr (calls_mem hc hq).2

theorem flat {root : Sym} (hroot : D.gpuEligible root) : FlatFor D cls grp root where
  sig := fun q hq => by
    rcases reachable hroot hq with rfl | rfl
    · exact ⟨pSig, rfl, fun e he => by cases List.mem_singleton.1 he; rfl⟩
    · refine ⟨qSig, rfl, fun e he => ?_⟩
      simp only [qSig, List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl <;> rfl
  plain := fun q _ c hc => by
    rcases cls_mem hc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨rfl, trivial⟩
    · trivial
  rank := fun q _ c hc q' hq' => by
    obtain ⟨rfl, rfl⟩ := calls_mem hc hq'; decide
  groups := fun q _ => .inl fun c hc q' hq' => by
    obtain ⟨rfl, rfl⟩ := calls_mem hc hq'; decide

/-- Everything that `Program.Core13` asks holds. -/
theorem core : P.Core13 cls lev where
  extCh := RWF.okC.extCh
  extFin := RWF.okC.extFin
  extClosed := RWF.okC.extClosed
  external := fun c τ h => ⟨by
    cases (RWF.ext_some h).2
    exact Ty.NameFree.base D .int, by
    cases (RWF.ext_some h).2
    exact .base .int⟩
  dataWF := RWF.okC.dataWF
  prelude := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  defined := RWF.wf.defined
  finite := ⟨["p", "q"], fun q hq => by
    obtain ⟨c, hc⟩ := List.exists_mem_of_ne_nil _ hq
    rcases cls_mem hc with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> simp⟩
  clauses := clauses
  instances := RWF.wf.instances
  strat := fun q c hc => by
    rcases cls_mem hc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨Nat.le_refl _, trivial⟩
    · trivial
  flat := fun _ h => ⟨grp, flat h⟩
  preds := fun _ _ => Iff.rfl
  procs := fun _ _ _ => Iff.rfl
  order := orderOk_of_prec (rank := RWF.rank)
    ⟨RWF.rankOk.consts, RWF.rankOk.cons, RWF.rankOk.mixed⟩ (fun _ _ => Iff.rfl)
  builtins := fun _ _ h => by cases h
  interp := fun _ _ h => h.elim
  aggregates := fun _ _ _ _ _ _ _ _ h => by cases h

/-- The relation argument of the call of `q` is not a relation parameter. -/
theorem not_relFlat : ¬ RelFlat P.D cls "p" := fun h => by
  obtain ⟨y, hy, _⟩ := h "p" .refl pSig ([0], pBody) (.plain "q") [.var 1, .var 0] rfl
    List.mem_cons_self (.inl ⟨rfl, rfl⟩) (.var 1) List.mem_cons_self
  exact absurd hy List.not_mem_nil

theorem aggSet : P.AggSet := fun _ _ _ _ => rfl

theorem aggPicks : P.AggPicks := fun _ _ _ _ h => by cases h

/-- **`p` is not flat** (§3.6). -/
theorem not_flat (ρ : Sym → Nat) : ¬ Flat36 P.D cls ρ "p" := fun F => not_relFlat F.relFlat

/-- So the program does not satisfy the standing hypotheses. -/
theorem not_standing (ℓ : Sym → Nat) : ¬ P.Standing13 cls ℓ := fun h => by
  obtain ⟨ρ, F⟩ := h.eligible "p" (.inl rfl)
  exact not_flat ρ F

/-- `ext(p)` has the row `1`. -/
theorem p_one : P.ExtOf cls lev "p" [lit 1] := by
  refine ⟨.inl rfl, pSig, rfl, rfl, fun e v hev hio => ?_, ?_⟩
  · cases List.mem_singleton.1 (hev : (e, v) ∈ [((IO.out, int), lit 1)])
    cases hio
  refine (PerfectModel.fixpoint core.strat _ _).2 ?_
  refine .call (c := ([0], pBody)) (Subst.empty.upd 0 (lit 1)) List.mem_cons_self rfl
    (fun y hy => ?_) ?_ .nil
  · cases List.mem_singleton.1 (Subst.zip_dom [0] _ _ hy)
    rfl
  rw [Goal.tsubst_id]
  refine .ex one ⟨fun z hz => by simp [one, lit, Term.vars, Term.varsL] at hz, one_ty _ _⟩
    (.unify rfl ?_)
  refine .call (c := ([0, 1], qBody)) ((Subst.empty.upd 0 one).upd 1 (lit 1))
    List.mem_cons_self rfl (RExt.par₂ rfl rfl) ?_ .nil
  rw [show (Ref.plain "q").inst = Inst.id from rfl, Goal.tsubst_id]
  exact .unify rfl .nil

/-- The instances of `Inst(p)`: the relation argument of `q` is not a value. -/
theorem insts {x : RInst} (h : Insts P cls ("p", []) x) :
    x = ("p", []) ∨ x = ("q", [.var 1]) := by
  induction h with
  | refl => exact .inl rfl
  | @tail x y _ hu ih =>
    obtain ⟨sig, c, r, ū, hsig, hc, ha, hy₁, hy₂⟩ := hu
    rcases ih with rfl | rfl
    · cases (hsig : some pSig = some sig)
      cases List.mem_singleton.1 (hc : c ∈ [([0], pBody)])
      rcases ha with ⟨h, rfl⟩ | h
      · cases h
        exact .inr (Prod.ext hy₁ hy₂)
      · exact h.elim
    · cases List.mem_singleton.1 (hc : c ∈ [([0, 1], qBody)])
      exact ha.elim

theorem no_inst : ¬ Insts P cls ("p", []) ("q", [one]) := fun h => by
  rcases insts h with h | h
  · exact absurd (congrArg Prod.fst h) (by decide)
  · have h' : ([one] : List Term) = [.var 1] := congrArg Prod.snd h
    simp [one] at h'

/-- **The rounds miss a row of the extension**: no evaluation finds `p(1)`, though `p_one`. -/
theorem rounds_miss {Cs : List (RInst → Prop)} {E : AtomSet} (h : Eval P cls ("p", []) Cs E) :
    ¬ E "p" [lit 1] := by
  induction h with
  | start => exact id
  | @comp Cs E C n he hC _ _ _ ih =>
    rintro (h | h)
    · exact ih h
    · cases n with
      | zero => exact h
      | succ n =>
        obtain ⟨_, sig, c, σ, _, hc, _, _, hb⟩ := h
        cases List.mem_singleton.1 (hc : c ∈ [([0], pBody)])
        obtain ⟨v, _, hv, hq, _⟩ := hb
        have hv' : v = one := by
          have h₁ : (σ.upd 1 v).app 1 = one := by
            simpa [Term.subst, one, lit, Term.substL] using hv
          rwa [Subst.app_upd_self] at h₁
        subst hv'
        have hi : P.D.instOf "q" (Term.substL (σ.upd 1 one) [.var 1, .var 0]) =
            ("q", [one]) := by
          show ("q", [(σ.upd 1 one).app 1]) = _
          rw [Subst.app_upd_self]
        rcases hq with ⟨hq, _⟩ | ⟨_, hq⟩
        · exact no_inst (hi ▸ hC.insts hq)
        · exact no_inst (hi ▸ eval_insts he _ _ hq)

end RFlat

end StreamLog
