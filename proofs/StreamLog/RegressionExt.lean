/-
StreamLog v0.13.12, §3.6 and §4: a program with a GPU-eligible predicate of each kind that
satisfies the standing hypotheses of §4 (`Program.Standing13`).

It extends the program of `RegressionWF13` (an environment channel, a procedure, the prelude)
with the built-ins `member` and `int::add` and the predicates

```
table edge(-int, -int)          edge(1, 2). edge(2, 1).
pred  reach(+set(int), -int)    reach(s, y) :- member(y, s) . 0
                                reach(s, y) :- (∃x:int) reach(s, x) . edge(x, y) . 0
pred  total(+set(int), -int)    total(s, n) :- (∃k:int) (k = count{x:int | reach(s, x)}) .
                                                int::add(k, 1, n) . 0
```

`reach` has a relation position and is recursive; `total` creates values, with an aggregate
over `reach` and a computing built-in, outside recursion.

* `standing`: the program satisfies `Program.Standing13`; so Theorems 1 to 3 apply to it.
* `reach_finite`, `total_finite`: Lemma 7(a) for the two predicates.
* `reach_two`: the row `2` is in `ext(reach)({1})`, by the recursive clause; the extension is
  not empty.
-/
import StreamLog.Standing13
import StreamLog.RegressionWF13
import StreamLog.RegressionTP

namespace StreamLog

namespace RExt

open Fx FxT

def setInt : Ty := .set int

def reachSig : List (IO × Ty) := [(.inp, setInt), (.out, int)]
def edgeSig : List (IO × Ty) := [(.out, int), (.out, int)]

def psig (q : Sym) : Option (List (IO × Ty)) :=
  if q = "edge" then some edgeSig
  else if q = "reach" then some reachSig
  else if q = "total" then some reachSig
  else none

def bsig (b : Sym) : Option Schema :=
  if b = "member" then some memberSchema
  else if b = "int::add" then some addSchema
  else none

def D : Decls :=
  { RWF.D with
    predSig := psig
    builtinSig := bsig
    gpuEligible := fun q => q = "edge" ∨ q = "reach" ∨ q = "total" }

def edge₁ : Goal := .unify (.var 0) (lit 1) (.unify (.var 1) (lit 2) .nil)
def edge₂ : Goal := .unify (.var 0) (lit 2) (.unify (.var 1) (lit 1) .nil)
def reach₁ : Goal := .call (.builtin "member") [.var 1, .var 0] .nil
def reach₂ : Goal := .ex 2 int (.call (.user (.plain "reach")) [.var 0, .var 2]
  (.call (.user (.plain "edge")) [.var 2, .var 1] .nil))
def total₁ : Goal := .ex 2 int (.agg .count (.var 2) [(3, int)] (.user (.plain "reach"))
  [.var 0, .var 3] (.call (.builtin "int::add") [.var 2, lit 1, .var 1] .nil))

def cls (q : Sym) : List (List Var × Goal) :=
  if q = "edge" then [([0, 1], edge₁), ([0, 1], edge₂)]
  else if q = "reach" then [([0, 1], reach₁), ([0, 1], reach₂)]
  else if q = "total" then [([0, 1], total₁)]
  else []

/-- `⟦member⟧` as a set of tuples of values (§1.8). -/
def gMemberInterp (tup : List Term) : Prop := memberInterp tup ∧ Term.varsL tup = []
def gMemberCompletions (vin : List Term) : List (List Term) :=
  if Term.varsL vin = [] then memberCompletions vin else []

/-- `count` (§3.4); the other aggregates are not used. -/
def agg : AggKind → List (List Term) → Option Term
  | .count, S => some (lit S.length)
  | _, _ => none

def W : Program where
  D := D
  predVariants := clauseVariants D cls
  procVariant := procVariants D
  lt := Term.Prec RWF.rank
  bulkExt := fun _ _ => False
  interp := fun b => if b = "member" then gMemberInterp
    else if b = "int::add" then addInterp else fun _ => False
  completions := fun b => if b = "member" then gMemberCompletions
    else if b = "int::add" then addCompletions else fun _ => []
  aggregate := agg

/-! ### The built-ins -/

theorem varsL_elem {v : Term} {vs : List Term} (h : Term.varsL [.setv vs] = []) (hv : v ∈ vs) :
    v.vars = [] := by
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro x hx
  have : x ∈ Term.varsL [.setv vs] :=
    Term.mem_varsL.2 ⟨_, List.mem_cons_self, by
      simp only [Term.vars]; exact Term.mem_varsL.2 ⟨v, hv, hx⟩⟩
  rw [h] at this
  cases this

/-- `P` with `member` as `RegressionDyn` has it, on all tuples of terms. -/
def rawMember (P : Program) : Program :=
  { P with
    interp := fun _ => memberInterp
    completions := fun _ => memberCompletions }

theorem gMember_ok {P : Program} {b : Sym} (hi : P.interp b = gMemberInterp)
    (hc : P.completions b = gMemberCompletions) : BuiltinOk P b memberSchema where
  nameFree := nameFree_of_plain (by decide)
  complete := by
    intro vin wout
    rw [hc]
    unfold gMemberCompletions
    constructor
    · intro h
      split at h
      · rename_i hg
        obtain ⟨v, vs, rfl, hv, rfl⟩ := memberCompletions_mem.1 h
        refine ⟨[v, .setv vs], by
          rw [hi]
          refine ⟨⟨v, vs, rfl, hv⟩, ?_⟩
          show v.vars ++ Term.varsL [.setv vs] = []
          rw [varsL_elem hg hv, hg]; rfl, rfl, rfl, rfl⟩
      · cases h
    · rintro ⟨tup, ht, _, hin, hout⟩
      rw [hi] at ht
      obtain ⟨⟨v, vs, rfl, hv⟩, hg⟩ := ht
      have hg' : Term.varsL [.setv vs] = [] := (List.append_eq_nil_iff.1 hg).2
      have hin' : vin = [.setv vs] := hin.symm
      subst hin'
      simp only [hg', ite_true]
      exact memberCompletions_mem.2 ⟨v, vs, rfl, hv, hout.symm⟩
  sorted := by
    intro vin hv
    rw [hc]
    unfold gMemberCompletions
    split
    · exact (member_ok (P := rawMember P) (b := b) rfl rfl).sorted vin
        (fun v hv' => Program.IsValue.of_lt (P := rawMember P) (P' := P) rfl (hv v hv'))
    · exact List.Pairwise.nil
  typed := by
    intro sig hsig Δ vin wout hv hw
    rw [hc] at hw
    unfold gMemberCompletions at hw
    split at hw
    · exact (member_ok (P := rawMember P) (b := b) rfl rfl).typed sig hsig Δ vin wout hv hw
    · cases hw

theorem bsig_some {b : Sym} {sch : Schema} (h : D.builtinSig b = some sch) :
    (b = "member" ∧ sch = memberSchema) ∨ (b = "int::add" ∧ sch = addSchema) := by
  have h' : bsig b = some sch := h
  unfold bsig at h'
  split at h'
  · rename_i e; exact .inl ⟨e, (Option.some.inj h').symm⟩
  · split at h'
    · rename_i e; exact .inr ⟨e, (Option.some.inj h').symm⟩
    · cases h'

theorem builtins : BuiltinsOk W := by
  intro b sch hb
  rcases bsig_some hb with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact gMember_ok rfl rfl
  · exact add_ok rfl rfl

theorem interp : W.InterpGround := by
  intro b tup h
  have h' : (if b = "member" then gMemberInterp
    else if b = "int::add" then addInterp else fun _ => False) tup := h
  split at h'
  · exact h'.2
  · split at h'
    · obtain ⟨m, n, rfl⟩ := h'; rfl
    · exact h'.elim

theorem aggregates : W.AggValues := by
  intro Δ k τs τ S v hr _ h
  have h' : agg k S = some v := h
  cases hr <;> simp only [agg, Option.some.injEq, reduceCtorEq] at h'
  subst h'
  exact ⟨fun z hz => by simp [lit, Term.vars] at hz, .const .int⟩

/-! ### The clauses -/

theorem psig_some {q : Sym} {sig : List (IO × Ty)} (h : D.predSig q = some sig) :
    (q = "edge" ∧ sig = edgeSig) ∨ (q = "reach" ∧ sig = reachSig) ∨
      (q = "total" ∧ sig = reachSig) := by
  have h' : psig q = some sig := h
  unfold psig at h'
  split at h'
  · rename_i e; exact .inl ⟨e, (Option.some.inj h').symm⟩
  · split at h'
    · rename_i e; exact .inr (.inl ⟨e, (Option.some.inj h').symm⟩)
    · split at h'
      · rename_i e; exact .inr (.inr ⟨e, (Option.some.inj h').symm⟩)
      · cases h'

theorem nodup₀₁ : ([0, 1] : List Var).Nodup := by decide

theorem predSig_plain {q : Sym} {sig : List (IO × Ty)} (h : D.predSig q = some sig) :
    HasPredSig D (.user (.plain q)) sig :=
  ⟨sig, h, instSubst_id, (Schema.inst_id sig).symm⟩

theorem edge_ok (a b : Int) :
    PureClauseOk D edgeSig [0, 1] (.unify (.var 0) (lit a) (.unify (.var 1) (lit b) .nil)) where
  arity := rfl
  linear := nodup₀₁
  typed := by
    refine .unify (τ := int) (.var (m := .u) rfl) (.const .int) ?_
    refine .unify (τ := int) (.var (m := .u) rfl) (.const .int) (.nil fun z hz => ?_)
    rcases hz with rfl | rfl | hz
    · rfl
    · rfl
    · exact hz.elim

theorem reach₁_ok : PureClauseOk D reachSig [0, 1] reach₁ where
  arity := rfl
  linear := nodup₀₁
  typed := by
    refine .call ⟨[(.out, int), (.inp, setInt)],
      ⟨memberSchema, rfl, member_instance.2 ⟨int, Ty.NameFree.base D .int, rfl⟩⟩,
      .cons (.var (m := .u) rfl) (fun e => by cases e)
        (.cons (.var (m := .g) rfl) (fun _ x hx => ?_) .nil), rfl⟩ (.nil fun z hz => ?_)
    · simp only [Term.vars, List.mem_singleton] at hx
      subst hx; rfl
    · rcases hz with rfl | hz
      · rfl
      · exact hz.elim

theorem reach₂_ok : PureClauseOk D reachSig [0, 1] reach₂ where
  arity := rfl
  linear := nodup₀₁
  typed := by
    refine .ex rfl (.call ⟨reachSig, predSig_plain rfl,
      .cons (.var (m := .g) rfl) (fun _ x hx => ?_)
        (.cons (.var (m := .u) rfl) (fun e => by cases e) .nil), rfl⟩
      (.call ⟨edgeSig, predSig_plain rfl, .cons (.var (m := .g) rfl) (fun e => by cases e)
        (.cons (.var (m := .u) rfl) (fun e => by cases e) .nil), rfl⟩ (.nil fun z hz => ?_)))
    · simp only [Term.vars, List.mem_singleton] at hx
      subst hx; rfl
    · rcases hz with (rfl | hz) | rfl
      · rfl
      · exact hz.elim
      · rfl

theorem total₁_ok : PureClauseOk D reachSig [0, 1] total₁ where
  arity := rfl
  linear := nodup₀₁
  typed := by
    refine .ex rfl (.agg (τ := int) (fun z hz => ?_) (by decide) ⟨reachSig, predSig_plain rfl,
      .cons (.var (m := .g) rfl) (fun _ x hx => ?_)
        (.cons (.var (m := .u) rfl) (fun e => by cases e) .nil), rfl⟩ (fun x hx hn => ?_)
      (fun z hz => ?_) .count (.var (m := .u) rfl)
      (.call ⟨addSchema, ⟨addSchema, rfl, Inst.id, instSubst_id, (Schema.inst_id _).symm⟩,
        .cons (.var (m := .g) rfl) (fun _ x hx => ?_) (.cons (.const .int) (fun _ x hx => ?_)
          (.cons (.var (m := .u) rfl) (fun e => by cases e) .nil)), rfl⟩ (.nil fun z hz => ?_)))
    · cases List.mem_singleton.1 hz; rfl
    · simp only [Term.vars, List.mem_singleton] at hx
      subst hx; rfl
    · have hx' : x ∈ ([0, 3] : List Var) := hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx'
      rcases hx' with rfl | rfl
      · rfl
      · exact absurd (List.mem_singleton_self _) hn
    · cases List.mem_singleton.1 hz; rfl
    · simp only [Term.vars, List.mem_singleton] at hx
      subst hx; rfl
    · simp [Term.vars, lit] at hx
    · rcases hz with (rfl | hz) | rfl
      · rfl
      · exact hz.elim
      · rfl

theorem clauses : W.ClausesOk cls where
  pred := fun q sig₀ hq c hc => by
    rcases psig_some hq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · have hc' : c ∈ [([0, 1], edge₁), ([0, 1], edge₂)] := hc
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hc'
      rcases hc' with rfl | rfl
      · exact edge_ok 1 2
      · exact edge_ok 2 1
    · have hc' : c ∈ [([0, 1], reach₁), ([0, 1], reach₂)] := hc
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hc'
      rcases hc' with rfl | rfl
      · exact reach₁_ok
      · exact reach₂_ok
    · have hc' : c ∈ [([0, 1], total₁)] := hc
      cases List.mem_singleton.1 hc'
      exact total₁_ok
  proc := fun q ys B h => by
    obtain ⟨rfl, rfl, rfl⟩ := RWF.procClause_some h
    refine ⟨[.val .inp int], rfl, ⟨rfl, List.nodup_cons.mpr ⟨List.not_mem_nil, List.nodup_nil⟩,
      trivial, ?_⟩⟩
    refine .newc (by decide) ?_
    refine .send (τ := int) (.chan rfl) ?_ (.var (m := .g) rfl) ?_ ?_
    · intro x hx; cases hx
    · intro x hx
      cases List.mem_singleton.mp hx
      rfl
    · exact .nil (fun x hx => hx.elim) (fun _ => rfl)

/-! ### Eligibility and levels -/

/-- The groups, in order: `edge`, `reach`, `total`. -/
def grp (q : Sym) : Nat := if q = "edge" then 0 else if q = "reach" then 1 else 2

/-- The levels: `total` aggregates over `reach`. -/
def lev (q : Sym) : Nat := if q = "total" then 1 else 0

theorem cls_mem {q : Sym} {c : List Var × Goal} (h : c ∈ cls q) :
    (q = "edge" ∧ (c = ([0, 1], edge₁) ∨ c = ([0, 1], edge₂))) ∨
    (q = "reach" ∧ (c = ([0, 1], reach₁) ∨ c = ([0, 1], reach₂))) ∨
    (q = "total" ∧ c = ([0, 1], total₁)) := by
  unfold cls at h
  split at h
  · rename_i e; exact .inl ⟨e, by simpa using h⟩
  · split at h
    · rename_i e; exact .inr (.inl ⟨e, by simpa using h⟩)
    · split at h
      · rename_i e; exact .inr (.inr ⟨e, by simpa using h⟩)
      · cases h

theorem strat : Stratified cls lev := by
  intro q c hc
  rcases cls_mem hc with ⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl⟩
  · trivial
  · trivial
  · trivial
  · exact ⟨by decide, by decide, trivial⟩
  · exact ⟨by show lev "reach" < lev "total"; decide, trivial⟩

theorem calls_mem {q q' : Sym} {c : List Var × Goal} (h : c ∈ cls q) (hq : c.2.Calls q') :
    (q = "reach" ∧ (q' = "reach" ∨ q' = "edge")) ∨ (q = "total" ∧ q' = "reach") := by
  rcases cls_mem h with ⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl⟩
  · exact hq.elim
  · exact hq.elim
  · exact hq.elim
  · rcases hq with rfl | rfl | hq
    · exact .inl ⟨rfl, .inl rfl⟩
    · exact .inl ⟨rfl, .inr rfl⟩
    · exact hq.elim
  · rcases hq with rfl | hq
    · exact .inr ⟨rfl, rfl⟩
    · exact hq.elim

/-- What is reachable from an eligible predicate is declared. -/
theorem reachable {root q : Sym} (hroot : D.gpuEligible root) (h : PReach cls root q) :
    q = "edge" ∨ q = "reach" ∨ q = "total" := by
  induction h with
  | refl => exact hroot
  | step _ hc hq _ =>
    rcases calls_mem hc hq with ⟨_, rfl | rfl⟩ | ⟨_, rfl⟩
    · exact .inr (.inl rfl)
    · exact .inl rfl
    · exact .inr (.inl rfl)

theorem closedSigs : (∀ e, e ∈ edgeSig → e.2.Closed) ∧ ∀ e, e ∈ reachSig → e.2.Closed := by
  constructor
  · intro e he
    simp only [edgeSig, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl <;> rfl
  · intro e he
    simp only [reachSig, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl <;> rfl

theorem flat {root : Sym} (hroot : D.gpuEligible root) : FlatFor D cls grp root where
  sig := fun q hq => by
    rcases reachable hroot hq with rfl | rfl | rfl
    · exact ⟨edgeSig, rfl, closedSigs.1⟩
    · exact ⟨reachSig, rfl, closedSigs.2⟩
    · exact ⟨reachSig, rfl, closedSigs.2⟩
  plain := fun q _ c hc => by
    rcases cls_mem hc with ⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl⟩
    · trivial
    · trivial
    · trivial
    · exact ⟨rfl, rfl, trivial⟩
    · trivial
  rank := fun q _ c hc q' hq' => by
    rcases calls_mem hc hq' with ⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl⟩ <;> decide
  groups := fun q hq => by
    rcases reachable hroot hq with rfl | rfl | rfl
    · exact .inl (fun c hc q' hq' => by
        rcases calls_mem hc hq' with ⟨e, _⟩ | ⟨e, _⟩ <;> exact absurd e (by decide))
    · refine .inr (fun q' sig hq' he hs c hc => ?_)
      rcases reachable hroot hq' with rfl | rfl | rfl
      · exact absurd he (by decide)
      · cases (hs : some reachSig = some sig)
        rcases cls_mem hc with ⟨e, _⟩ | ⟨_, rfl | rfl⟩ | ⟨e, _⟩
        · exact absurd e (by decide)
        · refine ⟨fun sch hsch => .inr fun u hu => ?_, trivial⟩
          cases (hsch : some memberSchema = some sch)
          exact ⟨0, by decide, List.mem_singleton.1 hu⟩
        · refine ⟨fun sig hs => ?_, fun sig hs => ?_, trivial⟩
          · cases (hs : some reachSig = some sig)
            exact ⟨fun u hu => ⟨0, by decide, List.mem_singleton.1 hu⟩,
              fun u hu => .inl ⟨2, List.mem_singleton.1 hu, by decide⟩⟩
          · cases (hs : some edgeSig = some sig)
            refine ⟨fun u hu => absurd hu List.not_mem_nil, fun u hu => .inl ?_⟩
            have hu' : u ∈ ([.var 2, .var 1] : List Term) := hu
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hu'
            rcases hu' with rfl | rfl
            · exact ⟨2, rfl, by decide⟩
            · exact ⟨1, rfl, by decide⟩
        · exact absurd e (by decide)
      · exact absurd he (by decide)
    · exact .inl (fun c hc q' hq' => by
        rcases calls_mem hc hq' with ⟨e, _⟩ | ⟨_, rfl⟩
        · exact absurd e (by decide)
        · decide)

/-! ### The standing hypotheses -/

/-- **The standing hypotheses of §4 hold** of a program with recursion over a relation
position, an aggregate and a computing built-in. -/
theorem standing : W.Standing13 cls lev where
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
  finite := ⟨["edge", "reach", "total"], fun q hq => by
    obtain ⟨c, hc⟩ := List.exists_mem_of_ne_nil _ hq
    rcases cls_mem hc with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> simp⟩
  clauses := clauses
  instances := RWF.wf.instances
  strat := strat
  flat := fun _ h => ⟨grp, flat h⟩
  preds := fun _ _ => Iff.rfl
  procs := fun _ _ _ => Iff.rfl
  order := orderOk_of_prec (rank := RWF.rank)
    ⟨RWF.rankOk.consts, RWF.rankOk.cons, RWF.rankOk.mixed⟩ (fun _ _ => Iff.rfl)
  builtins := builtins
  interp := interp
  aggregates := aggregates

/-- Theorems 1 to 3 apply to it. -/
theorem wf : (W.spec cls lev).WF13 cls := standing.wf

/-- **Lemma 7(a) for `reach`**: recursion over a relation argument. -/
theorem reach_finite (V : List Term) : ∃ l : List (List Term), ∀ ā,
    W.ExtOf cls lev "reach" ā → pick .inp [.inp, .out] ā = V → ā ∈ l :=
  extOf_finite clauses builtins strat standing.finite standing.flat (sig := reachSig) rfl
    (.inr (.inl rfl)) V

/-- **Lemma 7(a) for `total`**: values created outside recursion. -/
theorem total_finite (V : List Term) : ∃ l : List (List Term), ∀ ā,
    W.ExtOf cls lev "total" ā → pick .inp [.inp, .out] ā = V → ā ∈ l :=
  extOf_finite clauses builtins strat standing.finite standing.flat (sig := reachSig) rfl
    (.inr (.inr rfl)) V

/-! ### The extension is not empty -/

/-- The set `{1}`. -/
def one : Term := .setv [lit 1]

theorem vals (Δ : NCtx) (n : Int) : WVal W Δ int (lit n) :=
  ⟨fun z hz => by simp [lit, Term.vars] at hz, .const .int⟩

/-- The values of the two parameters of a clause head. -/
theorem par₂ {σ σ' : Subst} {u v : Term} (h₀ : σ'.app 0 = u.subst σ) (h₁ : σ'.app 1 = v.subst σ) :
    ∀ y, Subst.zip [0, 1] [u, v] y ≠ none →
      σ'.app y = ((Subst.zip [0, 1] [u, v]).app y).subst σ := by
  intro y hy
  have hm : y ∈ ([0, 1] : List Var) := Subst.zip_dom _ _ _ hy
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl
  · exact h₀
  · exact h₁

def σ₁ : Subst := (Subst.empty.upd 0 one).upd 1 (lit 1)
def σ₂ : Subst := (Subst.empty.upd 0 one).upd 1 (lit 2)
def σ₃ : Subst := (Subst.empty.upd 0 (lit 1)).upd 1 (lit 2)

/-- The derivation of `reach({1}, 2)`, whatever the negated calls and aggregates are. -/
theorem reach_two_derives (M : Interp) :
    ModelAt (W.withModel M) cls NCtx.empty ⟨"reach", Inst.id⟩ [one, lit 2] := by
  refine .call (c := ([0, 1], reach₂)) σ₂ (List.mem_cons_of_mem _ List.mem_cons_self) rfl
    (par₂ rfl rfl) ?_ .nil
  rw [Goal.tsubst_id]
  refine .ex (lit 1) (vals _ 1) ?_
  refine .call (c := ([0, 1], reach₁)) σ₁ List.mem_cons_self rfl (par₂ rfl rfl) ?_ ?_
  · rw [show (Ref.plain "reach").inst = Inst.id from rfl, Goal.tsubst_id]
    exact .builtin (sch := memberSchema) rfl
      ⟨[lit 1, one], ⟨⟨lit 1, [lit 1], rfl, List.mem_cons_self⟩, rfl⟩, rfl, rfl, rfl⟩ .nil
  · refine .call (c := ([0, 1], edge₁)) σ₃ List.mem_cons_self rfl (par₂ rfl rfl) ?_ .nil
    rw [show (Ref.plain "edge").inst = Inst.id from rfl, Goal.tsubst_id]
    exact .unify rfl (.unify rfl .nil)

/-- **`2 ∈ ext(reach)({1})`**, by the recursive clause from the row `edge(1, 2)`. -/
theorem reach_two : W.ExtOf cls lev "reach" [one, lit 2] := by
  refine ⟨.inr (.inl rfl), reachSig, rfl, rfl, ?_,
    (PerfectModel.fixpoint strat _ _).2 (reach_two_derives _)⟩
  intro e v hev hio
  simp only [reachSig, List.zip_cons_cons, List.zip_nil_right, List.mem_cons, Prod.mk.injEq,
    List.not_mem_nil, or_false] at hev
  rcases hev with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · refine ⟨fun z hz => by simp [one, lit, Term.vars, Term.varsL] at hz, .set ?_ ?_⟩
    · intro v hv
      cases List.mem_singleton.1 hv
      exact .const .int
    · exact Ty.NameFree.base D .int
  · cases hio

end RExt

end StreamLog
