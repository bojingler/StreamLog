/-
StreamLog v0.12, §1.6 *Stratification* and §3.4 *Negated calls and aggregates: the perfect
model*.

The search rules S-NOT and S-AGG read the outcome of a sub-search from the program
(`Program.negates`, `Program.collects`), and the derivations of `LeastModel.lean` read their
negated calls and aggregates there too. This module gives those goals their model-theoretic
meaning and states what it takes for the two readings to agree.

* `P.AtomIn M q v̄`: the ground atom `q(v̄)` holds in the interpretation `M` (for a built-in,
  in `⟦b⟧`). `P.TupleIn M q a n w̄`: the tuple `w̄` is in the set `S` of §3.4 for the atom `a`
  of an aggregate, its `n` tuple variables named by their positions (`canonAtom`).
* `P.withModel M`: the program whose negated calls and aggregates are decided in `M` (§3.4:
  `¬q(v̄)` holds iff `q(v̄) ∉ M`; an aggregate holds iff `S` is finite, `agg(S)` is defined
  and is the destination). A derivation of `P.withModel M` is a ground proof of §4.3 with
  the two items of v0.12 read in `M`, and all lemmas about `Derives` apply to it.
* `Stratified cls ℓ`: levels as in §1.6 (a call of level at most the clause's predicate's,
  a negated or aggregated one of a level below; built-ins below every level).
* `Perf P cls Δ n`: the atoms of the levels below `n`, built level by level: level `n` is the
  least model of the clauses with negated calls and aggregates read in the levels below.
  `PerfectModel P cls Δ ℓ q v̄` is `q(v̄) ∈ M_{Cls,Δ}`, read at the level of `q`. It is the
  perfect model of §3.4: the two conditions may equally be read in the model itself
  (`PerfectModel.fixpoint`), and for a program without negated calls and aggregates it is the
  least model of v0.11 (`PerfectModel.positive`).
* `P.OutcomesAgree Δ M`: the outcomes the program supplies agree with `M` wherever the rules
  read them, at well-typed negated calls and aggregates: a negated call whose traversal
  yields an answer is in `M`, one whose traversal is exhausted is not, and an exhausted
  aggregate lists exactly the tuples of `M`. An infinite traversal says nothing. This is
  the hypothesis under which Theorem 5 holds for the perfect model (`Theorem5Perfect.lean`);
  that the traversals of the levels below satisfy it is the round of §4.3 for the levels
  below, a step of its own.
* `P.AggSet`: `agg(S)` depends on the set `S` only, not on the order or repetition in which
  a traversal lists it.
* `P.Divergent b`: the branch `b` is a divergent node (§3.4): a negated call or an aggregate
  whose sub-search is infinite. Its one child is itself (`Program.Divergent.self`).

Readings. The atoms of `M` are untyped, as in `Model` since v0.11; so is the set `S` of an
aggregate, which ranges over tuples of terms where §3.4 takes values of the types `τ̄`. The
specification's levels are the least ones; any stratification will do here, and the
theorems hold for each.
-/
import StreamLog.Bulk

namespace StreamLog

/-- An interpretation: which ground atoms `q(v̄)` hold, for a declared `q`. Atoms carry no
instance, as in `Model`. -/
abbrev Interp := Sym → List Term → Prop

/-! ### Negated calls and aggregates read in an interpretation -/

/-- `q(v̄)` holds in `M`: for a built-in, `v̄ ∈ ⟦b⟧`; for a declared predicate, `q(v̄) ∈ M`. -/
def Program.AtomIn (P : Program) (M : Interp) : PredSym → List Term → Prop
  | .builtin b, vs => P.interp b vs
  | .user r, vs => M r.sym vs

theorem Program.atomIn_erase (P : Program) (M : Interp) (q : PredSym) (vs : List Term) :
    P.AtomIn M q.erase vs ↔ P.AtomIn M q vs := by
  cases q <;> exact Iff.rfl

/-- The atom `a` of an aggregate, its tuple variables named by their positions
(`canonAtom`), at the tuple `w̄`. -/
def aggInst (a w : List Term) : List Term :=
  Term.substL (Subst.zip (List.range w.length) w) a

/-- `w̄ ∈ S` (§3.4): a tuple of the `n` positions at which the atom holds in `M`. -/
def Program.TupleIn (P : Program) (M : Interp) (q : PredSym) (a : List Term) (n : Nat)
    (w : List Term) : Prop :=
  w.length = n ∧ P.AtomIn M q (aggInst a w)

open Classical in
/-- S-NOT decided in `M`: an answer iff the atom is in `M`, exhausted otherwise. -/
noncomputable def Program.negatesIn (P : Program) (M : Interp) (q : PredSym) (vs : List Term) :
    NegOutcome :=
  if P.AtomIn M q vs then .answer else .exhausted

open Classical in
/-- S-AGG decided in `M`: exhausted with a list of the set `S` if `S` is finite, infinite
otherwise. -/
noncomputable def Program.collectsIn (P : Program) (M : Interp) (q : PredSym) (a : List Term)
    (n : Nat) : AggOutcome :=
  if h : ∃ S : List (List Term), ∀ w, w ∈ S ↔ P.TupleIn M q a n w then
    .exhausted (Classical.choose h) else .infinite

/-- The program whose negated calls and aggregates are decided in `M`. -/
noncomputable def Program.withModel (P : Program) (M : Interp) : Program :=
  { P with negates := P.negatesIn M, collects := P.collectsIn M }

theorem Program.negatesIn_exhausted {P : Program} {M : Interp} {q : PredSym} {vs : List Term} :
    P.negatesIn M q vs = .exhausted ↔ ¬ P.AtomIn M q vs := by
  by_cases h : P.AtomIn M q vs
  · simp [Program.negatesIn, h]
  · simp [Program.negatesIn, h]

theorem Program.collectsIn_exhausted {P : Program} {M : Interp} {q : PredSym} {a : List Term}
    {n : Nat} {S : List (List Term)} (h : P.collectsIn M q a n = .exhausted S) :
    ∀ w, w ∈ S ↔ P.TupleIn M q a n w := by
  unfold Program.collectsIn at h
  split at h
  · rename_i hex
    cases h
    exact Classical.choose_spec hex
  · cases h

theorem Program.collectsIn_of {P : Program} {M : Interp} {q : PredSym} {a : List Term} {n : Nat}
    {S : List (List Term)} (hS : ∀ w, w ∈ S ↔ P.TupleIn M q a n w) :
    ∃ S', P.collectsIn M q a n = .exhausted S' ∧ ∀ w, w ∈ S' ↔ w ∈ S := by
  have hex : ∃ S : List (List Term), ∀ w, w ∈ S ↔ P.TupleIn M q a n w := ⟨S, hS⟩
  refine ⟨Classical.choose hex, ?_, fun w => (Classical.choose_spec hex w).trans (hS w).symm⟩
  unfold Program.collectsIn
  split
  · rfl
  · rename_i hn
    exact absurd hex hn

/-- Interpretations that agree on an atom's predicate decide its negated calls and its
aggregates alike. -/
theorem Program.negatesIn_congr {P : Program} {M M' : Interp} {q : PredSym}
    (h : ∀ vs, P.AtomIn M q vs ↔ P.AtomIn M' q vs) (vs : List Term) :
    P.negatesIn M q vs = P.negatesIn M' q vs := by
  by_cases hm : P.AtomIn M q vs
  · simp [Program.negatesIn, hm, (h vs).1 hm]
  · have hm' : ¬ P.AtomIn M' q vs := fun h' => hm ((h vs).2 h')
    simp [Program.negatesIn, hm, hm']

theorem Program.collectsIn_congr {P : Program} {M M' : Interp} {q : PredSym}
    (h : ∀ vs, P.AtomIn M q vs ↔ P.AtomIn M' q vs) (a : List Term) (n : Nat) :
    P.collectsIn M q a n = P.collectsIn M' q a n := by
  have hf : P.TupleIn M q a n = P.TupleIn M' q a n :=
    funext fun w => propext (and_congr_right fun _ => h _)
  unfold Program.collectsIn
  rw [hf]

/-! ### Stratification (§1.6) -/

/-- `q` is a built-in or a predicate of a level below `L`. -/
def PredSym.Below (ℓ : Sym → Nat) (L : Nat) : PredSym → Prop
  | .builtin _ => True
  | .user r => ℓ r.sym < L

/-- The goal calls predicates of level at most `L` and negates or aggregates only built-ins
and predicates of a level below `L`. -/
def Goal.Strat (ℓ : Sym → Nat) (L : Nat) : Goal → Prop
  | .nil => True
  | .unify _ _ G => G.Strat ℓ L
  | .call (.builtin _) _ G => G.Strat ℓ L
  | .call (.user r) _ G => ℓ r.sym ≤ L ∧ G.Strat ℓ L
  | .ex _ _ G => G.Strat ℓ L
  | .neg q _ G => q.Below ℓ L ∧ G.Strat ℓ L
  | .agg _ _ _ q _ G => q.Below ℓ L ∧ G.Strat ℓ L

/-- **Stratification (§1.6)** with the levels `ℓ`: each clause of `q` is at the level of
`q`. Tables have row clauses without calls; built-ins have none. -/
def Stratified (cls : Sym → List (List Var × Goal)) (ℓ : Sym → Nat) : Prop :=
  ∀ q c, c ∈ cls q → c.2.Strat ℓ (ℓ q)

theorem PredSym.Below.erase {ℓ : Sym → Nat} {L : Nat} {q : PredSym} (h : q.Below ℓ L) :
    q.erase.Below ℓ L := by
  cases q <;> exact h

theorem PredSym.Below.tsubst {ℓ : Sym → Nat} {L : Nat} (s : Inst) {q : PredSym}
    (h : q.Below ℓ L) : (q.tsubst s).Below ℓ L := by
  cases q <;> exact h

theorem PredSym.Below.mono {ℓ : Sym → Nat} {L L' : Nat} {q : PredSym} (h : q.Below ℓ L)
    (hL : L ≤ L') : q.Below ℓ L' := by
  cases q with
  | builtin => trivial
  | user r => exact Nat.lt_of_lt_of_le h hL

theorem Goal.Strat.tsubst {ℓ : Sym → Nat} {L : Nat} (s : Inst) :
    ∀ {G : Goal}, G.Strat ℓ L → (G.tsubst s).Strat ℓ L
  | .nil, _ => trivial
  | .unify _ _ G, h => Goal.Strat.tsubst s (G := G) h
  | .call (.builtin _) _ G, h => Goal.Strat.tsubst s (G := G) h
  | .call (.user _) _ G, h => ⟨h.1, Goal.Strat.tsubst s (G := G) h.2⟩
  | .ex _ _ G, h => Goal.Strat.tsubst s (G := G) h
  | .neg _ _ G, h => ⟨h.1.tsubst s, Goal.Strat.tsubst s (G := G) h.2⟩
  | .agg _ _ _ _ _ G, h => ⟨h.1.tsubst s, Goal.Strat.tsubst s (G := G) h.2⟩

theorem Goal.Strat.mono {ℓ : Sym → Nat} {L L' : Nat} (hL : L ≤ L') :
    ∀ {G : Goal}, G.Strat ℓ L → G.Strat ℓ L'
  | .nil, _ => trivial
  | .unify _ _ G, h => Goal.Strat.mono hL (G := G) h
  | .call (.builtin _) _ G, h => Goal.Strat.mono hL (G := G) h
  | .call (.user _) _ G, h => ⟨Nat.le_trans h.1 hL, Goal.Strat.mono hL (G := G) h.2⟩
  | .ex _ _ G, h => Goal.Strat.mono hL (G := G) h
  | .neg _ _ G, h => ⟨h.1.mono hL, Goal.Strat.mono hL (G := G) h.2⟩
  | .agg _ _ _ _ _ G, h => ⟨h.1.mono hL, Goal.Strat.mono hL (G := G) h.2⟩

/-- Interpretations that agree below `L` agree on every atom a goal at level `L` negates or
aggregates. -/
theorem PredSym.Below.atomIn {P : Program} {ℓ : Sym → Nat} {L : Nat} {M M' : Interp}
    (hM : ∀ r, ℓ r < L → ∀ vs, M r vs ↔ M' r vs) {q : PredSym} (h : q.Below ℓ L) :
    ∀ vs, P.AtomIn M q vs ↔ P.AtomIn M' q vs := by
  cases q with
  | builtin => exact fun _ => Iff.rfl
  | user r => exact hM r.sym h

/-! ### Derivations at a level -/

variable {P : Program} {cls : Sym → List (List Var × Goal)}

/-- **A derivation at level `L` reads its interpretation below `L` only.** -/
theorem Derives.level {W : Ty → Term → Prop} {ℓ : Sym → Nat} (hs : Stratified cls ℓ) {L : Nat}
    {M M' : Interp} (hM : ∀ r, ℓ r < L → ∀ vs, M r vs ↔ M' r vs) {σ : Subst} {G : Goal}
    (h : Derives (P.withModel M) cls W σ G) : G.Strat ℓ L →
    Derives (P.withModel M') cls W σ G := by
  induction h with
  | nil => intro _; exact .nil
  | unify he _ ih => intro hG; exact .unify he (ih hG)
  | ex v hv _ ih => intro hG; exact .ex v hv (ih hG)
  | builtin hb hc _ ih => intro hG; exact .builtin hb hc (ih hG)
  | call σ' hc hlen hpar _ _ ihb ihg =>
    intro hG
    exact .call σ' hc hlen hpar (ihb (((hs _ _ hc).tsubst _).mono hG.1)) (ihg hG.2)
  | @neg σ q ū G hn _ ih =>
    intro hG
    refine .neg ⟨hn.1, ?_⟩ (ih hG.2)
    have e := Program.negatesIn_congr (P := P) (hG.1.erase.atomIn hM) (Term.substL σ ū)
    show P.negatesIn M' q.erase (Term.substL σ ū) = .exhausted
    rw [← e]
    exact hn.2
  | @agg σ k d zs q ū G ha _ ih =>
    intro hG
    obtain ⟨hgr, S, hc, hv⟩ := ha
    refine .agg ⟨hgr, S, ?_, hv⟩ (ih hG.2)
    have e := Program.collectsIn_congr (P := P) (hG.1.erase.atomIn hM)
      (canonAtom (zs.map Prod.fst) (Term.substL (σ.eraseL (zs.map Prod.fst)) ū)) zs.length
    show P.collectsIn M' q.erase _ zs.length = .exhausted S
    rw [← e]
    exact hc

/-- `Model` of two such programs at a predicate of level `ℓ q`. -/
theorem Model.level {Δ : NCtx} {ℓ : Sym → Nat} (hs : Stratified cls ℓ) {M M' : Interp}
    {q : Sym} (hM : ∀ r, ℓ r < ℓ q → ∀ vs, M r vs ↔ M' r vs) {vs : List Term} :
    Model (P.withModel M) cls Δ q vs ↔ Model (P.withModel M') cls Δ q vs := by
  constructor
  · rintro ⟨s, hsI, hd⟩
    exact ⟨s, hsI, Derives.level hs hM hd ⟨Nat.le_refl _, trivial⟩⟩
  · rintro ⟨s, hsI, hd⟩
    exact ⟨s, hsI, Derives.level hs (fun r hr vs => (hM r hr vs).symm) hd ⟨Nat.le_refl _, trivial⟩⟩

/-! ### The perfect model (§3.4) -/

/-- The atoms of the levels below `n`: `Perf 0` is empty (`M⁻¹` without the built-ins,
which `AtomIn` reads in `⟦b⟧`), and `Perf (n+1)` is the least model of the clauses with
negated calls and aggregates read in `Perf n`. At level `n` it holds the atoms of the
predicates of level below `n + 1` (`Perf.stable`). -/
noncomputable def Perf (P : Program) (cls : Sym → List (List Var × Goal)) (Δ : NCtx) :
    Nat → Interp
  | 0 => fun _ _ => False
  | n + 1 => Model (P.withModel (Perf P cls Δ n)) cls Δ

/-- **The perfect model** `M_{Cls,Δ}` of a stratified program (§3.4): `q(v̄)` is in it iff
it is in the model of the level of `q`, whose negated calls and aggregates are read in the
levels below. -/
noncomputable def PerfectModel (P : Program) (cls : Sym → List (List Var × Goal)) (Δ : NCtx)
    (ℓ : Sym → Nat) : Interp :=
  fun q vs => Perf P cls Δ (ℓ q + 1) q vs

/-- Once a level is built it does not change: from level `ℓ q + 1` on, the atoms of `q` are
those of the perfect model. -/
theorem Perf.stable {Δ : NCtx} {ℓ : Sym → Nat} (hs : Stratified cls ℓ) :
    ∀ n q, ℓ q < n → ∀ vs, Perf P cls Δ n q vs ↔ PerfectModel P cls Δ ℓ q vs := by
  intro n
  induction n using Nat.strongRecOn with
  | _ n ih =>
  intro q hq vs
  cases n with
  | zero => omega
  | succ m =>
    show Model (P.withModel (Perf P cls Δ m)) cls Δ q vs ↔
      Model (P.withModel (Perf P cls Δ (ℓ q))) cls Δ q vs
    refine Model.level hs (fun r hr ws => ?_)
    rw [ih m (by omega) r (by omega) ws, ih (ℓ q) (by omega) r hr ws]

/-- **The perfect model is a fixpoint read in itself** (§3.4: "the two conditions may
equally be read in `M_{Cls,Δ}` itself"): `q(v̄)` is in it iff it is derived by ground clause
instances whose negated calls and aggregates hold in it. -/
theorem PerfectModel.fixpoint {Δ : NCtx} {ℓ : Sym → Nat} (hs : Stratified cls ℓ) (q : Sym)
    (vs : List Term) :
    PerfectModel P cls Δ ℓ q vs ↔ Model (P.withModel (PerfectModel P cls Δ ℓ)) cls Δ q vs := by
  show Model (P.withModel (Perf P cls Δ (ℓ q))) cls Δ q vs ↔ _
  exact Model.level hs (fun r hr ws => Perf.stable hs (ℓ q) r hr ws)

/-- On positive goals the interpretation is never read. -/
theorem Derives.withModel_positive {W : Ty → Term → Prop} {M : Interp}
    (hpos : ∀ q c, c ∈ cls q → c.2.Positive) {σ : Subst} {G : Goal} :
    G.Positive → (Derives (P.withModel M) cls W σ G ↔ Derives P cls W σ G) := by
  intro hG
  constructor
  · intro h
    induction h with
    | nil => exact .nil
    | unify he _ ih => exact .unify he (ih hG)
    | ex v hv _ ih => exact .ex v hv (ih hG)
    | builtin hb hc _ ih => exact .builtin hb hc (ih hG)
    | call σ' hc hlen hpar _ _ ihb ihg =>
      exact .call σ' hc hlen hpar (ihb (Goal.positive_tsubst _ _ (hpos _ _ hc))) (ihg hG)
    | neg => exact hG.elim
    | agg => exact hG.elim
  · intro h
    induction h with
    | nil => exact .nil
    | unify he _ ih => exact .unify he (ih hG)
    | ex v hv _ ih => exact .ex v hv (ih hG)
    | builtin hb hc _ ih => exact .builtin hb hc (ih hG)
    | call σ' hc hlen hpar _ _ ihb ihg =>
      exact .call σ' hc hlen hpar (ihb (Goal.positive_tsubst _ _ (hpos _ _ hc))) (ihg hG)
    | neg => exact hG.elim
    | agg => exact hG.elim

/-- **Without negated calls and aggregates the perfect model is the least model** of v0.11
(§3.4: every predicate has level 0, and `M⁰` is the least model), for any levels. -/
theorem PerfectModel.positive {Δ : NCtx} {ℓ : Sym → Nat}
    (hpos : ∀ q c, c ∈ cls q → c.2.Positive) (q : Sym) (vs : List Term) :
    PerfectModel P cls Δ ℓ q vs ↔ Model P cls Δ q vs := by
  show Model (P.withModel (Perf P cls Δ (ℓ q))) cls Δ q vs ↔ _
  constructor
  · rintro ⟨s, hsI, hd⟩
    exact ⟨s, hsI, (Derives.withModel_positive (G := .call (.user ⟨q, s⟩) vs .nil) hpos trivial).1 hd⟩
  · rintro ⟨s, hsI, hd⟩
    exact ⟨s, hsI, (Derives.withModel_positive (G := .call (.user ⟨q, s⟩) vs .nil) hpos trivial).2 hd⟩

/-! ### The outcomes and the model -/

/-- **The outcomes agree with `M`** where the rules read them: at a well-typed negated call
with ground arguments (p-not), an answer means the atom is in `M` and an exhausted traversal
means it is not; at a well-typed aggregate whose atom has no variable outside its tuple
(p-agg, at a node of the tree), an exhausted traversal lists exactly the tuples of `M`. An
infinite traversal says nothing: that is the divergent case. -/
structure Program.OutcomesAgree (P : Program) (Δ : NCtx) (M : Interp) : Prop where
  answer : ∀ {Γ Γ₁ : Ctx} {q : PredSym} {vs : List Term}, Query P.D Δ Γ q vs Γ₁ →
    Term.varsL vs = [] → P.negates q.erase vs = .answer → P.AtomIn M q vs
  exhausted : ∀ {Γ Γ₁ : Ctx} {q : PredSym} {vs : List Term}, Query P.D Δ Γ q vs Γ₁ →
    Term.varsL vs = [] → P.negates q.erase vs = .exhausted → ¬ P.AtomIn M q vs
  collects : ∀ {Γ Γ₁ : Ctx} {zs : List (Var × Ty)} {q : PredSym} {ū : List Term}
    {S : List (List Term)}, Query P.D Δ (Γ.extL zs) q ū Γ₁ → (zs.map Prod.fst).Nodup →
    (∀ x, x ∈ Term.varsL ū → x ∈ zs.map Prod.fst) →
    P.collects q.erase (canonAtom (zs.map Prod.fst) ū) zs.length = .exhausted S →
    ∀ w, w ∈ S ↔ P.TupleIn M q (canonAtom (zs.map Prod.fst) ū) zs.length w

/-- `agg(S)` is a function of the set `S` (§3.4): two lists with the same members have the
same aggregate. -/
def Program.AggSet (P : Program) : Prop :=
  ∀ k S S', (∀ w, w ∈ S ↔ w ∈ S') → P.aggregate k S = P.aggregate k S'

/-- **A divergent node** (§3.4): a negated call or an aggregate whose sub-search does not
end. -/
def Program.Divergent (P : Program) (b : HBranch) : Prop :=
  match b.2.2 with
  | .neg q ū _ => Term.varsL ū = [] ∧ P.negates q.erase ū = .infinite
  | .agg _ _ zs q ū _ => (∀ x, x ∈ Term.varsL ū → x ∈ zs.map Prod.fst) ∧
      P.collects q.erase (canonAtom (zs.map Prod.fst) ū) zs.length = .infinite
  | _ => False

/-- The one child of a divergent node carries its label (§3.4), so an infinite path hangs
below it. -/
theorem Program.Divergent.self {b : HBranch} (h : P.Divergent b) : HChild P b b := by
  obtain ⟨r, hh, G⟩ := b
  cases G with
  | neg q ū G => exact HChild.notDiv h.1 h.2
  | agg k d zs q ū G => exact HChild.aggDiv h.1 h.2
  | nil => exact h.elim
  | unify => exact h.elim
  | call => exact h.elim
  | ex => exact h.elim

end StreamLog
