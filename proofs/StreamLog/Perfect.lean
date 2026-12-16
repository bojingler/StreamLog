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

/-- An interpretation: which ground atoms `q(v̄)` hold, for a declared `q` at an instance
(`Ref`), as `ModelAt` reads them: a negated call or an aggregate is read at the instance of
its call. -/
abbrev Interp := Ref → List Term → Prop

/-! ### Negated calls and aggregates read in an interpretation -/

/-- `q(v̄)` holds in `M`: for a built-in, `v̄ ∈ ⟦b⟧`; for a declared predicate, `q(v̄) ∈ M`. -/
def Program.AtomIn (P : Program) (M : Interp) : PredSym → List Term → Prop
  | .builtin b, vs => P.interp b vs
  | .user r, vs => M r vs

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

theorem Goal.Strat.subst {ℓ : Sym → Nat} {L : Nat} :
    ∀ {G : Goal} (θ : Subst), G.Strat ℓ L → (G.subst θ).Strat ℓ L
  | .nil, _, _ => trivial
  | .unify _ _ G, θ, h => Goal.Strat.subst (G := G) θ h
  | .call (.builtin _) _ G, θ, h => Goal.Strat.subst (G := G) θ h
  | .call (.user _) _ G, θ, h => ⟨h.1, Goal.Strat.subst (G := G) θ h.2⟩
  | .ex x _ G, θ, h => Goal.Strat.subst (G := G) (θ.erase x) h
  | .neg _ _ G, θ, h => ⟨h.1, Goal.Strat.subst (G := G) θ h.2⟩
  | .agg _ _ _ _ _ G, θ, h => ⟨h.1, Goal.Strat.subst (G := G) θ h.2⟩

theorem Goal.Strat.ren {ℓ : Sym → Nat} {L : Nat} (ρ ν : Ren) :
    ∀ {G : Goal}, G.Strat ℓ L → (G.ren ρ ν).Strat ℓ L
  | .nil, _ => trivial
  | .unify _ _ G, h => Goal.Strat.ren ρ ν (G := G) h
  | .call (.builtin _) _ G, h => Goal.Strat.ren ρ ν (G := G) h
  | .call (.user _) _ G, h => ⟨h.1, Goal.Strat.ren ρ ν (G := G) h.2⟩
  | .ex _ _ G, h => Goal.Strat.ren ρ ν (G := G) h
  | .neg _ _ G, h => ⟨h.1, Goal.Strat.ren ρ ν (G := G) h.2⟩
  | .agg _ _ _ _ _ G, h => ⟨h.1, Goal.Strat.ren ρ ν (G := G) h.2⟩

theorem Goal.Strat.thread {ℓ : Sym → Nat} {L : Nat} :
    ∀ {A B : Goal}, A.Strat ℓ L → B.Strat ℓ L → (A ▹ₚ B).Strat ℓ L
  | .nil, _, _, hB => hB
  | .unify _ _ A, _, hA, hB => Goal.Strat.thread (A := A) hA hB
  | .call (.builtin _) _ A, _, hA, hB => Goal.Strat.thread (A := A) hA hB
  | .call (.user _) _ A, _, hA, hB => ⟨hA.1, Goal.Strat.thread (A := A) hA.2 hB⟩
  | .ex _ _ A, _, hA, hB => Goal.Strat.thread (A := A) hA hB
  | .neg _ _ A, _, hA, hB => ⟨hA.1, Goal.Strat.thread (A := A) hA.2 hB⟩
  | .agg _ _ _ _ _ A, _, hA, hB => ⟨hA.1, Goal.Strat.thread (A := A) hA.2 hB⟩

theorem Goal.Strat.eqs {ℓ : Sym → Nat} {L : Nat} {G : Goal} (h : G.Strat ℓ L) :
    ∀ ts ws : List Term, (Goal.eqs ts ws G).Strat ℓ L
  | _ :: ts, _ :: ws => Goal.Strat.eqs h ts ws
  | [], _ => h
  | _ :: _, [] => h

/-- **The search stays within the level of its query**: a child of a branch whose goal is
at level `L` is at level `L` (S-CALL takes variants of stratified clauses). -/
theorem HChild.strat {P : Program} {cls : Sym → List (List Var × Goal)} {ℓ : Sym → Nat}
    {L : Nat} (hv : P.VariantsOf cls) (hs : Stratified cls ℓ) {b b' : HBranch}
    (hc : HChild P b b') (hb : b.2.2.Strat ℓ L) : b'.2.2.Strat ℓ L := by
  cases hc with
  | unify => exact Goal.Strat.subst _ hb
  | ex => exact Goal.Strat.subst _ hb
  | call hpv _ hc =>
    obtain ⟨_, _, hcs⟩ := hv.pred _ _ hpv
    obtain ⟨c₀, hc₀, ρ, ν, rfl⟩ := hcs _ hc
    exact Goal.Strat.subst _ (Goal.Strat.thread
      ((((hs _ _ hc₀).ren ρ ν).tsubst _).mono hb.1) hb.2)
  | @builtin _ _ _ _ G => exact Goal.Strat.eqs (G := G) hb _ _
  | notNo => exact hb.2
  | notDiv => exact hb
  | aggVal => exact hb.2
  | aggDiv => exact hb

theorem Star.strat {P : Program} {cls : Sym → List (List Var × Goal)} {ℓ : Sym → Nat}
    {L : Nat} (hv : P.VariantsOf cls) (hs : Stratified cls ℓ) {b b' : HBranch}
    (h : Star (HChild P) b b') (hb : b.2.2.Strat ℓ L) : b'.2.2.Strat ℓ L := by
  induction h with
  | refl => exact hb
  | tail _ hc ih => exact HChild.strat hv hs hc ih

/-- Interpretations that agree below `L` agree on every atom a goal at level `L` negates or
aggregates. -/
theorem PredSym.Below.atomIn {P : Program} {ℓ : Sym → Nat} {L : Nat} {M M' : Interp}
    (hM : ∀ r : Ref, ℓ r.sym < L → ∀ vs, M r vs ↔ M' r vs) {q : PredSym} (h : q.Below ℓ L) :
    ∀ vs, P.AtomIn M q vs ↔ P.AtomIn M' q vs := by
  cases q with
  | builtin => exact fun _ => Iff.rfl
  | user r => exact hM r h

/-! ### Derivations at a level -/

variable {P : Program} {cls : Sym → List (List Var × Goal)}

/-- **A derivation at level `L` reads its interpretation below `L` only.** -/
theorem Derives.level {W : Ty → Term → Prop} {ℓ : Sym → Nat} (hs : Stratified cls ℓ) {L : Nat}
    {M M' : Interp} (hM : ∀ r : Ref, ℓ r.sym < L → ∀ vs, M r vs ↔ M' r vs) {σ : Subst} {G : Goal}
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
    have e := Program.negatesIn_congr (P := P) (hG.1.atomIn hM) (Term.substL σ ū)
    show P.negatesIn M' q (Term.substL σ ū) = .exhausted
    rw [← e]
    exact hn.2
  | @agg σ k d zs q ū G ha _ ih =>
    intro hG
    obtain ⟨hgr, S, hc, hv⟩ := ha
    refine .agg ⟨hgr, S, ?_, hv⟩ (ih hG.2)
    have e := Program.collectsIn_congr (P := P) (hG.1.atomIn hM)
      (canonAtom (zs.map Prod.fst) (Term.substL (σ.eraseL (zs.map Prod.fst)) ū)) zs.length
    show P.collectsIn M' q _ zs.length = .exhausted S
    rw [← e]
    exact hc

/-- `ModelAt` of two such programs at a predicate of level `ℓ p`. -/
theorem ModelAt.level {Δ : NCtx} {ℓ : Sym → Nat} (hs : Stratified cls ℓ) {M M' : Interp}
    {p : Ref} (hM : ∀ r : Ref, ℓ r.sym < ℓ p.sym → ∀ vs, M r vs ↔ M' r vs) {vs : List Term} :
    ModelAt (P.withModel M) cls Δ p vs ↔ ModelAt (P.withModel M') cls Δ p vs :=
  ⟨fun hd => Derives.level hs hM hd ⟨Nat.le_refl _, trivial⟩,
   fun hd => Derives.level hs (fun r hr vs => (hM r hr vs).symm) hd ⟨Nat.le_refl _, trivial⟩⟩

/-! ### The perfect model (§3.4) -/

/-- The atoms of the levels below `n`: `Perf 0` is empty (`M⁻¹` without the built-ins,
which `AtomIn` reads in `⟦b⟧`), and `Perf (n+1)` is the least model of the clauses with
negated calls and aggregates read in `Perf n`. At level `n` it holds the atoms of the
predicates of level below `n + 1` (`Perf.stable`). -/
noncomputable def Perf (P : Program) (cls : Sym → List (List Var × Goal)) (Δ : NCtx) :
    Nat → Interp
  | 0 => fun _ _ => False
  | n + 1 => ModelAt (P.withModel (Perf P cls Δ n)) cls Δ

/-- **The perfect model** `M_{Cls,Δ}` of a stratified program (§3.4): `q(v̄)`, at the
instance of `q`, is in it iff it is in the model of the level of `q`, whose negated calls and
aggregates are read in the levels below. -/
noncomputable def PerfectModel (P : Program) (cls : Sym → List (List Var × Goal)) (Δ : NCtx)
    (ℓ : Sym → Nat) : Interp :=
  fun q vs => Perf P cls Δ (ℓ q.sym + 1) q vs

/-- Once a level is built it does not change: from level `ℓ q + 1` on, the atoms of `q` are
those of the perfect model. -/
theorem Perf.stable {Δ : NCtx} {ℓ : Sym → Nat} (hs : Stratified cls ℓ) :
    ∀ n (q : Ref), ℓ q.sym < n → ∀ vs, Perf P cls Δ n q vs ↔ PerfectModel P cls Δ ℓ q vs := by
  intro n
  induction n using Nat.strongRecOn with
  | _ n ih =>
  intro q hq vs
  cases n with
  | zero => omega
  | succ m =>
    show ModelAt (P.withModel (Perf P cls Δ m)) cls Δ q vs ↔
      ModelAt (P.withModel (Perf P cls Δ (ℓ q.sym))) cls Δ q vs
    refine ModelAt.level hs (fun r hr ws => ?_)
    rw [ih m (by omega) r (by omega) ws, ih (ℓ q.sym) (by omega) r hr ws]

/-- **The perfect model is a fixpoint read in itself** (§3.4: "the two conditions may
equally be read in `M_{Cls,Δ}` itself"): `q(v̄)` is in it iff it is derived by ground clause
instances whose negated calls and aggregates hold in it. -/
theorem PerfectModel.fixpoint {Δ : NCtx} {ℓ : Sym → Nat} (hs : Stratified cls ℓ) (q : Ref)
    (vs : List Term) :
    PerfectModel P cls Δ ℓ q vs ↔ ModelAt (P.withModel (PerfectModel P cls Δ ℓ)) cls Δ q vs := by
  show ModelAt (P.withModel (Perf P cls Δ (ℓ q.sym))) cls Δ q vs ↔ _
  exact ModelAt.level hs (fun r hr ws => Perf.stable hs (ℓ q.sym) r hr ws)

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
    (hpos : ∀ q c, c ∈ cls q → c.2.Positive) (q : Ref) (vs : List Term) :
    PerfectModel P cls Δ ℓ q vs ↔ ModelAt P cls Δ q vs :=
  Derives.withModel_positive (G := .call (.user q) vs .nil) hpos trivial

/-! ### The outcomes and the model -/

/-- **The outcomes agree with `M`** where the rules read them: at a well-typed negated call
with ground arguments (p-not), an answer means the atom is in `M` and an exhausted traversal
means it is not; at a well-typed aggregate whose atom has no variable outside its tuple
(p-agg, at a node of the tree), an exhausted traversal lists exactly the tuples of `M`. An
infinite traversal says nothing: that is the divergent case. -/
structure Program.OutcomesAgree (P : Program) (Δ : NCtx) (M : Interp) : Prop where
  answer : ∀ {Γ Γ₁ : Ctx} {q : PredSym} {vs : List Term}, Query P.D Δ Γ q vs Γ₁ →
    Term.varsL vs = [] → P.negates q vs = .answer → P.AtomIn M q vs
  exhausted : ∀ {Γ Γ₁ : Ctx} {q : PredSym} {vs : List Term}, Query P.D Δ Γ q vs Γ₁ →
    Term.varsL vs = [] → P.negates q vs = .exhausted → ¬ P.AtomIn M q vs
  collects : ∀ {Γ Γ₁ : Ctx} {zs : List (Var × Ty)} {q : PredSym} {ū : List Term}
    {S : List (List Term)}, Query P.D Δ (Γ.extL zs) q ū Γ₁ → (zs.map Prod.fst).Nodup →
    (∀ z, z ∈ zs → Γ z.1 = none) → (∀ z, z ∈ zs → Γ₁.isG z.1 = true) →
    (∀ x, x ∈ Term.varsL ū → x ∈ zs.map Prod.fst) →
    P.collects q (canonAtom (zs.map Prod.fst) ū) zs.length = .exhausted S →
    ∀ w, w ∈ S ↔ P.TupleIn M q (canonAtom (zs.map Prod.fst) ū) zs.length w

/-- **The outcomes agree with `M` at the nodes of one tree**: the conditions of
`Program.OutcomesAgree`, asked only at the negated calls and aggregates of the branches
reachable from `root`. -/
structure Program.AgreeAt (P : Program) (Δ : NCtx) (M : Interp) (root : HBranch) : Prop where
  answer : ∀ {Γ Γ₁ : Ctx} {r : List Term} {h : List (Term × Ty)} {q : PredSym} {vs : List Term}
    {G : Goal}, Star (HChild P) root (r, h, .neg q vs G) → Query P.D Δ Γ q vs Γ₁ →
    Term.varsL vs = [] → P.negates q vs = .answer → P.AtomIn M q vs
  exhausted : ∀ {Γ Γ₁ : Ctx} {r : List Term} {h : List (Term × Ty)} {q : PredSym}
    {vs : List Term} {G : Goal}, Star (HChild P) root (r, h, .neg q vs G) →
    Query P.D Δ Γ q vs Γ₁ → Term.varsL vs = [] → P.negates q vs = .exhausted →
    ¬ P.AtomIn M q vs
  collects : ∀ {Γ Γ₁ : Ctx} {r : List Term} {h : List (Term × Ty)} {k : AggKind} {d : Term}
    {zs : List (Var × Ty)} {q : PredSym} {ū : List Term} {G : Goal} {S : List (List Term)},
    Star (HChild P) root (r, h, .agg k d zs q ū G) → Query P.D Δ (Γ.extL zs) q ū Γ₁ →
    (zs.map Prod.fst).Nodup → (∀ z, z ∈ zs → Γ z.1 = none) → (∀ z, z ∈ zs → Γ₁.isG z.1 = true) →
    (∀ x, x ∈ Term.varsL ū → x ∈ zs.map Prod.fst) →
    P.collects q (canonAtom (zs.map Prod.fst) ū) zs.length = .exhausted S →
    ∀ w, w ∈ S ↔ P.TupleIn M q (canonAtom (zs.map Prod.fst) ū) zs.length w

theorem Program.OutcomesAgree.at {P : Program} {Δ : NCtx} {M : Interp}
    (hA : P.OutcomesAgree Δ M) (root : HBranch) : P.AgreeAt Δ M root :=
  ⟨fun _ => hA.answer, fun _ => hA.exhausted, fun _ => hA.collects⟩

/-- **The outcomes agree with `M` below the level `L`**: the conditions of
`Program.OutcomesAgree` for built-ins and the predicates of a level below `L`. -/
structure Program.OutcomesAgreeBelow (P : Program) (Δ : NCtx) (M : Interp) (ℓ : Sym → Nat)
    (L : Nat) : Prop where
  answer : ∀ {Γ Γ₁ : Ctx} {q : PredSym} {vs : List Term}, q.Below ℓ L →
    Query P.D Δ Γ q vs Γ₁ → Term.varsL vs = [] → P.negates q vs = .answer → P.AtomIn M q vs
  exhausted : ∀ {Γ Γ₁ : Ctx} {q : PredSym} {vs : List Term}, q.Below ℓ L →
    Query P.D Δ Γ q vs Γ₁ → Term.varsL vs = [] → P.negates q vs = .exhausted →
    ¬ P.AtomIn M q vs
  collects : ∀ {Γ Γ₁ : Ctx} {zs : List (Var × Ty)} {q : PredSym} {ū : List Term}
    {S : List (List Term)}, q.Below ℓ L → Query P.D Δ (Γ.extL zs) q ū Γ₁ →
    (zs.map Prod.fst).Nodup → (∀ z, z ∈ zs → Γ z.1 = none) → (∀ z, z ∈ zs → Γ₁.isG z.1 = true) →
    (∀ x, x ∈ Term.varsL ū → x ∈ zs.map Prod.fst) →
    P.collects q (canonAtom (zs.map Prod.fst) ū) zs.length = .exhausted S →
    ∀ w, w ∈ S ↔ P.TupleIn M q (canonAtom (zs.map Prod.fst) ū) zs.length w

/-- Below every level, for each `L`, is the whole hypothesis. -/
theorem Program.OutcomesAgree.of_below {P : Program} {Δ : NCtx} {M : Interp} {ℓ : Sym → Nat}
    (h : ∀ L, P.OutcomesAgreeBelow Δ M ℓ L) : P.OutcomesAgree Δ M where
  answer := fun {_ _ q _} hq => match q with
    | .builtin _ => (h 0).answer trivial hq
    | .user r => (h (ℓ r.sym + 1)).answer (Nat.lt_succ_self _) hq
  exhausted := fun {_ _ q _} hq => match q with
    | .builtin _ => (h 0).exhausted trivial hq
    | .user r => (h (ℓ r.sym + 1)).exhausted (Nat.lt_succ_self _) hq
  collects := fun {_ _ _ q _ _} hq => match q with
    | .builtin _ => (h 0).collects trivial hq
    | .user r => (h (ℓ r.sym + 1)).collects (Nat.lt_succ_self _) hq

/-- **In the tree of a query at level `L`, the outcomes are read below `L` only**: the
hypothesis below `L` gives it at every node (the search stays at its level, `Star.strat`). -/
theorem Program.OutcomesAgreeBelow.at {P : Program} {cls : Sym → List (List Var × Goal)}
    {Δ : NCtx} {M : Interp} {ℓ : Sym → Nat} {L : Nat} (hA : P.OutcomesAgreeBelow Δ M ℓ L)
    (hv : P.VariantsOf cls) (hs : Stratified cls ℓ) {root : HBranch}
    (hr : root.2.2.Strat ℓ L) : P.AgreeAt Δ M root where
  answer := fun hst => hA.answer (Star.strat hv hs hst hr).1
  exhausted := fun hst => hA.exhausted (Star.strat hv hs hst hr).1
  collects := fun hst => hA.collects (Star.strat hv hs hst hr).1

/-- A goal of equations, `∃` and built-in calls only: the tree of a built-in query. -/
def Goal.Basic : Goal → Prop
  | .nil => True
  | .unify _ _ G => G.Basic
  | .ex _ _ G => G.Basic
  | .call (.builtin _) _ G => G.Basic
  | .call (.user _) _ _ => False
  | .neg _ _ _ => False
  | .agg _ _ _ _ _ _ => False

theorem Goal.Basic.subst : ∀ {G : Goal} (θ : Subst), G.Basic → (G.subst θ).Basic
  | .nil, _, _ => trivial
  | .unify _ _ G, θ, h => Goal.Basic.subst (G := G) θ h
  | .ex x _ G, θ, h => Goal.Basic.subst (G := G) (θ.erase x) h
  | .call (.builtin _) _ G, θ, h => Goal.Basic.subst (G := G) θ h
  | .call (.user _) _ _, _, h => h.elim
  | .neg _ _ _, _, h => h.elim
  | .agg _ _ _ _ _ _, _, h => h.elim

theorem Goal.Basic.eqs {G : Goal} (h : G.Basic) : ∀ ts ws : List Term, (Goal.eqs ts ws G).Basic
  | _ :: ts, _ :: ws => Goal.Basic.eqs h ts ws
  | [], _ => h
  | _ :: _, [] => h

theorem Star.basic {P : Program} {b b' : HBranch} (h : Star (HChild P) b b') (hb : b.2.2.Basic) :
    b'.2.2.Basic := by
  induction h with
  | refl => exact hb
  | tail _ hc ih =>
    cases hc with
    | unify => exact Goal.Basic.subst _ ih
    | ex => exact Goal.Basic.subst _ ih
    | call => exact ih.elim
    | @builtin _ _ _ _ G => exact Goal.Basic.eqs (G := G) ih _ _
    | notNo => exact ih.elim
    | notDiv => exact ih.elim
    | aggVal => exact ih.elim
    | aggDiv => exact ih.elim

/-- The tree of a query with a basic goal has no negated call and no aggregate, so the
outcomes agree with any interpretation at its nodes. -/
theorem Program.AgreeAt.of_basic {P : Program} {Δ : NCtx} {M : Interp} {root : HBranch}
    (hr : root.2.2.Basic) : P.AgreeAt Δ M root where
  answer := fun hst => (Star.basic hst hr).elim
  exhausted := fun hst => (Star.basic hst hr).elim
  collects := fun hst => (Star.basic hst hr).elim

/-- `agg(S)` is a function of the set `S` (§3.4): two lists with the same members have the
same aggregate. -/
def Program.AggSet (P : Program) : Prop :=
  ∀ k S S', (∀ w, w ∈ S ↔ w ∈ S') → P.aggregate k S = P.aggregate k S'

/-- **A divergent node** (§3.4): a negated call or an aggregate whose sub-search does not
end. -/
def Program.Divergent (P : Program) (b : HBranch) : Prop :=
  match b.2.2 with
  | .neg q ū _ => Term.varsL ū = [] ∧ P.negates q ū = .infinite
  | .agg _ _ zs q ū _ => (∀ x, x ∈ Term.varsL ū → x ∈ zs.map Prod.fst) ∧
      P.collects q (canonAtom (zs.map Prod.fst) ū) zs.length = .infinite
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
