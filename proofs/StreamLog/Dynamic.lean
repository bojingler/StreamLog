/-
StreamLog v0.10.1, §3: operational semantics. Definitions only.

Representation, and what it fixes (see `README.md` for the full list):

* Syntax is raw and named (`Syntax.lean`); α-conversion and the renaming of a
  task's free variables are **not** quotiented. A rule that creates a variable
  or a name is formalized for the representative the specification writes:
  R-EXISTS and S-EXISTS rename the binder to a variable that does not occur in
  the task (the branch); R-NEWC and R-NEWF take the binder's own name when it
  is fresh. "Fresh" for a name means: not allocated, and not a `ν`-binder of
  another task (the convention that bound names are kept apart, which the
  specification gets from α-conversion).
* A *fresh variant* of a clause is supplied by the program
  (`Program.predVariants`, `Program.procVariant`); the rules add the freshness
  conditions of §1.7. A variant is taken at the instance recorded at the call
  (`Ref`, `Syntax.lean`): its written types are those of the clause with that
  instance put for the type parameters (§3.4, §1.9). No rule reads a type.
* `mgu` is a relation (`IsMgu`): any idempotent most general unifier whose
  variables are among those of the two sides. No representative is fixed.
* The internal tuple constructor `tup` is not used: the first component of a
  branch is the list of the query's arguments, and unification is stated for
  lists of terms.
* `ext(p)` of §3.6 and the canonical order `≺` are parameters of the program.
* So is the table of built-ins (§1.8): schemas in `Decls.builtinSig`,
  interpretations `⟦b⟧` in `Program.interp`, and the completions as a list
  (`Program.completions`), which S-BUILTIN enumerates. The conditions
  (B1)–(B4) are hypotheses (`BuiltinsOk`, part of `Program.Ok`).
-/
import StreamLog.Typing

namespace StreamLog

/-! ### Reflexive-transitive closure -/

inductive Star {α : Type} (R : α → α → Prop) (a : α) : α → Prop where
  | refl : Star R a a
  | tail {b c : α} : Star R a b → R b c → Star R a c

theorem Star.single {α : Type} {R : α → α → Prop} {a b : α} (h : R a b) : Star R a b :=
  .tail .refl h

theorem Star.trans {α : Type} {R : α → α → Prop} {a b c : α} (h₁ : Star R a b)
    (h₂ : Star R b c) : Star R a c := by
  induction h₂ with
  | refl => exact h₁
  | tail _ hbc ih => exact .tail ih hbc

/-! ### All variables of a goal and of a process

`vars` lists every variable that occurs, bound occurrences and binders
included: "fresh for the task" (§3.1) means outside this list. -/

def Goal.vars : Goal → List Var
  | .nil => []
  | .unify t₁ t₂ G => t₁.vars ++ t₂.vars ++ G.vars
  | .call _ ū G => Term.varsL ū ++ G.vars
  | .ex x _ G => x :: G.vars
  | .neg _ ū G => Term.varsL ū ++ G.vars
  | .agg _ d zs _ ū G => d.vars ++ zs.map Prod.fst ++ Term.varsL ū ++ G.vars

def Actual.vars : Actual → List Var
  | .tm t => t.vars
  | .cap _ => []

def Actual.varsL : List Actual → List Var
  | [] => []
  | e :: es => e.vars ++ Actual.varsL es

def Action.vars : Action → List Var
  | .send k t => k.vars ++ t.vars
  | .recv k x => x :: k.vars
  | .unify t₁ t₂ => t₁.vars ++ t₂.vars
  | .bind _ t => t.vars
  | .wait k x => x :: k.vars
  | .call _ es => Actual.varsL es
  | .spawn _ es => Actual.varsL es
  | .once _ ū => Term.varsL ū
  | .all _ d t _ ū => d.vars ++ t.vars ++ Term.varsL ū
  | .sendc k t _ => k.vars ++ t.vars
  | .group _ _ es => Actual.varsL es

/-- The variables of a process, binders included: value variables, and the promise
variables that a v0.13 receive binds (not those in capability positions). -/
def Proc.vars : Proc → List Var
  | .nil => []
  | .act a P => a.vars ++ P.vars
  | .ite _ ū P Q => Term.varsL ū ++ P.vars ++ Q.vars
  | .par P Q => P.vars ++ Q.vars
  | .newc _ _ _ P => P.vars
  | .newf _ _ P => P.vars
  | .ex x _ P => x :: P.vars
  | .recvc k x ys P => (x :: (ys ++ k.vars)) ++ P.vars
  | .on k x ys P Q => (x :: (ys ++ k.vars)) ++ P.vars ++ Q.vars
  | .newce _ _ _ _ _ P => P.vars

/-- The actions of v0.12: all but the send with capabilities and `group` of v0.13. -/
def Action.V12 : Action → Prop
  | .sendc _ _ _ => False
  | .group _ _ _ => False
  | _ => True

/-- The processes of v0.12: no construct of v0.13 anywhere (no send with capabilities,
receive with promises, `on`, `group`, or `ν` with ends). The step relations of this file
are those of v0.12 and have rules for this fragment only. -/
def Proc.V12 : Proc → Prop
  | .nil => True
  | .act a P => a.V12 ∧ P.V12
  | .ite _ _ P Q => P.V12 ∧ Q.V12
  | .par P Q => P.V12 ∧ Q.V12
  | .newc _ _ _ P => P.V12
  | .newf _ _ P => P.V12
  | .ex _ _ P => P.V12
  | .recvc _ _ _ _ => False
  | .on _ _ _ _ _ => False
  | .newce _ _ _ _ _ _ => False

/-! ### §3.1 States and tasks -/

/-- Task identities. -/
abbrev Ident := Nat

/-- Errors `e ::= fail | poisoned(e)`, and those of v0.13 (§3.1): `closed` (the end of a
stream, a send to nobody), `dropped` (a capability in a queue that nobody can read) and
`aborted` (a member of a failed group). The rules of this file raise only the first two. -/
inductive Err where
  | fail
  | poisoned (e : Err)
  | closed
  | dropped
  | aborted
  deriving Repr

/-- An entry of the future store: `None | Some(v) | Err(e)`. -/
inductive FutVal where
  | unbound
  | val (v : Term)
  | err (e : Err)

/-- `Φ : φ ⇀ None | Some(v) | Err(e)`. -/
abbrev FStore := Name → Option FutVal
/-- `M : c ⇀ (Queue[Value] × κ)`. -/
abbrev MBoxes := Name → Option (List Term × Nat)

/-- A branch `⟨r, G⟩`: the current instance of the query's argument tuple and
the remaining goal. -/
abbrev Branch := List Term × Goal
/-- A search stack `Ξ`. -/
abbrev Stack := List Branch

inductive Status where
  | run
  | srch (Ξ : Stack) (A : List Term)
  | waitf (φ : Name)
  | waitc (c : Name)
  | blk (c : Name)

structure Task where
  proc : Proc
  st : Status

/-- `T`: a finite map from identities to tasks, so identities are pairwise
distinct by construction. -/
abbrev Tasks := Ident → Option Task

/-- `S = ⟨Φ, M, T⟩`. Finiteness of the three maps is part of `Δ ⊢ S` (§4.1). -/
structure State where
  Φ : FStore
  M : MBoxes
  T : Tasks

/-- Update of a partial map on `Nat` at one point. -/
def setAt {α : Type} (f : Nat → Option α) (n : Nat) (o : Option α) : Nat → Option α :=
  fun k => if k = n then o else f k

theorem setAt_same {α : Type} (f : Nat → Option α) (n : Nat) (o : Option α) :
    setAt f n o n = o := by
  simp [setAt]

theorem setAt_other {α : Type} (f : Nat → Option α) {n k : Nat} (o : Option α) (h : k ≠ n) :
    setAt f n o k = f k := by
  simp [setAt, h]

/-! ### §3.2 Labels -/

inductive Label where
  | tau
  | out (c : Name) (v : Term)
  | inp (c : Name) (v : Term)
  | err (e : Err)
  | ok
  | dead

/-! ### Programs, as the rules see them -/

/-- How the reference traversal of a ground query ends (§3.4, S-NOT): it yields an
answer, or it is exhausted without one, or it is infinite and yields none. -/
inductive NegOutcome where
  | answer
  | exhausted
  | infinite
  deriving DecidableEq, Repr

/-- How the reference traversal of the atom of an aggregate ends (§3.4, S-AGG): exhausted,
with the tuples `z̄η` of its answers in the order yielded (a tuple yielded twice is listed
twice), or infinite. -/
inductive AggOutcome where
  | exhausted (S : List (List Term))
  | infinite
  deriving Repr

/-- `⟨D, Cls, Tab, P₀⟩` as far as the transition rules consult it.

* `predVariants p cs`: `cs` is a list of variants of the clauses of the `pred`
  or `table` symbol `p.sym` at the instance `p.inst`, in textual order (for a
  table: its induced row clauses in the order `≺` of the rows). A variant is
  `(ȳ, G)` for `p(ȳ) :- G`.
* `procVariant q ȳ B`: `q(ȳ) :- B` is a variant of the clause of `q.sym` at the
  instance `q.inst`.
* `lt v w`: `v ≺ w` in the canonical order of §1.2 (on name-free values; its
  properties are not assumed, no proved statement uses them).
* `bulkExt p ā`: `ā ∈ ext(p)` (§3.6).
* `interp b t̄`: `t̄ ∈ ⟦b⟧`, the interpretation of the built-in `b` (§1.8), a
  set of tuples of values with the arguments in the order of the schema.
* `completions b v̄`: the completions `C_b(v̄)` of `b` at the input values
  `v̄`, as a list `w̄₁, …, w̄ₖ` (B2: finitely many, given by a function of
  `v̄`). That it lists exactly `C_b(v̄)`, in ascending order `≺`, is part of
  `BuiltinOk` (`ConfigTyping.lean`). -/
structure Program where
  D : Decls
  predVariants : Ref → List (List Var × Goal) → Prop
  procVariant : Ref → List Var → Proc → Prop
  lt : Term → Term → Prop
  bulkExt : Sym → List Term → Prop
  interp : Sym → List Term → Prop
  completions : Sym → List Term → List (List Term)
  /-- How the reference traversal of the ground query `q(v̄)` ends, for S-NOT (v0.12). A
  parameter, as the completions of the built-ins are: S-NOT and S-AGG decide by traversals
  of the levels below (§3.4, *the rules are well-defined, level by level*), and a hypothesis
  says that these are those traversals. The rules read it at `q` with its instance, the
  query whose traversal §3.4 names; that it does not depend on the instance, as the
  traversal does not (Lemma 10(d), `trav_erase`), is part of `VariantsUniform`. -/
  negates : PredSym → List Term → NegOutcome := fun _ _ => .exhausted
  /-- How the reference traversal of the atom `p(ū)` of an aggregate with a tuple of `k`
  variables ends, for S-AGG (v0.12); a parameter like `negates`. The rule reads it at the
  atom with the tuple variables named by their positions (`canonAtom`), since the outcome
  does not depend on their names. -/
  collects : PredSym → List Term → Nat → AggOutcome := fun _ _ _ => .exhausted []
  /-- `agg(S)` of §3.4 on the tuples listed, `none` where it is undefined. A parameter like
  the interpretations of the built-ins; the conditions of §3.4 on it are hypotheses. -/
  aggregate : AggKind → List (List Term) → Option Term := fun _ _ => none

/-- The list `vs` is strictly ascending in the canonical order `≺` of §1.2,
i.e. it is the representation of a set value. -/
def Program.canonical (P : Program) (vs : List Term) : Prop := vs.Pairwise P.lt

/-- A value in the sense of §1.3: a ground term in which every set value is
listed in canonical order. (A term `.setv vs` of the development may list its
elements in any order, see `Syntax.lean`; typing does not ask for the order.) -/
inductive Program.IsValue (P : Program) : Term → Prop where
  | const {a : Const} : P.IsValue (.const a)
  | name {n : Name} : P.IsValue (.name n)
  | con {g : Sym} {args : List Term} :
      (∀ t, t ∈ args → P.IsValue t) → P.IsValue (.con g args)
  | setv {vs : List Term} :
      P.canonical vs → (∀ t, t ∈ vs → P.IsValue t) → P.IsValue (.setv vs)

/-- `w̄ ∈ C_b(v̄)` (§1.8): the tuple with `v̄` at the `+` positions of the
schema `sch` of `b` and `w̄` at its `−` positions is in `⟦b⟧`. -/
def Program.Completes (P : Program) (b : Sym) (sch : Schema) (vin wout : List Term) : Prop :=
  ∃ tup, P.interp b tup ∧ tup.length = sch.length ∧
    pick .inp sch.modes tup = vin ∧ pick .out sch.modes tup = wout

/-! ### Most general unifiers -/

/-- The two lists have a common instance. -/
def Unifiable (ts us : List Term) : Prop :=
  ∃ σ : Subst, Term.substL σ ts = Term.substL σ us

/-- `θ = mgu(t̄, ū)` in the sense of the convention before Lemma 1: an
idempotent most general unifier whose variables are among those of the two
sides. `mg` is the usual characterization of idempotent mgus: every unifier
`σ` satisfies `θσ = σ` (taking `σ = θ` gives idempotence, and `σ = θσ` shows
`θ` more general than `σ`). -/
structure IsMgu (θ : Subst) (ts us : List Term) : Prop where
  unif : Term.substL θ ts = Term.substL θ us
  mg : ∀ σ : Subst, Term.substL σ ts = Term.substL σ us →
    ∀ x, (θ.app x).subst σ = σ.app x
  dom : ∀ x, θ x ≠ none → x ∈ Term.varsL ts ∨ x ∈ Term.varsL us
  rng : ∀ x t, θ x = some t → ∀ z, z ∈ t.vars →
    (z ∈ Term.varsL ts ∨ z ∈ Term.varsL us) ∧ θ z = none

/-- `[ȳ ↦ ū]` for a pure clause head. -/
def Subst.zip : List Var → List Term → Subst
  | y :: ys, u :: ū => (Subst.zip ys ū).upd y u
  | _, _ => Subst.empty

/-- The positions `0, …, k-1` of a tuple of `k` variables, as variables. -/
def tuplePositions (xs : List Var) : List Term := (List.range xs.length).map Term.var

/-- The atom `p(ū)` of an aggregate with its tuple variables `xs` named by their positions in
the tuple (`xs[i] ↦ i`). The traversal of the atom does not depend on the names of the
tuple variables, and S-AGG reads its outcome at this form. -/
def canonAtom (xs : List Var) (ū : List Term) : List Term :=
  Term.substL (Subst.zip xs (tuplePositions xs)) ū

/-! ### §3.4 Pure search -/

/-- A negated call `¬q(ū)` holds under `σ` relative to the outcomes of the levels below:
`q(ūσ)` is a ground query whose traversal is exhausted without an answer (§3.4, S-NOT). -/
def Program.NegHolds (P : Program) (σ : Subst) (q : PredSym) (ū : List Term) : Prop :=
  Term.varsL (Term.substL σ ū) = [] ∧ P.negates q (Term.substL σ ū) = .exhausted

/-- An aggregate `(d = k{z̄ | p(ū)})` holds under `σ` relative to the outcomes of the levels
below: its group, the variables of the atom outside the tuple, is ground under `σ`, the
traversal of the atom with the group under `σ` is exhausted with the tuples `S`, and
`agg(S)` is the destination under `σ` (§3.4, S-AGG). -/
def Program.AggHolds (P : Program) (σ : Subst) (k : AggKind) (d : Term) (zs : List (Var × Ty))
    (p : PredSym) (ū : List Term) : Prop :=
  (∀ x, x ∈ Term.varsL ū → x ∉ zs.map Prod.fst → (σ.app x).vars = []) ∧ ∃ S, P.collects p (canonAtom (zs.map Prod.fst) (Term.substL (σ.eraseL (zs.map Prod.fst)) ū))
      zs.length = .exhausted S ∧ P.aggregate k S = some (d.subst σ)

/-- `(t̄ = w̄) . G`, which abbreviates `(t₁ = w₁) . … . (tₘ = wₘ) . G`, and is
`G` itself when `m = 0` (S-BUILTIN). -/
def Goal.eqs : List Term → List Term → Goal → Goal
  | t :: ts, w :: ws, G => .unify t w (Goal.eqs ts ws G)
  | _, _, G => G

/-- The search relation `Ξ ⇝ Ξ'`. No rule applies to an answer `⟨r, 0⟩` at
the top of the stack, so the side condition "head of `Ξ` is not an answer" of
D-STEP and R-SEARCH holds by construction. -/
inductive SStep (P : Program) : Stack → Stack → Prop where
  /-- (S-UNIFY) -/
  | unify {r : List Term} {t₁ t₂ : Term} {G : Goal} {Ξ : Stack} {η : Subst} :
      IsMgu η [t₁] [t₂] →
      SStep P ((r, .unify t₁ t₂ G) :: Ξ) ((Term.substL η r, G.subst η) :: Ξ)
  /-- (S-FAIL) -/
  | fail {r : List Term} {t₁ t₂ : Term} {G : Goal} {Ξ : Stack} :
      ¬ Unifiable [t₁] [t₂] → SStep P ((r, .unify t₁ t₂ G) :: Ξ) Ξ
  /-- (S-EXISTS): `x'` does not occur in the branch. -/
  | ex {r : List Term} {x : Var} {τ : Ty} {G : Goal} {Ξ : Stack} {x' : Var} :
      x' ∉ Term.varsL r → x' ≠ x → x' ∉ G.vars →
      SStep P ((r, .ex x τ G) :: Ξ) ((r, G.subst (Subst.single x (.var x'))) :: Ξ)
  /-- (S-CALL): the variants are apart from the branch (§1.7). -/
  | call {r : List Term} {p : Ref} {ū : List Term} {G : Goal} {Ξ : Stack}
      {cs : List (List Var × Goal)} :
      P.predVariants p cs →
      (∀ c, c ∈ cs → ∀ z, z ∈ c.1 ++ c.2.vars →
        z ∉ Term.varsL r ++ Term.varsL ū ++ G.vars) →
      SStep P ((r, .call (.user p) ū G) :: Ξ)
        (cs.map (fun c => (r, (c.2 ▹ₚ G).subst (Subst.zip c.1 ū))) ++ Ξ)
  /-- (S-BUILTIN): `b` is a built-in with schema `sch`; the inputs
  `v̄ = in(ū)` are values; the completions `C_b(v̄) = {w̄₁, …, w̄ₖ}`,
  `w̄₁ ≺ … ≺ w̄ₖ`, are the list `P.completions b v̄`; the branch is replaced by
  one branch per completion, with the equations `out(ū) = w̄ⱼ` in front. -/
  | builtin {r : List Term} {b : Sym} {ū : List Term} {G : Goal} {Ξ : Stack} {sch : Schema} :
      P.D.builtinSig b = some sch →
      Term.varsL (pick .inp sch.modes ū) = [] →
      SStep P ((r, .call (.builtin b) ū G) :: Ξ)
        ((P.completions b (pick .inp sch.modes ū)).map
          (fun wout => (r, Goal.eqs (pick .out sch.modes ū) wout G)) ++ Ξ)
  /-- (S-NOT), first case: `ū` are values and the traversal of `q(ū)` yields an answer. -/
  | notYes {r : List Term} {q : PredSym} {ū : List Term} {G : Goal} {Ξ : Stack} :
      Term.varsL ū = [] → P.negates q ū = .answer → SStep P ((r, .neg q ū G) :: Ξ) Ξ
  /-- (S-NOT), second case: it is exhausted and has yielded none. -/
  | notNo {r : List Term} {q : PredSym} {ū : List Term} {G : Goal} {Ξ : Stack} :
      Term.varsL ū = [] → P.negates q ū = .exhausted →
      SStep P ((r, .neg q ū G) :: Ξ) ((r, G) :: Ξ)
  /-- (S-NOT), third case: it is infinite and yields none; the stack steps to itself. -/
  | notDiv {r : List Term} {q : PredSym} {ū : List Term} {G : Goal} {Ξ : Stack} :
      Term.varsL ū = [] → P.negates q ū = .infinite →
      SStep P ((r, .neg q ū G) :: Ξ) ((r, .neg q ū G) :: Ξ)
  /-- (S-AGG), first case: the only variables of `ū` are `z̄`, the traversal of `p(ū)` is
  exhausted with the tuples `S`, and `agg(S) = v`, a value (§3.4; `aggregate` is a
  parameter, so that its result has no variable is a premise here). -/
  | aggVal {r : List Term} {k : AggKind} {d : Term} {zs : List (Var × Ty)} {p : PredSym}
      {ū : List Term} {G : Goal} {Ξ : Stack} {S : List (List Term)} {v : Term} :
      (∀ x, x ∈ Term.varsL ū → x ∈ zs.map Prod.fst) →
      P.collects p (canonAtom (zs.map Prod.fst) ū) zs.length = .exhausted S →
      P.aggregate k S = some v → v.vars = [] →
      SStep P ((r, .agg k d zs p ū G) :: Ξ) ((r, .unify d v G) :: Ξ)
  /-- (S-AGG), second case: it is exhausted and `agg(S)` is undefined. -/
  | aggNone {r : List Term} {k : AggKind} {d : Term} {zs : List (Var × Ty)} {p : PredSym}
      {ū : List Term} {G : Goal} {Ξ : Stack} {S : List (List Term)} :
      (∀ x, x ∈ Term.varsL ū → x ∈ zs.map Prod.fst) →
      P.collects p (canonAtom (zs.map Prod.fst) ū) zs.length = .exhausted S → P.aggregate k S = none →
      SStep P ((r, .agg k d zs p ū G) :: Ξ) Ξ
  /-- (S-AGG), third case: it is infinite; the stack steps to itself. -/
  | aggDiv {r : List Term} {k : AggKind} {d : Term} {zs : List (Var × Ty)} {p : PredSym}
      {ū : List Term} {G : Goal} {Ξ : Stack} :
      (∀ x, x ∈ Term.varsL ū → x ∈ zs.map Prod.fst) →
      P.collects p (canonAtom (zs.map Prod.fst) ū) zs.length = .infinite →
      SStep P ((r, .agg k d zs p ū G) :: Ξ) ((r, .agg k d zs p ū G) :: Ξ)

/-- The root branch `⟨tup(ū), p(ū) . 0⟩` of the search for `p(ū)`. -/
def rootBranch (p : PredSym) (ū : List Term) : Branch := (ū, .call p ū .nil)

/-- An iterator configuration `(Ξ, Y)`. -/
abbrev IterCfg := Stack × List Subst

/-- The reference traversal `↦` for the query with arguments `ū`.
`η_r = mgu(tup(ū), r)`; at an answer `r` is ground, so the mgu convention
already restricts `η_r` to `vars(ū)`. -/
inductive DStep (P : Program) (ū : List Term) : IterCfg → IterCfg → Prop where
  /-- (D-STEP) -/
  | step {Ξ Ξ' : Stack} {Y : List Subst} : SStep P Ξ Ξ' → DStep P ū (Ξ, Y) (Ξ', Y)
  /-- (D-YIELD) -/
  | yield {r : List Term} {Ξ : Stack} {Y : List Subst} {η : Subst} :
      IsMgu η ū r → DStep P ū ((r, .nil) :: Ξ, Y) (Ξ, Y ++ [η])

/-- `D₀ ↦* (Ξ, Y)`: the configuration is reached by the traversal of `p(ū)`. -/
def Trav (P : Program) (p : PredSym) (ū : List Term) (c : IterCfg) : Prop :=
  Star (DStep P ū) ([rootBranch p ū], []) c

/-- A search move (Lemma 5(d)): an S-rule step, or the removal of an answer
at the top of the stack. -/
inductive Move (P : Program) : Stack → Stack → Prop where
  | step {Ξ Ξ' : Stack} : SStep P Ξ Ξ' → Move P Ξ Ξ'
  | pop {r : List Term} {Ξ : Stack} : Move P ((r, .nil) :: Ξ) Ξ

/-- The children of a node of the search tree: the branches that `⇝` puts in
its place, in that order. -/
def Child (P : Program) (b : Branch) (i : Nat) (b' : Branch) : Prop :=
  ∃ Ξ' : Stack, SStep P [b] Ξ' ∧ Ξ'[i]? = some b'

/-- The nodes of the search tree `𝒯(p(ū))`, identified by their paths from the
root (the finite sequence of child indices). -/
inductive Node (P : Program) (b₀ : Branch) : List Nat → Branch → Prop where
  | root : Node P b₀ [] b₀
  | child {π : List Nat} {b : Branch} {i : Nat} {b' : Branch} :
      Node P b₀ π b → Child P b i b' → Node P b₀ (π ++ [i]) b'

/-! ### Branches with history (Lemma 5(e))

`⟨r ; h ; G⟩`. The history has one entry per introduction on the path: the
variables of the query, then the fresh variable of every S-EXISTS step. Each
entry is kept with the declared type of its variable. -/

abbrev HBranch := List Term × List (Term × Ty) × Goal

def substH (η : Subst) (h : List (Term × Ty)) : List (Term × Ty) :=
  h.map (fun e => (e.1.subst η, e.2))

/-- One step along a path of the search tree, with history. The fresh
variables are chosen outside the history as well. -/
inductive HChild (P : Program) : HBranch → HBranch → Prop where
  | unify {r : List Term} {h : List (Term × Ty)} {t₁ t₂ : Term} {G : Goal} {η : Subst} :
      IsMgu η [t₁] [t₂] →
      HChild P (r, h, .unify t₁ t₂ G) (Term.substL η r, substH η h, G.subst η)
  | ex {r : List Term} {h : List (Term × Ty)} {x : Var} {τ : Ty} {G : Goal} {x' : Var} :
      x' ∉ Term.varsL r → x' ∉ Term.varsL (h.map Prod.fst) → x' ≠ x → x' ∉ G.vars →
      HChild P (r, h, .ex x τ G) (r, h ++ [(.var x', τ)], G.subst (Subst.single x (.var x')))
  | call {r : List Term} {h : List (Term × Ty)} {p : Ref} {ū : List Term} {G : Goal}
      {cs : List (List Var × Goal)} {c : List Var × Goal} :
      P.predVariants p cs →
      (∀ c, c ∈ cs → ∀ z, z ∈ c.1 ++ c.2.vars →
        z ∉ Term.varsL r ++ Term.varsL (h.map Prod.fst) ++ Term.varsL ū ++ G.vars) →
      c ∈ cs →
      HChild P (r, h, .call (.user p) ū G) (r, h, (c.2 ▹ₚ G).subst (Subst.zip c.1 ū))
  | builtin {r : List Term} {h : List (Term × Ty)} {b : Sym} {ū : List Term} {G : Goal}
      {sch : Schema} {wout : List Term} :
      P.D.builtinSig b = some sch →
      Term.varsL (pick .inp sch.modes ū) = [] →
      wout ∈ P.completions b (pick .inp sch.modes ū) →
      HChild P (r, h, .call (.builtin b) ū G) (r, h, Goal.eqs (pick .out sch.modes ū) wout G)
  /-- (S-NOT), exhausted without an answer: the one child. -/
  | notNo {r : List Term} {h : List (Term × Ty)} {q : PredSym} {ū : List Term} {G : Goal} :
      Term.varsL ū = [] → P.negates q ū = .exhausted → HChild P (r, h, .neg q ū G) (r, h, G)
  /-- (S-NOT), infinite: a divergent node, whose one child carries its label. -/
  | notDiv {r : List Term} {h : List (Term × Ty)} {q : PredSym} {ū : List Term} {G : Goal} :
      Term.varsL ū = [] → P.negates q ū = .infinite →
      HChild P (r, h, .neg q ū G) (r, h, .neg q ū G)
  /-- (S-AGG), exhausted with a value: the one child. -/
  | aggVal {r : List Term} {h : List (Term × Ty)} {k : AggKind} {d : Term} {zs : List (Var × Ty)}
      {p : PredSym} {ū : List Term} {G : Goal} {S : List (List Term)} {v : Term} :
      (∀ x, x ∈ Term.varsL ū → x ∈ zs.map Prod.fst) →
      P.collects p (canonAtom (zs.map Prod.fst) ū) zs.length = .exhausted S →
      P.aggregate k S = some v → v.vars = [] →
      HChild P (r, h, .agg k d zs p ū G) (r, h, .unify d v G)
  /-- (S-AGG), infinite: a divergent node. -/
  | aggDiv {r : List Term} {h : List (Term × Ty)} {k : AggKind} {d : Term} {zs : List (Var × Ty)}
      {p : PredSym} {ū : List Term} {G : Goal} :
      (∀ x, x ∈ Term.varsL ū → x ∈ zs.map Prod.fst) →
      P.collects p (canonAtom (zs.map Prod.fst) ū) zs.length = .infinite →
      HChild P (r, h, .agg k d zs p ū G) (r, h, .agg k d zs p ū G)

/-! ### §3.5, §3.6 Query forms -/

/-- The query forms `H` of §3.5 with their query and, for `all`, the template.
`tabled all` and `@gpu all` are not among them: they have no search state. -/
inductive QForm : Proc → PredSym → List Term → Option Term → Prop where
  | once {p : PredSym} {ū : List Term} {Q : Proc} : QForm (.act (.once p ū) Q) p ū none
  | ite {p : PredSym} {ū : List Term} {Q₁ Q₂ : Proc} : QForm (.ite p ū Q₁ Q₂) p ū none
  | all {d t : Term} {p : PredSym} {ū : List Term} {Q : Proc} :
      QForm (.act (.all .dfs d t p ū) Q) p ū (some t)

/-- `s` is the set value of the set `X` of values: its elements, in canonical
order and without repetition. -/
def SetOf (P : Program) (X : Term → Prop) (s : Term) : Prop :=
  ∃ ws : List Term, s = .setv ws ∧ P.canonical ws ∧ ∀ v, v ∈ ws ↔ X v

/-- `{ tη | ā ∈ ext(p), η = mgu(ū, ā) exists }` (R-GPU-ALL, R-TAB-ALL). -/
def BulkAns (P : Program) (t : Term) (p : Sym) (ū : List Term) (v : Term) : Prop :=
  ∃ (ā : List Term) (η : Subst), P.bulkExt p ā ∧ IsMgu η ū ā ∧ v = t.subst η

/-! ### §3.3, §3.5, §3.6 Transitions of one task -/

/-- `c` is not allocated: `c ∉ dom Φ ∪ dom M ∪ Ext`. -/
def Unalloc (P : Program) (Φ : FStore) (M : MBoxes) (c : Name) : Prop :=
  Φ c = none ∧ M c = none ∧ P.D.ext c = none

/-- The rules that rewrite one task, `⟨P, s⟩ → ⟨P', s'⟩`, with their effect on
`Φ` and `M`. `others c` says that `c` is a `ν`-binder of another task. -/
inductive LStep (P : Program) (others : Name → Prop) :
    FStore → MBoxes → Task → Label → FStore → MBoxes → Task → Prop where
  /-- (R-NEWC) -/
  | newc {Φ : FStore} {M : MBoxes} {c : Name} {τ : Ty} {κ : Nat} {Q : Proc} :
      Unalloc P Φ M c → ¬ others c →
      LStep P others Φ M ⟨.newc c τ κ Q, .run⟩ .tau Φ (setAt M c (some ([], κ))) ⟨Q, .run⟩
  /-- (R-NEWF) -/
  | newf {Φ : FStore} {M : MBoxes} {φ : Name} {τ : Ty} {Q : Proc} :
      Unalloc P Φ M φ → ¬ others φ →
      LStep P others Φ M ⟨.newf φ τ Q, .run⟩ .tau (setAt Φ φ (some .unbound)) M ⟨Q, .run⟩
  /-- (R-EXISTS): `x'` does not occur in the task. -/
  | ex {Φ : FStore} {M : MBoxes} {x : Var} {τ : Ty} {Q : Proc} {x' : Var} :
      x' ≠ x → x' ∉ Q.vars →
      LStep P others Φ M ⟨.ex x τ Q, .run⟩ .tau Φ M
        ⟨Q.subst (Subst.single x (.var x')), .run⟩
  /-- (R-UNIFY) -/
  | unify {Φ : FStore} {M : MBoxes} {t₁ t₂ : Term} {Q : Proc} {θ : Subst} :
      IsMgu θ [t₁] [t₂] →
      LStep P others Φ M ⟨.act (.unify t₁ t₂) Q, .run⟩ .tau Φ M ⟨Q.subst θ, .run⟩
  /-- (R-SEND) -/
  | send {Φ : FStore} {M : MBoxes} {c : Name} {t : Term} {Q : Proc} {q : List Term}
      {κ : Nat} :
      M c = some (q, κ) → q.length < κ → t.vars = [] →
      LStep P others Φ M ⟨.act (.send (.name c) t) Q, .run⟩ .tau Φ
        (setAt M c (some (q ++ [t], κ))) ⟨Q, .run⟩
  /-- (R-SEND-BLK) -/
  | sendBlk {Φ : FStore} {M : MBoxes} {c : Name} {t : Term} {Q : Proc} {q : List Term}
      {κ : Nat} :
      M c = some (q, κ) → q.length = κ →
      LStep P others Φ M ⟨.act (.send (.name c) t) Q, .run⟩ .tau Φ M
        ⟨.act (.send (.name c) t) Q, .blk c⟩
  /-- (R-OUT) -/
  | out {Φ : FStore} {M : MBoxes} {c : Name} {t : Term} {Q : Proc} :
      P.D.ext c ≠ none → t.vars = [] →
      LStep P others Φ M ⟨.act (.send (.name c) t) Q, .run⟩ (.out c t) Φ M ⟨Q, .run⟩
  /-- (R-RECV) -/
  | recv {Φ : FStore} {M : MBoxes} {c : Name} {x : Var} {Q : Proc} {v : Term}
      {q : List Term} {κ : Nat} :
      M c = some (v :: q, κ) →
      LStep P others Φ M ⟨.act (.recv (.name c) x) Q, .run⟩ .tau Φ
        (setAt M c (some (q, κ))) ⟨Q.subst (Subst.single x v), .run⟩
  /-- (R-RECV-EMPTY) -/
  | recvEmpty {Φ : FStore} {M : MBoxes} {c : Name} {x : Var} {Q : Proc} {κ : Nat} :
      M c = some ([], κ) →
      LStep P others Φ M ⟨.act (.recv (.name c) x) Q, .run⟩ .tau Φ M
        ⟨.act (.recv (.name c) x) Q, .waitc c⟩
  /-- (R-IN): the value is typed in the empty world. -/
  | inp {Φ : FStore} {M : MBoxes} {c : Name} {x : Var} {Q : Proc} {v : Term} {τ : Ty} :
      P.D.ext c = some (.ch τ) → HasTy P.D NCtx.empty Ctx.empty v τ →
      LStep P others Φ M ⟨.act (.recv (.name c) x) Q, .run⟩ (.inp c v) Φ M
        ⟨Q.subst (Subst.single x v), .run⟩
  /-- (R-BIND) -/
  | bind {Φ : FStore} {M : MBoxes} {φ : Name} {t : Term} {Q : Proc} :
      Φ φ = some .unbound → t.vars = [] →
      LStep P others Φ M ⟨.act (.bind (.fut φ) t) Q, .run⟩ .tau
        (setAt Φ φ (some (.val t))) M ⟨Q, .run⟩
  /-- (R-WAIT-READY) -/
  | waitReady {Φ : FStore} {M : MBoxes} {φ : Name} {x : Var} {Q : Proc} {v : Term} :
      Φ φ = some (.val v) →
      LStep P others Φ M ⟨.act (.wait (.name φ) x) Q, .run⟩ .tau Φ M
        ⟨Q.subst (Subst.single x v), .run⟩
  /-- (R-WAIT-SUSP) -/
  | waitSusp {Φ : FStore} {M : MBoxes} {φ : Name} {x : Var} {Q : Proc} :
      Φ φ = some .unbound →
      LStep P others Φ M ⟨.act (.wait (.name φ) x) Q, .run⟩ .tau Φ M
        ⟨.act (.wait (.name φ) x) Q, .waitf φ⟩
  /-- (R-WAKE), future -/
  | wakeF {Φ : FStore} {M : MBoxes} {Q : Proc} {φ : Name} {f : FutVal} :
      Φ φ = some f → f ≠ .unbound →
      LStep P others Φ M ⟨Q, .waitf φ⟩ .tau Φ M ⟨Q, .run⟩
  /-- (R-WAKE), receive -/
  | wakeC {Φ : FStore} {M : MBoxes} {Q : Proc} {c : Name} {q : List Term} {κ : Nat} :
      M c = some (q, κ) → q ≠ [] →
      LStep P others Φ M ⟨Q, .waitc c⟩ .tau Φ M ⟨Q, .run⟩
  /-- (R-WAKE), send -/
  | wakeB {Φ : FStore} {M : MBoxes} {Q : Proc} {c : Name} {q : List Term} {κ : Nat} :
      M c = some (q, κ) → q.length < κ →
      LStep P others Φ M ⟨Q, .blk c⟩ .tau Φ M ⟨Q, .run⟩
  /-- (R-PROC): a variant whose parameters and variables do not occur in the
  task, and whose bound names are neither allocated nor bound in the
  continuation. -/
  | proc {Φ : FStore} {M : MBoxes} {q : Ref} {es : List Actual} {Q : Proc}
      {ys : List Var} {B : Proc} :
      P.procVariant q ys B →
      (∀ z, z ∈ ys ++ B.vars → z ∉ (Proc.act (.call q es) Q).vars) →
      (∀ c, c ∈ B.bn → Unalloc P Φ M c ∧ c ∉ Q.bn) →
      LStep P others Φ M ⟨.act (.call q es) Q, .run⟩ .tau Φ M ⟨expand ys B es Q, .run⟩
  /-- (R-QUERY) -/
  | query {Φ : FStore} {M : MBoxes} {H : Proc} {p : PredSym} {ū : List Term}
      {ot : Option Term} :
      QForm H p ū ot →
      LStep P others Φ M ⟨H, .run⟩ .tau Φ M ⟨H, .srch [rootBranch p ū] []⟩
  /-- (R-SEARCH) -/
  | search {Φ : FStore} {M : MBoxes} {H : Proc} {p : PredSym} {ū : List Term}
      {ot : Option Term} {Ξ Ξ' : Stack} {A : List Term} :
      QForm H p ū ot → SStep P Ξ Ξ' →
      LStep P others Φ M ⟨H, .srch Ξ A⟩ .tau Φ M ⟨H, .srch Ξ' A⟩
  /-- (R-ONCE-YES) -/
  | onceYes {Φ : FStore} {M : MBoxes} {p : PredSym} {ū : List Term} {Q : Proc}
      {r : List Term} {Ξ : Stack} {A : List Term} {θ : Subst} :
      IsMgu θ ū r →
      LStep P others Φ M ⟨.act (.once p ū) Q, .srch ((r, .nil) :: Ξ) A⟩ .tau Φ M
        ⟨Q.subst θ, .run⟩
  /-- (R-IF-YES) -/
  | ifYes {Φ : FStore} {M : MBoxes} {p : PredSym} {ū : List Term} {Q₁ Q₂ : Proc}
      {r : List Term} {Ξ : Stack} {A : List Term} {θ : Subst} :
      IsMgu θ ū r →
      LStep P others Φ M ⟨.ite p ū Q₁ Q₂, .srch ((r, .nil) :: Ξ) A⟩ .tau Φ M
        ⟨Q₁.subst θ, .run⟩
  /-- (R-IF-NO) -/
  | ifNo {Φ : FStore} {M : MBoxes} {p : PredSym} {ū : List Term} {Q₁ Q₂ : Proc}
      {A : List Term} :
      LStep P others Φ M ⟨.ite p ū Q₁ Q₂, .srch [] A⟩ .tau Φ M ⟨Q₂, .run⟩
  /-- (R-ALL-ANS): `A ∪ {tη}`; `A` is a list read as a set. -/
  | allAns {Φ : FStore} {M : MBoxes} {d t : Term} {p : PredSym} {ū : List Term}
      {Q : Proc} {r : List Term} {Ξ : Stack} {A : List Term} {η : Subst} :
      IsMgu η ū r →
      LStep P others Φ M ⟨.act (.all .dfs d t p ū) Q, .srch ((r, .nil) :: Ξ) A⟩ .tau Φ M
        ⟨.act (.all .dfs d t p ū) Q, .srch Ξ (A ++ [t.subst η])⟩
  /-- (R-ALL-DONE) -/
  | allDone {Φ : FStore} {M : MBoxes} {d t : Term} {p : PredSym} {ū : List Term}
      {Q : Proc} {A : List Term} {s : Term} {θ : Subst} :
      SetOf P (fun v => v ∈ A) s → IsMgu θ [d] [s] →
      LStep P others Φ M ⟨.act (.all .dfs d t p ū) Q, .srch [] A⟩ .tau Φ M
        ⟨Q.subst θ, .run⟩
  /-- (R-GPU-ALL) and (R-TAB-ALL) -/
  | bulkAll {Φ : FStore} {M : MBoxes} {kd : AllKind} {d t : Term} {p : Ref}
      {ū : List Term} {Q : Proc} {s : Term} {θ : Subst} :
      kd ≠ .dfs → SetOf P (BulkAns P t p.sym ū) s → IsMgu θ [d] [s] →
      LStep P others Φ M ⟨.act (.all kd d t (.user p) ū) Q, .run⟩ .tau Φ M
        ⟨Q.subst θ, .run⟩

/-- "`⟨P, s⟩` raises `e`". -/
inductive Raises (P : Program) : FStore → Task → Err → Prop where
  /-- (R-UNIFY-FAIL) -/
  | unifyFail {Φ : FStore} {t₁ t₂ : Term} {Q : Proc} :
      ¬ Unifiable [t₁] [t₂] → Raises P Φ ⟨.act (.unify t₁ t₂) Q, .run⟩ .fail
  /-- (R-WAIT-ERR) -/
  | waitErr {Φ : FStore} {φ : Name} {x : Var} {Q : Proc} {e : Err} :
      Φ φ = some (.err e) → Raises P Φ ⟨.act (.wait (.name φ) x) Q, .run⟩ (.poisoned e)
  /-- (R-ONCE-NO) -/
  | onceNo {Φ : FStore} {p : PredSym} {ū : List Term} {Q : Proc} {A : List Term} :
      Raises P Φ ⟨.act (.once p ū) Q, .srch [] A⟩ .fail
  /-- (R-ALL-FAIL) -/
  | allFail {Φ : FStore} {d t : Term} {p : PredSym} {ū : List Term} {Q : Proc}
      {A : List Term} {s : Term} :
      SetOf P (fun v => v ∈ A) s → ¬ Unifiable [d] [s] →
      Raises P Φ ⟨.act (.all .dfs d t p ū) Q, .srch [] A⟩ .fail
  /-- (R-GPU-FAIL) and (R-TAB-FAIL) -/
  | bulkFail {Φ : FStore} {kd : AllKind} {d t : Term} {p : Ref} {ū : List Term}
      {Q : Proc} {s : Term} :
      kd ≠ .dfs → SetOf P (BulkAns P t p.sym ū) s → ¬ Unifiable [d] [s] →
      Raises P Φ ⟨.act (.all kd d t (.user p) ū) Q, .run⟩ .fail

/-! ### Transitions of states -/

/-- (R-ERROR): `Φ'(φ) = Err(e)` for every `φ ∈ fwc(P)`. -/
def poison (Φ : FStore) (Q : Proc) (e : Err) : FStore :=
  fun φ => if Cap.fut φ ∈ Q.fcaps then some (.err e) else Φ φ

/-- `S —ℓ→ᵢ S'`: the transitions performed by a task, with their actor `i`. -/
inductive TStep (P : Program) : State → Label → Ident → State → Prop where
  /-- a rule that rewrites one task keeps its identity -/
  | local {S : State} {i : Ident} {t : Task} {ℓ : Label} {Φ' : FStore} {M' : MBoxes}
      {t' : Task} :
      S.T i = some t →
      LStep P (fun c => ∃ j tj, j ≠ i ∧ S.T j = some tj ∧ c ∈ tj.proc.bn)
        S.Φ S.M t ℓ Φ' M' t' →
      TStep P S ℓ i ⟨Φ', M', setAt S.T i (some t')⟩
  /-- (R-END) -/
  | done {S : State} {i : Ident} :
      S.T i = some ⟨.nil, .run⟩ → TStep P S .tau i ⟨S.Φ, S.M, setAt S.T i none⟩
  /-- (R-PAR): two new identities -/
  | par {S : State} {i j k : Ident} {Q₁ Q₂ : Proc} :
      S.T i = some ⟨.par Q₁ Q₂, .run⟩ → S.T j = none → S.T k = none → j ≠ k →
      TStep P S .tau i
        ⟨S.Φ, S.M, setAt (setAt (setAt S.T i none) j (some ⟨Q₁, .run⟩)) k (some ⟨Q₂, .run⟩)⟩
  /-- (R-SPAWN): the spawner keeps its identity -/
  | spawn {S : State} {i j : Ident} {q : Ref} {es : List Actual} {Q : Proc} :
      S.T i = some ⟨.act (.spawn q es) Q, .run⟩ → S.T j = none →
      TStep P S .tau i
        ⟨S.Φ, S.M, setAt (setAt S.T i (some ⟨Q, .run⟩)) j
          (some ⟨.act (.call q es) .nil, .run⟩)⟩
  /-- (R-ERROR) -/
  | error {S : State} {i : Ident} {t : Task} {e : Err} :
      S.T i = some t → Raises P S.Φ t e →
      TStep P S (.err e) i ⟨poison S.Φ t.proc e, S.M, setAt S.T i none⟩

/-- `S —ℓ→ S'`, with `none` for the halted configuration `⊥`. -/
inductive Step (P : Program) : State → Label → Option State → Prop where
  | task {S : State} {ℓ : Label} {i : Ident} {S' : State} :
      TStep P S ℓ i S' → Step P S ℓ (some S')
  /-- (R-HALT-✓) -/
  | haltOk {S : State} : (∀ i, S.T i = none) → Step P S .ok none
  /-- (R-HALT-δ) -/
  | haltDead {S : State} :
      (∃ i, S.T i ≠ none) → (¬ ∃ ℓ i S', TStep P S ℓ i S') → Step P S .dead none

/-! ### Identified configurations `⟨S ; U⟩` (§3.1) -/

structure IConfig where
  S : State
  /-- the identities used so far -/
  U : Ident → Prop

/-- `U` contains the identity of every task of `S`. -/
def IConfig.Ok (C : IConfig) : Prop := ∀ i, C.S.T i ≠ none → C.U i

/-- A transition of an identified configuration: the new identities of R-PAR
and R-SPAWN are chosen outside `U` and added to it; nothing leaves `U`. -/
inductive IStep (P : Program) : IConfig → Label → Ident → IConfig → Prop where
  | mk {S S' : State} {U : Ident → Prop} {ℓ : Label} {i : Ident} :
      TStep P S ℓ i S' → (∀ j, S'.T j ≠ none → S.T j = none → ¬ U j) →
      IStep P ⟨S, U⟩ ℓ i ⟨S', fun j => U j ∨ S'.T j ≠ none⟩

end StreamLog
