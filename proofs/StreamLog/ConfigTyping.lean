/-
StreamLog v0.10.1, §4: the standing hypotheses, well-moded branches (Lemma 5)
and configuration typing `Δ ⊢ S` (§4.1). Definitions only.

The search invariant of §4.1 says that a search status is a finite prefix of
the reference traversal "up to `≐`". The mechanization does not quotient
tasks or stacks by renaming (see `Dynamic.lean`), so the invariant is stated
for the representative at hand: the status `(Ξ, A)` is *reached* by `↦` from
`D₀`. A step of a task leads to a representative that is again reached, which
is all that subject reduction needs; that reaching is unique up to `≐` is
Lemma 6 and is not used here.
-/
import StreamLog.Dynamic
import StreamLog.Subst

namespace StreamLog

/-- The empty obligation. -/
def VSet.empty : VSet := fun _ => False

/-- A list of terms typed against a list of types (the arguments of a tuple). -/
inductive TyL (D : Decls) (Δ : NCtx) (Γ : Ctx) : List Term → List Ty → Prop where
  | nil : TyL D Δ Γ [] []
  | cons {t : Term} {τ : Ty} {ts : List Term} {τs : List Ty} :
      HasTy D Δ Γ t τ → TyL D Δ Γ ts τs → TyL D Δ Γ (t :: ts) (τ :: τs)

/-! ### Standing hypotheses (§4) -/

/-- (A3) for most general unifiers: "the standard argument for many-sorted
unification with occurs-check" (§4.2). An mgu of two well-typed tuples of the
same types is type-preserving. (A1) and (A2) hold by the definition of
`IsMgu`. This is a premise of the statements that apply a unifier; it is
proved as `mguTyped` (`Unify.lean`), and each of those statements has a
primed form with the premise discharged. -/
def MguTyped (D : Decls) : Prop :=
  ∀ (Δ : NCtx) (Γ : Ctx) (ts us : List Term) (τs : List Ty) (θ : Subst),
    TyL D Δ Γ ts τs → TyL D Δ Γ us τs → IsMgu θ ts us →
    ∀ x τ m, Γ x = some (τ, m) → HasTy D Δ Γ (θ.app x) τ

/-! ### The conditions on built-ins (§1.8) -/

/-- The conditions of §1.8 on the built-in `b` with schema `sch`, for the
interpretation `P.interp b` and the completion list `P.completions b`.

* (B1) is `nameFree`.
* (B2): `C_b(v̄)` is finite and `v̄ ↦ C_b(v̄)` computable. The completions are
  given as a function `P.completions b` to finite lists, and `complete` says
  that it lists exactly `C_b(v̄)`, as defined from `⟦b⟧` (`Program.Completes`).
  Computability is not expressed: a Lean function is the representation.
* (B3) holds by construction: `P.completions b v̄` depends on `b`, `v̄` and
  the program only; no state, world, schedule or time is an argument.
* (B4): `⟦b⟧` is one set of tuples, not a family indexed by instances, and
  `P.completions` has no instance argument, so the completions of `v̄` are the
  same under every instance by construction; `typed` is the remaining half,
  that a completion is typed at the `−` positions of every instance that
  types `v̄`. It is stated in every world `Δ`; with (B1) the world is
  immaterial.
* `sorted`: the order `w̄₁ ≺ … ≺ w̄ₖ` of S-BUILTIN, for inputs that are values
  in the sense of §1.3 (set values in canonical order). -/
structure BuiltinOk (P : Program) (b : Sym) (sch : Schema) : Prop where
  /-- (B1) every type of every instance is name-free -/
  nameFree : ∀ sig, IsInstance P.D sch sig → ∀ e, e ∈ sig → e.2.NameFree P.D
  /-- (B2) the list of completions is `C_b(v̄)` -/
  complete : ∀ vin wout, wout ∈ P.completions b vin ↔ P.Completes b sch vin wout
  /-- the completions are listed in ascending canonical order of tuples -/
  sorted : ∀ vin, (∀ v, v ∈ vin → P.IsValue v) →
    (P.completions b vin).Pairwise (List.Lex P.lt)
  /-- (B4) a completion is typed at the `−` positions of every instance that
  types the inputs -/
  typed : ∀ sig, IsInstance P.D sch sig → ∀ (Δ : NCtx) (vin wout : List Term),
    TyL P.D Δ Ctx.empty vin (pick .inp sch.modes (sig.map Prod.snd)) →
    wout ∈ P.completions b vin →
    TyL P.D Δ Ctx.empty wout (pick .out sch.modes (sig.map Prod.snd))

/-- Every built-in of the table satisfies (B1)–(B4). -/
def BuiltinsOk (P : Program) : Prop :=
  ∀ b sch, P.D.builtinSig b = some sch → BuiltinOk P b sch

/-- `Γ₀` of a pure clause head: `+` parameters ground, `−` parameters unbound. -/
def qparamCtx : List (IO × Ty) → List Var → Ctx
  | (m, τ) :: sig, y :: ys => (qparamCtx sig ys).ext y τ (if m = .inp then .g else .u)
  | _, _ => Ctx.empty

/-- `O` of a pure clause head: the `−` parameters. -/
def qparamObl : List (IO × Ty) → List Var → VSet
  | (.out, _) :: sig, y :: ys => fun x => x = y ∨ qparamObl sig ys x
  | _ :: sig, _ :: ys => qparamObl sig ys
  | _, _ => fun _ => False

/-- A pure clause `p(ȳ) :- G` is well-typed and well-moded (§2.4): linear
head, `O;Γ₀;Δ ⊢ₚ G` "for any `Δ`", i.e. under the empty name context. -/
structure PureClauseOk (D : Decls) (sig : List (IO × Ty)) (ys : List Var) (G : Goal) :
    Prop where
  arity : ys.length = sig.length
  linear : ys.Nodup
  typed : PTyped D NCtx.empty (qparamObl sig ys) (qparamCtx sig ys) G

/-- `agg(S)` has the result type (§3.4, v0.12): where the traversal of the atom of a
well-typed aggregate is exhausted with the tuples `S` and `agg(S) = v`, `v` is a value of
`res(agg, τ̄)`. Well-typed means as (p-agg) and S-AGG give it: the atom is a query under the
context extended by the tuple variables, which are new, pairwise distinct and made ground
by it, and are its only variables. True of the traversals of the levels below, whose answers are typed values
(Theorem 5(a) there), and of `count`, `sum`, `min` and `max`; the outcomes are parameters
of the program, so this is a standing hypothesis, as (B1)–(B4) are for built-ins. A program
of v0.11 has no aggregate, and its `aggregate` is never defined. -/
def Program.AggTyped (P : Program) : Prop :=
  ∀ {Δ : NCtx} {Γ Γ₁ : Ctx} {k : AggKind} {zs : List (Var × Ty)} {p : PredSym}
    {ū : List Term} {S : List (List Term)} {v : Term} {τ : Ty},
    Query P.D Δ (Γ.extL zs) p ū Γ₁ → (zs.map Prod.fst).Nodup →
    (∀ z, z ∈ zs → Γ z.1 = none) → (∀ z, z ∈ zs → Γ₁.isG z.1 = true) →
    (∀ x, x ∈ Term.varsL ū → x ∈ zs.map Prod.fst) → AggRes P.D k (zs.map Prod.snd) τ →
    P.collects p (canonAtom (zs.map Prod.fst) ū) zs.length = .exhausted S →
    P.aggregate k S = some v → v.vars = [] ∧ HasTy P.D Δ Γ v τ

/-- The standing hypotheses of §4 on the program, as far as the results of
this development use them. Every variant of a clause is well-typed: the
specification types a clause as an α-equivalence class, the mechanization
types each representative the rules may take. A variant is taken at an
instance (`Ref`), and it is well-typed at the instance of the signature: the
clause with its parameters is well-typed (§2.4, §2.5), and its instance at
`σ` is well-typed by Lemma 10(a) (`Instantiate.lean`, `PureClauseOk.inst`,
`ProcClauseOk.inst`). The table of built-ins is a parameter, so the
conditions (B1)–(B4) that §1.8 states for it are a hypothesis here
(`builtins`); for the table of §1.8 they are facts of the specification. -/
structure Program.Ok (P : Program) : Prop where
  /-- `Ext` consists of channels -/
  extCh : ∀ c σ, P.D.ext c = some σ → ∃ τ, σ = .ch τ
  /-- a program declares finitely many environment channels -/
  extFin : ∃ l : List Name, ∀ c, P.D.ext c ≠ none → c ∈ l
  /-- every pure clause is well-typed and well-moded -/
  pureOk : ∀ p cs, P.predVariants p cs →
    ∃ sig, HasPredSig P.D (.user p) sig ∧ ∀ c, c ∈ cs → PureClauseOk P.D sig c.1 c.2
  /-- every procedure clause is well-typed under `Δ₀` -/
  procOk : ∀ q ys B, P.procVariant q ys B →
    ∃ sig, P.D.HasProcSig q sig ∧ ProcClauseOk P.D sig ys B
  /-- `ext(p)` consists of tuples of constants of the declared column types.
  Tables and GPU-eligible predicates have closed signatures (§1.9, §3.6), so
  the instance of the signature at a call is the signature itself; the
  hypothesis is stated for the instance at the call. -/
  bulkTyped : ∀ p sig ā, HasPredSig P.D (.user p) sig → P.bulkExt p.sym ā →
    TyL P.D NCtx.empty Ctx.empty ā (sig.map Prod.snd)
  /-- every built-in of the table satisfies (B1)–(B4) of §1.8 -/
  builtins : BuiltinsOk P
  /-- the value of an aggregate has its result type (v0.12) -/
  aggTyped : P.AggTyped

/-! ### Realized queries and well-moded branches (§3.4, Lemma 5) -/

/-- `p(ū)` is realized under `Δ`: `Γ';Δ ⊢q p(ū) ⇒ Γ₁` for an all-`ᵘ` context. -/
def Realized (D : Decls) (Δ : NCtx) (p : PredSym) (ū : List Term) : Prop :=
  ∃ Γ Γ₁ : Ctx, Γ.AllU ∧ Query D Δ Γ p ū Γ₁

/-- The typing part of "well-moded": an obligation `O` and an all-`ᵘ` context
`Γ` with `O;Γ;Δ ⊢ₚ G`, the tuple `ts` typed under `Γ;Δ`, `vars(ts) ⊆ O`. -/
def WM (D : Decls) (Δ : NCtx) (ts : List Term) (τs : List Ty) (G : Goal) : Prop :=
  ∃ (O : VSet) (Γ : Ctx), Γ.AllU ∧ PTyped D Δ O Γ G ∧ TyL D Δ Γ ts τs ∧
    ∀ x, x ∈ Term.varsL ts → O x

/-- A branch `⟨r, G⟩` of the search for `p(ū)` is well-moded (Lemma 5): `WM`,
and `r` is an instance of `tup(ū)`. `τs` are the argument types of `p`. -/
def WellModed (D : Decls) (Δ : NCtx) (ū : List Term) (τs : List Ty) (b : Branch) : Prop :=
  WM D Δ b.1 τs b.2 ∧ ∃ σ : Subst, b.1 = Term.substL σ ū

/-- Lemma 5(e1): the invariant of a branch with history. The history entries
are typed at the declared types of their variables and their variables are
obligations. -/
def WellModedH (D : Decls) (Δ : NCtx) (τs : List Ty) (b : HBranch) : Prop :=
  WM D Δ (b.1 ++ b.2.1.map Prod.fst) (τs ++ b.2.1.map Prod.snd) b.2.2

/-! ### §4.1 Configuration typing -/

/-- *Status coherence*: the status matches the head of the process. -/
def StatusCoh (M : MBoxes) (Q : Proc) : Status → Prop
  | .run => True
  | .srch _ _ => ∃ p ū ot, QForm Q p ū ot
  | .waitf φ => ∃ x Q', Q = .act (.wait (.name φ) x) Q'
  | .waitc c => (∃ x Q', Q = .act (.recv (.name c) x) Q') ∧ M c ≠ none
  | .blk c => (∃ t Q', Q = .act (.send (.name c) t) Q') ∧ M c ≠ none

/-- *Search invariant*: the status `srch(Ξ, A)` of the query form `H` is a
finite prefix of the traversal of its query. For `all`, `A = { tη | η occurs
in Y }` (as sets); for `once` and `if`, `Y = ε` and `A = ∅`. -/
def SearchInv (P : Program) (H : Proc) (Ξ : Stack) (A : List Term) : Prop :=
  ∃ (p : PredSym) (ū : List Term) (ot : Option Term) (Y : List Subst),
    QForm H p ū ot ∧ Trav P p ū (Ξ, Y) ∧
    match ot with
    | none => Y = [] ∧ A = []
    | some t => ∀ v, v ∈ A ↔ ∃ η, η ∈ Y ∧ v = t.subst η

/-- A task `⟨P, s⟩` is typed under `Δ` with promise context `Π`. -/
structure TaskTyped (P : Program) (Δ : NCtx) (M : MBoxes) (Pi : PCtx) (t : Task) : Prop where
  /-- `∅;Γ;Δ;Π ⊢ P` for some all-`ᵘ` context `Γ` -/
  proc : ∃ Γ : Ctx, Γ.AllU ∧ Typed P.D VSet.empty Γ Δ Pi t.proc
  coh : StatusCoh M t.proc t.st
  inv : ∀ Ξ A, t.st = .srch Ξ A → SearchInv P t.proc Ξ A

/-- `Δ ⊢ S` with the promise contexts `Πᵢ` of the tasks made explicit. -/
structure WTW (P : Program) (Δ : NCtx) (S : State) (Pis : Ident → PCtx) : Prop where
  /-- `Φ`, `M` and `T` are finite maps (`Δ` is then finite, `WTW.finΔ`) -/
  finΦ : ∃ l : List Name, ∀ n, S.Φ n ≠ none → n ∈ l
  finM : ∃ l : List Name, ∀ n, S.M n ≠ none → n ∈ l
  finT : ∃ l : List Ident, ∀ i, S.T i ≠ none → i ∈ l
  /-- `dom Δ = dom Φ ∪ dom M ∪ Ext` -/
  dom : ∀ n, Δ n ≠ none ↔ (S.Φ n ≠ none ∨ S.M n ≠ none ∨ P.D.ext n ≠ none)
  /-- `dom M ∩ Ext = ∅` -/
  disj : ∀ n, S.M n ≠ none → P.D.ext n = none
  /-- `Δ` agrees with `Δ₀` on `Ext` -/
  agree : ∀ n σ, P.D.ext n = some σ → Δ n = some σ
  /-- `Δ ⊢ Φ` -/
  store : ∀ φ f, S.Φ φ = some f →
    ∃ τ, Δ φ = some (.fut τ) ∧ ∀ v, f = .val v → HasTy P.D Δ Ctx.empty v τ
  /-- `Δ ⊢ M` -/
  mbox : ∀ c q κ, S.M c = some (q, κ) →
    ∃ τ, Δ c = some (.ch τ) ∧ q.length ≤ κ ∧ ∀ v, v ∈ q → HasTy P.D Δ Ctx.empty v τ
  /-- every task is typed under `Δ` with its `Πᵢ` -/
  tasks : ∀ i t, S.T i = some t → TaskTyped P Δ S.M (Pis i) t
  empty : ∀ i, S.T i = none → ∀ w, Pis i w = none
  /-- the `Πᵢ` are pairwise disjoint -/
  disjoint : ∀ i j w, i ≠ j → Pis i w ≠ none → Pis j w = none
  /-- ownership invariant: the union of the `Πᵢ` is exactly
  `{φ! : prom(τ) | Φ(φ) = None and Δ(φ) = fut(τ)}` -/
  own : ∀ w τ, (∃ i, Pis i w = some τ) ↔
    ∃ φ, w = .fut φ ∧ S.Φ φ = some .unbound ∧ Δ φ = some (.fut τ)

/-- `Δ ⊢ S`. -/
def WT (P : Program) (Δ : NCtx) (S : State) : Prop := ∃ Pis : Ident → PCtx, WTW P Δ S Pis

/-! ### Closed types in a state (§4.1 of v0.10.1, erratum E1)

v0.10.1 asks that a well-typed state have closed types not only in its world
`Δ` but also in the contexts `Γ` and `Π` of its tasks and in every type
written in their processes (§4.1, item 1). A process with closed written
types is `Proc.TClosed`; since the mechanization records the instance of a
call at the call (`Ref`), that includes the recorded instances (§1.9: "a use
in `P₀` or in a state has a closed instance"). -/

def Ref.TClosed (r : Ref) : Prop := r.inst.Closed

def PredSym.TClosed : PredSym → Prop
  | .builtin _ => True
  | .user p => p.TClosed

def Action.TClosed : Action → Prop
  | .call q _ => q.TClosed
  | .spawn q _ => q.TClosed
  | .once p _ => p.TClosed
  | .all _ _ _ p _ => p.TClosed
  | .group _ q _ => q.TClosed
  | _ => True

/-- Every type written in a binder and every instance recorded at a call is
closed. -/
def Proc.TClosed : Proc → Prop
  | .nil => True
  | .act a P => a.TClosed ∧ P.TClosed
  | .ite p _ P Q => p.TClosed ∧ P.TClosed ∧ Q.TClosed
  | .par P Q => P.TClosed ∧ Q.TClosed
  | .newc _ τ _ P => τ.Closed ∧ P.TClosed
  | .newf _ τ P => τ.Closed ∧ P.TClosed
  | .ex _ τ P => τ.Closed ∧ P.TClosed
  | .recvc _ _ _ P => P.TClosed
  | .on _ _ _ P Q => P.TClosed ∧ Q.TClosed
  | .newce _ _ _ τ _ P => τ.Closed ∧ P.TClosed

/-- The processes of all tasks have closed written types. -/
def State.TClosed (S : State) : Prop := ∀ i t, S.T i = some t → t.proc.TClosed

/-- A context of closed types. -/
def Ctx.Closed (Γ : Ctx) : Prop := ∀ x τ m, Γ x = some (τ, m) → τ.Closed
def NCtx.Closed (Δ : NCtx) : Prop := ∀ n τ, Δ n = some τ → τ.Closed
def PCtx.Closed (Pi : PCtx) : Prop := ∀ w τ, Pi w = some τ → τ.Closed

/-- §4.1, item 1, with E1: the process of the task is typed under an
all-`ᵘ` context of closed types and a promise context of closed types, and
every type written in it is closed. -/
def TaskClosed (P : Program) (Δ : NCtx) (Pi : PCtx) (t : Task) : Prop :=
  t.proc.TClosed ∧ Pi.Closed ∧
    ∃ Γ : Ctx, Γ.AllU ∧ Γ.Closed ∧ Typed P.D VSet.empty Γ Δ Pi t.proc

/-- `Δ ⊢ S` of v0.10.1 (§4.1 with erratum E1): `Δ ⊢ S` as in `WT`, every type
in `Δ` closed, and every task typed with closed types (`TaskClosed`).
Search statuses need no condition of their own (§4.1, after (I3)): see
`trav_GClosed` in `Closed.lean`. -/
def WTC (P : Program) (Δ : NCtx) (S : State) : Prop :=
  ∃ Pis : Ident → PCtx, WTW P Δ S Pis ∧ Δ.Closed ∧
    ∀ i t, S.T i = some t → TaskClosed P Δ (Pis i) t

theorem WTC.wt {P : Program} {Δ : NCtx} {S : State} (h : WTC P Δ S) : WT P Δ S :=
  let ⟨Pis, hw, _, _⟩ := h
  ⟨Pis, hw⟩

theorem WTC.closed {P : Program} {Δ : NCtx} {S : State} (h : WTC P Δ S) : Δ.Closed :=
  let ⟨_, _, hΔ, _⟩ := h
  hΔ

theorem WTC.tclosed {P : Program} {Δ : NCtx} {S : State} (h : WTC P Δ S) : S.TClosed :=
  let ⟨_, _, _, ht⟩ := h
  fun i t hi => (ht i t hi).1

end StreamLog
