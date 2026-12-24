/-
StreamLog v0.11, §3.4 *Declarative semantics* and §3.6: the least model of the pure
clauses, and `ext(p)` of a GPU-eligible predicate, defined from the clauses as written.

The development takes clause *variants* as a parameter of `Program`, and `ext(p)` as
another (`bulkExt`). Here both meanings are defined from the clauses as written, `cls`
(as in `Program.OkC`: for a table, its row clauses):

* `Derives P cls W σ G`: the goal `G` holds under the environment `σ` by ground
  instances of the clauses, its equations syntactically, its built-in atoms in their
  interpretations, and every `∃` with a witness that `W` allows. A call of a declared
  predicate is derived by a clause of it, whose body holds under an environment that
  maps each parameter to the actual under `σ`: a clause instance of the model.
* `ModelAt P cls Δ p vs`: `p.sym(vs) ∈ M_{Cls,Δ}` at the instance `p.inst`, the
  witnesses ranging over the values of their type in the world `Δ` (§3.4, the universes
  `Val_Δ(τ)`). A call reads the clauses of the called predicate at the instance recorded
  at the call (`c.2.tsubst p.inst`), as S-CALL takes its variants (§1.7, §1.9).
  `Model P cls Δ q vs`: at some instance substitution. The model of §3.4 asks for a
  closed instance; a derivation at an instance that leaves parameters open gives one at
  a closed instance by Lemma 10(a), which is not mechanized here (deferred, D12).
* `InExt P cls root Δ q vs`: `q(vs) ∈ lfp(T_root)`, the witnesses ranging over the
  constants of the active domain of `root` of their type (§3.6), at some instance
  substitution as `Model` (`InExtAt` at a given one). `Bulk.lean` proves that `InExtAt`
  is the least set of atoms closed under the instances of `T_root` (`TClosed`), which is
  its least fixpoint.
* `Derives P cls (WVal P Δ)` is `Holds` of `Witness.lean` (the ground proof trees of
  Lemma 5(e3)) with the clauses as written in place of the variants that the search
  takes.

`Eligible P cls root` is GPU eligibility (§3.6) as far as Lemma 7 needs it.
-/
import StreamLog.Witness

namespace StreamLog

/-! ### Derivations over the clauses as written -/

/-- `G` holds under `σ` by ground clause instances of `cls`, the witnesses of `∃`
allowed by `W` (a type and a value). -/
inductive Derives (P : Program) (cls : Sym → List (List Var × Goal)) (W : Ty → Term → Prop) :
    Subst → Goal → Prop where
  | nil {σ : Subst} : Derives P cls W σ .nil
  | unify {σ : Subst} {t₁ t₂ : Term} {G : Goal} :
      t₁.subst σ = t₂.subst σ → Derives P cls W σ G → Derives P cls W σ (.unify t₁ t₂ G)
  | ex {σ : Subst} {x : Var} {τ : Ty} {G : Goal} (v : Term) :
      W τ v → Derives P cls W (σ.upd x v) G → Derives P cls W σ (.ex x τ G)
  | builtin {σ : Subst} {b : Sym} {ū : List Term} {G : Goal} {sch : Schema} :
      P.D.builtinSig b = some sch →
      P.Completes b sch (pick .inp sch.modes (Term.substL σ ū)) (pick .out sch.modes (Term.substL σ ū)) →
      Derives P cls W σ G → Derives P cls W σ (.call (.builtin b) ū G)
  | call {σ : Subst} {p : Ref} {ū : List Term} {G : Goal} {c : List Var × Goal} (σ' : Subst) :
      c ∈ cls p.sym → c.1.length = ū.length →
      (∀ y, Subst.zip c.1 ū y ≠ none → σ'.app y = ((Subst.zip c.1 ū).app y).subst σ) →
      Derives P cls W σ' (c.2.tsubst p.inst) → Derives P cls W σ G →
      Derives P cls W σ (.call (.user p) ū G)
  /-- v0.12: a negated call, relative to the outcome of the traversal of the level below
  (§3.4; that it is the perfect model of the levels below is a separate step). -/
  | neg {σ : Subst} {q : PredSym} {ū : List Term} {G : Goal} :
      P.NegHolds σ q ū → Derives P cls W σ G → Derives P cls W σ (.neg q ū G)
  /-- v0.12: an aggregate, relative to the outcome of the traversal of its atom. -/
  | agg {σ : Subst} {k : AggKind} {d : Term} {zs : List (Var × Ty)} {p : PredSym}
      {ū : List Term} {G : Goal} :
      P.AggHolds σ k d zs p ū → Derives P cls W σ G → Derives P cls W σ (.agg k d zs p ū G)

/-- More witnesses, more derivations. -/
theorem Derives.mono {P : Program} {cls : Sym → List (List Var × Goal)} {W W' : Ty → Term → Prop}
    (hW : ∀ τ v, W τ v → W' τ v) {σ : Subst} {G : Goal} (h : Derives P cls W σ G) :
    Derives P cls W' σ G := by
  induction h with
  | nil => exact .nil
  | unify he _ ih => exact .unify he ih
  | ex v hv _ ih => exact .ex v (hW _ _ hv) ih
  | builtin hb hc _ ih => exact .builtin hb hc ih
  | call σ' hc hlen hpar _ _ ihb ihg => exact .call σ' hc hlen hpar ihb ihg
  | neg hn _ ih => exact .neg hn ih
  | agg ha _ ih => exact .agg ha ih

/-- The witnesses of the model `M_{Cls,Δ}`: values of the type in the world `Δ`. -/
def WVal (P : Program) (Δ : NCtx) (τ : Ty) (v : Term) : Prop :=
  (∀ z, z ∉ v.vars) ∧ HasTy P.D Δ Ctx.empty v τ

/-- `p.sym(vs) ∈ M_{Cls,Δ}` at the instance `p.inst` of its signature: derived by a
clause of `p.sym` read at that instance (§3.4, *Declarative semantics*; §1.9). -/
def ModelAt (P : Program) (cls : Sym → List (List Var × Goal)) (Δ : NCtx) (p : Ref)
    (vs : List Term) : Prop :=
  Derives P cls (WVal P Δ) Subst.empty (.call (.user p) vs .nil)

/-- `q(vs) ∈ M_{Cls,Δ}`: at some instance of the signature of `q`. -/
def Model (P : Program) (cls : Sym → List (List Var × Goal)) (Δ : NCtx) (q : Sym)
    (vs : List Term) : Prop :=
  ∃ s, InstSubst P.D s ∧ ModelAt P cls Δ ⟨q, s⟩ vs

/-- The identity instance changes no goal. -/
theorem Ref.tsubst_id (r : Ref) : r.tsubst Inst.id = r := by
  cases r with
  | mk sym inst =>
    simp only [Ref.tsubst]
    congr
    funext π
    exact Ty.isubst_id _

@[simp] theorem Goal.tsubst_id : ∀ G : Goal, G.tsubst Inst.id = G
  | .nil => rfl
  | .unify _ _ G => by simp only [Goal.tsubst, Goal.tsubst_id G]
  | .call (.builtin _) _ G => by simp only [Goal.tsubst, PredSym.tsubst, Goal.tsubst_id G]
  | .call (.user r) _ G => by simp only [Goal.tsubst, PredSym.tsubst, Ref.tsubst_id, Goal.tsubst_id G]
  | .ex _ τ G => by simp only [Goal.tsubst, Ty.isubst_id, Goal.tsubst_id G]
  | .neg (.builtin _) _ G => by simp only [Goal.tsubst, PredSym.tsubst, Goal.tsubst_id G]
  | .neg (.user r) _ G => by simp only [Goal.tsubst, PredSym.tsubst, Ref.tsubst_id, Goal.tsubst_id G]
  | .agg _ _ _ (.builtin _) _ G => by simp [Goal.tsubst, PredSym.tsubst, Ty.isubst_id, Goal.tsubst_id G]
  | .agg _ _ _ (.user r) _ G => by
    simp [Goal.tsubst, PredSym.tsubst, Ref.tsubst_id, Ty.isubst_id, Goal.tsubst_id G]

/-! ### Reachability, function-free clauses, the active domain -/

/-- The declared predicates that a goal calls. -/
def Goal.Calls : Goal → Sym → Prop
  | .nil, _ => False
  | .unify _ _ G, q => G.Calls q
  | .call (.user p) _ G, q => p.sym = q ∨ G.Calls q
  | .call (.builtin _) _ G, q => G.Calls q
  | .ex _ _ G, q => G.Calls q
  | .neg (.user p) _ G, q => p.sym = q ∨ G.Calls q
  | .neg (.builtin _) _ G, q => G.Calls q
  | .agg _ _ _ (.user p) _ G, q => p.sym = q ∨ G.Calls q
  | .agg _ _ _ (.builtin _) _ G, q => G.Calls q

/-- The built-ins that a goal calls. -/
def Goal.Builtins : Goal → Sym → Prop
  | .nil, _ => False
  | .unify _ _ G, b => G.Builtins b
  | .call (.user _) _ G, b => G.Builtins b
  | .call (.builtin b') _ G, b => b' = b ∨ G.Builtins b
  | .ex _ _ G, b => G.Builtins b
  | .neg (.user _) _ G, b => G.Builtins b
  | .neg (.builtin b') _ G, b => b' = b ∨ G.Builtins b
  | .agg _ _ _ (.user _) _ G, b => G.Builtins b
  | .agg _ _ _ (.builtin b') _ G, b => b' = b ∨ G.Builtins b

/-- The terms of a goal: the sides of its equations and the arguments of its calls. -/
def Goal.Terms : Goal → Term → Prop
  | .nil, _ => False
  | .unify t₁ t₂ G, t => t = t₁ ∨ t = t₂ ∨ G.Terms t
  | .call _ ū G, t => t ∈ ū ∨ G.Terms t
  | .ex _ _ G, t => G.Terms t
  | .neg _ ū G, t => t ∈ ū ∨ G.Terms t
  | .agg _ d _ _ ū G, t => t = d ∨ t ∈ ū ∨ G.Terms t

/-- `Reach(root)` (§3.6): the predicates reachable from `root` through clause bodies. -/
inductive PReach (cls : Sym → List (List Var × Goal)) (root : Sym) : Sym → Prop where
  | refl : PReach cls root root
  | step {q q' : Sym} {c : List Var × Goal} :
      PReach cls root q → c ∈ cls q → c.2.Calls q' → PReach cls root q'

/-- A constant (§1.3): a literal of a base type or a nullary constructor of a data type. A
nullary constructor is a `Const.sym`, or a constructor declared with no arguments and applied to
none, as those of the prelude types `std::error` and `std::outcome` are (`Decls.HasOutcome`). GPU
eligibility allows variables and constants only, no constructor with arguments (§3.6). -/
def Term.ConstLike : Term → Prop
  | .const _ => True
  | .con _ [] => True
  | _ => False

theorem Term.ConstLike.vars_nil : ∀ {t : Term}, t.ConstLike → t.vars = []
  | .const _, _ => rfl
  | .con _ [], _ => rfl
  | .var _, h => absurd h (by simp [Term.ConstLike])
  | .con _ (_ :: _), h => absurd h (by simp [Term.ConstLike])
  | .name _, h => absurd h (by simp [Term.ConstLike])
  | .setv _, h => absurd h (by simp [Term.ConstLike])

theorem Term.ConstLike.subst {t : Term} (h : t.ConstLike) (σ : Subst) : t.subst σ = t :=
  Term.subst_eq_self (fun x hx => absurd hx (by rw [h.vars_nil]; simp))

/-- The active domain of `root` (§3.6): the constants that occur in the clauses of the
predicates reachable from it (a table's rows are its clauses). -/
def Adom (cls : Sym → List (List Var × Goal)) (root : Sym) (t : Term) : Prop :=
  t.ConstLike ∧ ∃ q, PReach cls root q ∧ ∃ c, c ∈ cls q ∧ c.2.Terms t

/-- The witnesses of `T_root`: constants of the active domain, of the type. -/
def WAdom (P : Program) (cls : Sym → List (List Var × Goal)) (root : Sym) (Δ : NCtx)
    (τ : Ty) (v : Term) : Prop :=
  Adom cls root v ∧ HasTy P.D Δ Ctx.empty v τ

/-- `p.sym(vs) ∈ lfp(T_root)` (§3.6), derived at the instance `p.inst`. -/
def InExtAt (P : Program) (cls : Sym → List (List Var × Goal)) (root : Sym) (Δ : NCtx)
    (p : Ref) (vs : List Term) : Prop :=
  Derives P cls (WAdom P cls root Δ) Subst.empty (.call (.user p) vs .nil)

/-- `q(vs) ∈ lfp(T_root)`, at some instance substitution, as `Model`. An eligible predicate
has a closed signature, so its instances differ only in the instances that its clauses
record at their calls. -/
def InExt (P : Program) (cls : Sym → List (List Var × Goal)) (root : Sym) (Δ : NCtx)
    (q : Sym) (vs : List Term) : Prop :=
  ∃ s, InstSubst P.D s ∧ InExtAt P cls root Δ ⟨q, s⟩ vs

/-- GPU eligibility of `root` (§3.6), as far as Lemma 7 needs it: every reachable
predicate is declared with outputs only, at closed types, every term of a reachable clause
is a variable or a constant, and every built-in called there is a test. -/
structure Eligible (P : Program) (cls : Sym → List (List Var × Goal)) (root : Sym) : Prop where
  outs : ∀ q, PReach cls root q → ∃ sig, P.D.predSig q = some sig ∧
    ∀ e, e ∈ sig → e.1 = .out ∧ e.2.Closed
  terms : ∀ q, PReach cls root q → ∀ c, c ∈ cls q → ∀ t, c.2.Terms t →
    (∃ x, t = .var x) ∨ t.ConstLike
  tests : ∀ q, PReach cls root q → ∀ c, c ∈ cls q → ∀ b, c.2.Builtins b →
    ∃ sch, P.D.builtinSig b = some sch ∧ ∀ e, e ∈ sch → e.1 = .inp
  /-- Eligibility as v0.11 has it (§3.6 there): the goals of a reachable clause are
  equations, calls and tests, no negated call and no aggregate. v0.12 widens it; Lemma 7 is
  stated for this, and its v0.12 form takes the strata. -/
  positive : ∀ q, PReach cls root q → ∀ c, c ∈ cls q → c.2.Positive

/-! ### The immediate-consequence operator -/

/-- The body of a clause instance of `T_root` holds in the set of atoms `I` under `σ`:
its call atoms are in `I`, its test atoms in their interpretations, its equations relate
identical terms, and its `∃` variables are mapped to witnesses that `W` allows. An atom of
`I` carries the instance at which it is called (`Ref`). -/
inductive TBody (P : Program) (W : Ty → Term → Prop) (I : Ref → List Term → Prop) :
    Subst → Goal → Prop where
  | nil {σ : Subst} : TBody P W I σ .nil
  | unify {σ : Subst} {t₁ t₂ : Term} {G : Goal} :
      t₁.subst σ = t₂.subst σ → TBody P W I σ G → TBody P W I σ (.unify t₁ t₂ G)
  | ex {σ : Subst} {x : Var} {τ : Ty} {G : Goal} (v : Term) :
      W τ v → TBody P W I (σ.upd x v) G → TBody P W I σ (.ex x τ G)
  | builtin {σ : Subst} {b : Sym} {ū : List Term} {G : Goal} {sch : Schema} :
      P.D.builtinSig b = some sch →
      P.Completes b sch (pick .inp sch.modes (Term.substL σ ū)) (pick .out sch.modes (Term.substL σ ū)) →
      TBody P W I σ G → TBody P W I σ (.call (.builtin b) ū G)
  | call {σ : Subst} {p : Ref} {ū : List Term} {G : Goal} :
      I p (Term.substL σ ū) → TBody P W I σ G → TBody P W I σ (.call (.user p) ū G)

/-- `T_root(I) ⊆ I` (§3.6): `I` contains the head of every instance of a clause of a
predicate reachable from `root`, read at an instance substitution `s`, whose parameters
are mapped to constants of the active domain of the types of the signature and whose body
holds in `I` with its `∃` variables mapped to such constants. -/
def TClosed (P : Program) (cls : Sym → List (List Var × Goal)) (root : Sym) (Δ : NCtx)
    (I : Ref → List Term → Prop) : Prop :=
  ∀ q sig c σ s, PReach cls root q → P.D.predSig q = some sig → c ∈ cls q →
    InstSubst P.D s →
    TyL P.D Δ Ctx.empty (c.1.map σ.app) (sig.map Prod.snd) →
    (∀ y, y ∈ c.1 → Adom cls root (σ.app y)) →
    TBody P (WAdom P cls root Δ) I σ (c.2.tsubst s) → I ⟨q, s⟩ (c.1.map σ.app)

end StreamLog
