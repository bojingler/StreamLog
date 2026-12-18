/-
StreamLog v0.10.1, §4.5: the regression cases of type parameters and of the
integer literals, as tests of the definitions. They come before the proofs of
Lemma 10 (`Instantiate.lean`) in the import order.

Encoded here: R26, R27, R29 and R30 (v0.10.1, erratum E1: closed types in
the processes of a state). R28 is about Lemma 10(c) (finitely many
instances), which the development does not formulate: it has no dependency
graph of declarations and no admissible typing of §2.7 (see `README.md`).

The fixture has the prelude type `data list(α) = nil | cons(α, list(α))`, the
predicate `len` of §2.6, and a table of three built-ins: `ord::lt` as in the
fixture of `RegressionDyn.lean`, `set::to_list : +set(⋄α) × −list(⋄α)` and
`int::add`. `fixtureT_builtins_ok` checks that this table satisfies
(B1)–(B4), so the hypotheses of the proofs are met by a polymorphic built-in
whose result is a value of a parameterized data type.
-/
import StreamLog.RegressionDyn

namespace StreamLog

/-! ### Fixture -/

namespace FxT

open Fx FxD

/-- the unrestricted parameter `α` of `list(α)` and of `len` -/
def α : TParam := ⟨0, false⟩
def rat : Ty := .base .rat
/-- `list(τ)` -/
def listTy (τ : Ty) : Ty := .data "list" [τ]

def nilT : Term := .const (.sym "nil")
def consT (h t : Term) : Term := .con "cons" [h, t]
/-- `cons(v₁, … cons(vₙ, nil) …)` -/
def listOf : List Term → Term
  | [] => nilT
  | v :: vs => consT v (listOf vs)

/-- the environment channel `outq` of R27 -/
def outq : Name := 102
/-- the channel `c` of R26 -/
def c : Name := 103

/-! #### The built-ins of the fixture -/

/-- `set::to_list : +set(⋄α) × −list(⋄α)` -/
def toListSchema : Schema := [(.inp, .set (nfParam 0)), (.out, listTy (nfParam 0))]
/-- `⟦set::to_list⟧`: a set value and the list of its elements in the order of
the set value, which is the canonical order (§1.3). -/
def toListInterp (tup : List Term) : Prop := ∃ vs : List Term, tup = [.setv vs, listOf vs]
def toListCompletions : List Term → List (List Term)
  | [.setv vs] => [[listOf vs]]
  | _ => []

/-- `int::add : +int × +int × −int` -/
def addSchema : Schema := [(.inp, int), (.inp, int), (.out, int)]
def addInterp (tup : List Term) : Prop := ∃ m n : Int, tup = [lit m, lit n, lit (m + n)]
def addCompletions : List Term → List (List Term)
  | [.const (.int m), .const (.int n)] => [[lit (m + n)]]
  | _ => []

def tsig (b : Sym) : Option Schema :=
  if b = "ord::lt" then some ltSchema
  else if b = "set::to_list" then some toListSchema
  else if b = "int::add" then some addSchema
  else none

def tinterp (b : Sym) : List Term → Prop :=
  if b = "ord::lt" then ltInterp
  else if b = "set::to_list" then toListInterp
  else if b = "int::add" then addInterp
  else fun _ => False

def tcompletions (b : Sym) : List Term → List (List Term) :=
  if b = "ord::lt" then ltCompletions
  else if b = "set::to_list" then toListCompletions
  else if b = "int::add" then addCompletions
  else fun _ => []

/-- `pred len : +list(α) × −int` -/
def lenSig : Schema := [(.inp, listTy (.param α)), (.out, int)]

def Dt : Decls where
  dataParams := fun d => if d = "list" then some [α] else none
  constOf := fun a => if a = "nil" then some "list" else none
  conSig := fun g => if g = "cons" then some ([.param α, listTy (.param α)], "list") else none
  predSig := fun p => if p = "len" then some lenSig else none
  procSig := fun _ => none
  gpuEligible := fun _ => False
  ext := NCtx.empty.ext outq (.ch rat)
  procClause := fun _ => none
  builtinSig := tsig

/-! #### The clauses of `len` (§2.6) -/

def lv : Var := 30
def nv : Var := 31
def hv : Var := 32
def tv : Var := 33
def mv : Var := 34

/-- `len(l, n) :- (l = nil) . (n = 0) . 0` -/
def lenBody₁ : Goal := .unify (.var lv) nilT (.unify (.var nv) (lit 0) .nil)

/-- `len(l, n) :- (∃h:α) (∃t:list(α)) (l = cons(h, t)) . (∃m:int) len(t, m) .
int::add(m, 1, n) . 0`; the recursive call is at the parameters of `len`
themselves. -/
def lenBody₂ : Goal :=
  .ex hv (.param α) (.ex tv (listTy (.param α))
    (.unify (.var lv) (consT (.var hv) (.var tv))
      (.ex mv int (.call (.user (.plain "len")) [.var tv, .var mv]
        (.call (.builtin "int::add") [.var mv, lit 1, .var nv] .nil)))))

/-- The variants of the clauses of `len` at the instance of the call: `σ`
applied to the types written in the binders (and to the instances recorded at
calls, `Goal.tsubst`). -/
def Pt : Program where
  D := Dt
  predVariants := fun p cs =>
    p.sym = "len" ∧ cs = [([lv, nv], lenBody₁.tsubst p.inst), ([lv, nv], lenBody₂.tsubst p.inst)]
  procVariant := fun _ _ _ => False
  lt := fun v w => ltB v w = true
  bulkExt := fun _ _ => False
  interp := tinterp
  completions := tcompletions

/-! #### Typing facts of the fixture -/

theorem ne_α {π : TParam} (h : π.nf = true) : π ≠ α := by
  rintro rfl
  cases h

/-- The instance substitution of `list(τ)` is one for every `τ`: `α` is
unrestricted. -/
theorem instOf_α (τ : Ty) : InstSubst Dt (instOf [α] [τ]) := by
  intro π hπ
  show (if π = α then τ else instOf [] [] π).NameFree Dt
  rw [ite_eq_right (ne_α hπ)]
  exact Ty.NameFree.param Dt hπ

theorem nil_ty (Δ : NCtx) (Γ : Ctx) (τ : Ty) : HasTy Dt Δ Γ nilT (listTy τ) :=
  .const (.sym rfl rfl rfl (instOf_α τ))

theorem zip₂ {Q : Term × Ty → Prop} {a b : Term} {τ₁ τ₂ : Ty} (h₁ : Q (a, τ₁)) (h₂ : Q (b, τ₂)) :
    ∀ p, p ∈ [a, b].zip [τ₁, τ₂] → Q p := by
  intro p hp
  simp only [List.zip_cons_cons, List.zip_nil_right, List.mem_cons, List.not_mem_nil,
    or_false] at hp
  rcases hp with rfl | rfl
  · exact h₁
  · exact h₂

theorem cons_ty {Δ : NCtx} {Γ : Ctx} {τ : Ty} {h t : Term} (hh : HasTy Dt Δ Γ h τ)
    (ht : HasTy Dt Δ Γ t (listTy τ)) : HasTy Dt Δ Γ (consT h t) (listTy τ) :=
  .con (τs := [τ, listTy τ]) ⟨[.param α, listTy (.param α)], [α], rfl, rfl, rfl, instOf_α τ,
    by simp [listTy, instOf, Ty.isubst_data]⟩ rfl (zip₂ hh ht)

/-- Inversion of `cons_ty`. -/
theorem cons_inv {Δ : NCtx} {Γ : Ctx} {τ : Ty} {h t : Term}
    (H : HasTy Dt Δ Γ (consT h t) τ) :
    ∃ τ₀, τ = listTy τ₀ ∧ HasTy Dt Δ Γ h τ₀ ∧ HasTy Dt Δ Γ t (listTy τ₀) := by
  unfold consT at H
  cases H with
  | @con _ g args τs' δ targs hs _ hz =>
    obtain ⟨τs, πs, hg, hp, hl, _, rfl⟩ := hs
    have hg' : some ([.param α, listTy (.param α)], "list") = some (τs, δ) := hg
    cases hg'
    have hp' : some [α] = some πs := hp
    cases hp'
    cases targs with
    | nil => simp at hl
    | cons τ₀ rest =>
      cases rest with
      | cons _ _ => simp at hl
      | nil =>
        refine ⟨τ₀, rfl, ?_, ?_⟩
        · exact hz (h, τ₀) (by simp [instOf, listTy, Ty.isubst_data])
        · exact hz (t, listTy τ₀) (by simp [instOf, listTy, Ty.isubst_data])

theorem list_nameFree {τ : Ty} (hτ : τ.NameFree Dt) : (listTy τ).NameFree Dt := by
  intro h
  generalize e : listTy τ = T at h
  induction h with
  | ch => cases e
  | fut => cases e
  | snd => cases e
  | rcv => cases e
  | msg => cases e
  | param _ => cases e
  | set _ _ => cases e
  | arg hm h₀ _ =>
    cases e
    simp only [List.mem_singleton] at hm
    subst hm
    exact hτ h₀
  | @data δ g τs πs targs τ' hg hp _ hm h₀ ih =>
    cases e
    have hg' : (if g = "cons" then some ([Ty.param α, listTy (.param α)], "list") else none) =
        some (τs, "list") := hg
    by_cases hgc : g = "cons"
    · rw [ite_eq_left hgc] at hg'
      cases hg'
      have hp' : some [α] = some πs := hp
      cases hp'
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with rfl | rfl
      · exact hτ (by simpa [instOf] using h₀)
      · exact ih (by simp [instOf, listTy, Ty.isubst_data])
    · rw [ite_eq_right hgc] at hg'
      cases hg'

theorem listOf_ty {Δ : NCtx} {Γ : Ctx} {τ : Ty} :
    ∀ {vs : List Term}, (∀ v, v ∈ vs → HasTy Dt Δ Γ v τ) → HasTy Dt Δ Γ (listOf vs) (listTy τ)
  | [], _ => nil_ty Δ Γ τ
  | v :: _, h =>
    cons_ty (h v List.mem_cons_self) (listOf_ty (fun w hw => h w (List.mem_cons_of_mem _ hw)))

/-! #### The table of the fixture satisfies (B1)–(B4) -/

theorem toListCompletions_mem {vin wout : List Term} :
    wout ∈ toListCompletions vin ↔ ∃ vs, vin = [.setv vs] ∧ wout = [listOf vs] := by
  unfold toListCompletions
  split
  · rename_i vs
    constructor
    · intro h
      exact ⟨vs, rfl, List.mem_singleton.mp h⟩
    · rintro ⟨vs', e, rfl⟩
      cases e
      exact List.mem_singleton.mpr rfl
  · rename_i hne
    constructor
    · intro h
      cases h
    · rintro ⟨vs, rfl, _⟩
      exact absurd rfl (hne vs)

theorem addCompletions_mem {vin wout : List Term} :
    wout ∈ addCompletions vin ↔ ∃ m n : Int, vin = [lit m, lit n] ∧ wout = [lit (m + n)] := by
  unfold addCompletions
  split
  · rename_i m n
    constructor
    · intro h
      exact ⟨m, n, rfl, List.mem_singleton.mp h⟩
    · rintro ⟨m', n', e, rfl⟩
      cases e
      exact List.mem_singleton.mpr rfl
  · rename_i hne
    constructor
    · intro h
      cases h
    · rintro ⟨m, n, rfl, _⟩
      exact absurd rfl (hne m n)

/-- The instances of `set::to_list` are `+set(τ) × −list(τ)` for a name-free `τ`. -/
theorem toList_instance {sig : List (IO × Ty)} :
    IsInstance Dt toListSchema sig ↔
      ∃ τ, τ.NameFree Dt ∧ sig = [(.inp, .set τ), (.out, listTy τ)] := by
  constructor
  · rintro ⟨s, hs, rfl⟩
    exact ⟨s ⟨0, true⟩, hs _ rfl, by simp [toListSchema, Schema.inst, listTy, Ty.isubst_data]⟩
  · rintro ⟨τ, hτ, rfl⟩
    exact ⟨inst0 τ, inst0_ok hτ, by simp [toListSchema, Schema.inst, inst0, listTy, Ty.isubst_data]⟩

theorem toList_ok {P : Program} {b : Sym} (hD : P.D = Dt) (hi : P.interp b = toListInterp)
    (hc : P.completions b = toListCompletions) : BuiltinOk P b toListSchema where
  nameFree := by
    intro sig hsig e he
    rw [hD] at hsig ⊢
    obtain ⟨τ, hτ, rfl⟩ := toList_instance.mp hsig
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl
    · exact Ty.NameFree.set hτ
    · exact list_nameFree hτ
  complete := by
    intro vin wout
    rw [hc, toListCompletions_mem]
    constructor
    · rintro ⟨vs, rfl, rfl⟩
      exact ⟨[.setv vs, listOf vs], by rw [hi]; exact ⟨vs, rfl⟩, rfl, rfl, rfl⟩
    · rintro ⟨tup, ht, _, hin, hout⟩
      rw [hi] at ht
      obtain ⟨vs, rfl⟩ := ht
      exact ⟨vs, hin.symm, hout.symm⟩
  sorted := by
    intro vin _
    rw [hc]
    unfold toListCompletions
    split
    · exact List.pairwise_singleton _ _
    · exact List.Pairwise.nil
  typed := by
    intro sig hsig Δ vin wout hv hw
    rw [hD] at hsig hv ⊢
    obtain ⟨τ, _, rfl⟩ := toList_instance.mp hsig
    rw [hc, toListCompletions_mem] at hw
    obtain ⟨vs, rfl, rfl⟩ := hw
    have hv' : TyL Dt Δ Ctx.empty [.setv vs] [.set τ] := hv
    cases hv' with
    | cons hV _ =>
      cases hV with
      | set hvs _ => exact .cons (listOf_ty hvs) .nil

theorem add_ok {P : Program} {b : Sym} (hi : P.interp b = addInterp)
    (hc : P.completions b = addCompletions) : BuiltinOk P b addSchema where
  nameFree := nameFree_of_plain (by decide)
  complete := by
    intro vin wout
    rw [hc, addCompletions_mem]
    constructor
    · rintro ⟨m, n, rfl, rfl⟩
      exact ⟨[lit m, lit n, lit (m + n)], by rw [hi]; exact ⟨m, n, rfl⟩, rfl, rfl, rfl⟩
    · rintro ⟨tup, ht, _, hin, hout⟩
      rw [hi] at ht
      obtain ⟨m, n, rfl⟩ := ht
      exact ⟨m, n, hin.symm, hout.symm⟩
  sorted := by
    intro vin _
    rw [hc]
    unfold addCompletions
    split
    · exact List.pairwise_singleton _ _
    · exact List.Pairwise.nil
  typed := by
    intro sig hsig Δ vin wout _ hw
    obtain ⟨s, _, rfl⟩ := hsig
    rw [hc, addCompletions_mem] at hw
    obtain ⟨m, n, rfl, rfl⟩ := hw
    exact .cons (.const .int) .nil

/-- The table of the fixture satisfies (B1)–(B4). -/
theorem fixtureT_builtins_ok : BuiltinsOk Pt := by
  intro b sch hb
  have hb' : tsig b = some sch := hb
  have hi : Pt.interp b = tinterp b := rfl
  have hc : Pt.completions b = tcompletions b := rfl
  unfold tsig at hb'
  unfold tinterp at hi
  unfold tcompletions at hc
  by_cases h1 : b = "ord::lt"
  · rw [ite_eq_left h1] at hb' hi hc
    cases hb'
    exact lt_ok hi hc
  · rw [ite_eq_right h1] at hb' hi hc
    by_cases h2 : b = "set::to_list"
    · rw [ite_eq_left h2] at hb' hi hc
      cases hb'
      exact toList_ok rfl hi hc
    · rw [ite_eq_right h2] at hb' hi hc
      by_cases h3 : b = "int::add"
      · rw [ite_eq_left h3] at hb' hi hc
        cases hb'
        exact add_ok hi hc
      · rw [ite_eq_right h3] at hb'
        cases hb'

end FxT

open Fx FxD FxT

/-! ### R26. A call at an instance with names; the variant at that instance

`len` of §2.6 and the realized query `len(cons(c, nil), n)` in a world with
`c : ch(int)`. The call is at the instance `α ↦ ch(int)`, which is allowed for
an unrestricted parameter. The variant of the second clause has the binders
`(∃h:ch(int)) (∃t:list(ch(int)))` and is well-typed in that world. Wrong:
typing the variant with `α` left in its binders; the branch of S-CALL is then
not typed at all in that world (below). -/
namespace R26

/-- `α ↦ ch(int)` -/
def σc : Inst := fun π => if π = α then .ch int else .param π

/-- the world: `c : ch(int)` -/
def Δc : NCtx := NCtx.empty.ext c (.ch int)
/-- `n : intᵘ` -/
def Γn : Ctx := Ctx.empty.ext n₀ int .u
/-- the arguments of `len(cons(c, nil), n)` -/
def ūc : List Term := [consT (.name c) nilT, .var n₀]

/-- `α ↦ ch(int)` is an instance substitution: `α` is unrestricted. -/
theorem σc_ok : InstSubst Dt σc := by
  intro π hπ
  show (if π = α then Ty.ch int else Ty.param π).NameFree Dt
  rw [ite_eq_right (ne_α hπ)]
  exact Ty.NameFree.param Dt hπ

/-- Control: had the parameter been name-free (`⋄α`), `ch(int)` could not be
put for it. -/
example : ¬ InstSubst Dt (fun π => if π = ⟨0, true⟩ then .ch int else .param π) := by
  intro h
  exact h ⟨0, true⟩ rfl .ch

/-- The query is typed at the instance `α ↦ ch(int)`. -/
theorem query_typed : Query Dt Δc Γn (.user ⟨"len", σc⟩) ūc (Γn.mark [n₀]) := by
  refine ⟨[(.inp, listTy (.ch int)), (.out, int)], ⟨lenSig, rfl, σc_ok, rfl⟩, ?_, rfl⟩
  · refine .cons (cons_ty (.chan rfl) (nil_ty _ _ _)) (fun _ x hx => ?_)
      (.cons (.var (m := .u) rfl) (fun h => by cases h) .nil)
    simp [consT, nilT, Term.vars, Term.varsL] at hx

theorem name_ty {Δ : NCtx} {Γ : Ctx} {n : Name} {τ : Ty} (h : HasTy Dt Δ Γ (.name n) τ) :
    ∃ τ', τ = .ch τ' ∨ τ = .fut τ' ∨ τ = .snd τ' ∨ τ = .rcv τ' := by
  cases h with
  | chan _ => exact ⟨_, Or.inl rfl⟩
  | fut _ => exact ⟨_, Or.inr (Or.inl rfl)⟩
  | sndEnd _ => exact ⟨_, Or.inr (Or.inr (Or.inl rfl))⟩
  | rcvEnd _ => exact ⟨_, Or.inr (Or.inr (Or.inr rfl))⟩

/-- Wrong: the call is not typed with `α` left in place (at the identity
instance): `cons(c, nil)` is not of type `list(α)`. -/
example (Γ' : Ctx) : ¬ Query Dt Δc Γn (.user (.plain "len")) ūc Γ' := by
  rintro ⟨sig, ⟨sig₀, h0, _, rfl⟩, ha, _⟩
  have e : sig₀ = lenSig := by
    have h0' : some lenSig = some sig₀ := h0
    exact (Option.some.inj h0').symm
  subst e
  have ha' : QArgs Dt Δc Γn lenSig ūc := by
    have := Schema.inst_id lenSig
    simp only [Ref.plain] at ha
    rw [this] at ha
    exact ha
  cases ha' with
  | cons h1 _ _ =>
    obtain ⟨τ₀, e, hc, _⟩ := cons_inv h1
    simp only [listTy, Ty.data.injEq, List.cons.injEq, and_true, true_and] at e
    subst e
    obtain ⟨τ', h | h | h | h⟩ := name_ty hc <;> cases h

/-- The variant of the second clause at `α ↦ ch(int)` has the binders
`(∃h:ch(int)) (∃t:list(ch(int)))`. -/
example : ∃ G, lenBody₂.tsubst σc = .ex hv (.ch int) (.ex tv (listTy (.ch int)) G) :=
  ⟨_, rfl⟩

/-- The recursive call in the variant is at `α ↦ ch(int)` as well. -/
theorem inner_ok : InstSubst Dt (Inst.id.comp σc) := fun π hπ => σc_ok π hπ

/-- The variant at `α ↦ ch(int)` is well-typed and well-moded against the
instance `+list(ch(int)) × −int` of the signature, in every world `Δ`, in
particular in `Δc`. -/
theorem variant_typed (Δ : NCtx) :
    PTyped Dt Δ (qparamObl (lenSig.inst σc) [lv, nv]) (qparamCtx (lenSig.inst σc) [lv, nv])
      (lenBody₂.tsubst σc) := by
  have hsig : lenSig.inst σc = [(.inp, listTy (.ch int)), (.out, int)] := rfl
  have hinner : lenSig.inst (Inst.id.comp σc) = [(.inp, listTy (.ch int)), (.out, int)] := rfl
  have hb : lenBody₂.tsubst σc =
      .ex hv (.ch int) (.ex tv (listTy (.ch int))
        (.unify (.var lv) (consT (.var hv) (.var tv))
          (.ex mv int (.call (.user ⟨"len", Inst.id.comp σc⟩) [.var tv, .var mv]
            (.call (.builtin "int::add") [.var mv, lit 1, .var nv] .nil))))) := rfl
  rw [hsig, hb]
  refine .ex rfl (.ex rfl (.unify (τ := listTy (.ch int)) (.var (m := .g) rfl)
    (cons_ty (.var (m := .u) rfl) (.var (m := .u) rfl)) (.ex rfl ?_)))
  refine .call ⟨[(.inp, listTy (.ch int)), (.out, int)], ⟨lenSig, rfl, inner_ok, hinner.symm⟩,
    .cons (.var (m := .g) rfl) (fun _ x hx => ?_) (.cons (.var (m := .u) rfl) (fun h => by cases h) .nil),
    rfl⟩ ?_
  · simp [Term.vars] at hx
    subst hx
    rfl
  refine .call ⟨addSchema, ⟨addSchema, rfl, Inst.id, InstSubst.id Dt, (Schema.inst_id _).symm⟩,
    .cons (.var (m := .g) rfl) (fun _ x hx => ?_)
      (.cons (.const .int) (fun _ x hx => by simp [lit, Term.vars] at hx)
        (.cons (.var (m := .u) rfl) (fun h => by cases h) .nil)), rfl⟩ ?_
  · simp [Term.vars] at hx
    subst hx
    rfl
  refine .nil ?_
  intro x hx
  rcases hx with (((h | h) | h) | h) | h
  · subst h; rfl
  · exact h.elim
  · subst h; rfl
  · subst h; rfl
  · subst h; rfl

/-- In particular the variant is a well-typed pure clause at that instance. -/
example : PureClauseOk Dt (lenSig.inst σc) [lv, nv] (lenBody₂.tsubst σc) where
  arity := rfl
  linear := by decide
  typed := variant_typed NCtx.empty

/-- Wrong: the variant with `α` left in its binders, at the call
`len(cons(c, nil), n)` (S-CALL puts `cons(c, nil)` for `l`), is not typed in
the world, under any context and obligation: `cons(c, nil) : list(ch(int))`
and `cons(h, t) : list(α)` have no common type. -/
example (O : VSet) (Γ : Ctx) (G : Goal) :
    ¬ PTyped Dt Δc O Γ (.ex hv (.param α) (.ex tv (listTy (.param α))
        (.unify (consT (.name c) nilT) (consT (.var hv) (.var tv)) G))) := by
  intro h
  cases h with
  | ex _ h =>
    cases h with
    | ex _ h =>
      cases h with
      | unify h₁ h₂ _ =>
        obtain ⟨τ₀, rfl, hc, _⟩ := cons_inv h₁
        obtain ⟨τ₁, e, hh, _⟩ := cons_inv h₂
        simp only [listTy, Ty.data.injEq, List.cons.injEq, and_true, true_and] at e
        subst e
        obtain ⟨m, hm⟩ := var_ty hh
        have hm' : ((Γ.ext hv (.param α) .u).ext tv (listTy (.param α)) .u) hv =
            some (.param α, .u) := by simp [Ctx.ext, hv, tv]
        rw [hm'] at hm
        cases hm
        obtain ⟨τ', h | h | h | h⟩ := name_ty hc <;> cases h

end R26

/-! ### R27. An integer value on a `rat` channel

The task `⟨(∃q:rat) (q = 4/2) . outq⟨q⟩ . 0, run⟩` with `outq : ch(rat) ∈ Ext`.
The literal `4/2` denotes the integer `2`, which is the term `int 2`: a
rational with denominator 1 has no other term (`Const`, `ConstTy`). After
R-EXISTS and R-UNIFY the process is `outq⟨2⟩ . 0`, and (send) types it
because `2 : rat`. Wrong: integer literals of type `int` only; the typing of
the reduct needs `int 2 : rat`, below. -/
namespace R27

def q : Var := 20
def q' : Var := 21

def Δq : NCtx := NCtx.empty.ext outq (.ch rat)

/-- `(∃q:rat) (q = 4/2) . outq⟨q⟩ . 0` -/
def P : Proc := .ex q rat (.act (.unify (.var q) (lit 2)) (.act (.send (.name outq) (.var q)) .nil))

/-- One value, one term: the rational `4/2` is not a term of type `rat` of its
own, so the value `2` has no trace of the literal it came from. -/
example (Δ : NCtx) (Γ : Ctx) (τ : Ty) : ¬ HasTy Dt Δ Γ (.const (.rat (4 / 2))) τ := by
  intro h
  cases const_ty h with
  | rat hq => exact hq (by decide +kernel)

example : Typed Dt noObl Ctx.empty Δq PCtx.empty P := by
  refine .ex rfl rfl (.unify (τ := rat) (.var (m := .u) rfl) (.const .intRat) ?_)
  refine .send (.chan rfl) (gr_name _ _) (.var (m := .g) rfl) (gr_var rfl) typed_nil

/-- R-EXISTS, then R-UNIFY. -/
example (others : Name → Prop) (Φ : FStore) (M : MBoxes) :
    LStep Pt others Φ M ⟨P, .run⟩ .tau Φ M
      ⟨.act (.unify (.var q') (lit 2)) (.act (.send (.name outq) (.var q')) .nil), .run⟩ ∧
    LStep Pt others Φ M
      ⟨.act (.unify (.var q') (lit 2)) (.act (.send (.name outq) (.var q')) .nil), .run⟩ .tau Φ M
      ⟨.act (.send (.name outq) (lit 2)) .nil, .run⟩ := by
  constructor
  · have := LStep.ex (P := Pt) (others := others) (Φ := Φ) (M := M) (x := q) (τ := rat)
      (Q := .act (.unify (.var q) (lit 2)) (.act (.send (.name outq) (.var q)) .nil)) (x' := q')
      (by decide) (by decide)
    exact this
  · have := LStep.unify (P := Pt) (others := others) (Φ := Φ) (M := M)
      (Q := .act (.send (.name outq) (.var q')) .nil)
      (IsMgu.bind (x := q') (v := lit 2) (by simp [lit, Term.vars]))
    exact this

/-- The reduct is typed, by `2 : rat`. -/
example (Γ : Ctx) : Typed Dt noObl Γ Δq PCtx.empty (.act (.send (.name outq) (lit 2)) .nil) :=
  .send (.chan rfl) (gr_name _ _) (.const .intRat) (gr_const _ _) typed_nil

/-- Wrong: without integer literals of type `rat` the reduct is not typed; its
typing needs exactly `int 2 : rat`. -/
example {O : VSet} {Γ : Ctx} {Pi : PCtx} (h : Typed Dt O Γ Δq Pi (.act (.send (.name outq) (lit 2)) .nil)) :
    Dt.ConstTy (.int 2) (.base .rat) := by
  cases h with
  | send hk _ ht _ _ =>
    cases hk with
    | chan hc =>
      simp [Δq, NCtx.ext] at hc
      subst hc
      exact const_ty ht

end R27

/-! ### R29. The two readings of an integer literal give the same execution

The realized calls `ord::lt(1, 2)` and `set::to_list({1, 2}, l)`, typed at
`int` and at `rat`. Both instances type each call, and the completions are the
same: `()`, and `(cons(1, cons(2, nil)))`, a value of type `list(int)` and of
type `list(rat)`; the completions are a function of the input values alone
(`Program.completions` has no type argument), and so is the S-BUILTIN step.
Wrong: the integer `1` and the rational `1` as different values; the rational
`1` is not a term of any type (below). -/
namespace R29

def l : Var := 40

/-- `l : list(τ)ᵘ` -/
def Γl (τ : Ty) : Ctx := Ctx.empty.ext l (listTy τ) .u

def ūlt : List Term := [lit 1, lit 2]
def ūtl : List Term := [.setv [lit 1, lit 2], .var l]

theorem nf_int : int.NameFree Dt := Ty.NameFree.base Dt .int
theorem nf_rat : rat.NameFree Dt := Ty.NameFree.base Dt .rat

/-- `ord::lt(1, 2)` at `int` and at `rat`. -/
example (Δ : NCtx) (Γ : Ctx) : Query Dt Δ Γ (.builtin "ord::lt") ūlt (Γ.mark []) :=
  ⟨[(.inp, int), (.inp, int)], ⟨ltSchema, rfl, inst0 int, inst0_ok nf_int,
      by simp [ltSchema, Schema.inst, inst0, nfParam]⟩,
    .cons (.const .int) (fun _ => gr_const _ _) (.cons (.const .int) (fun _ => gr_const _ _) .nil),
    rfl⟩

example (Δ : NCtx) (Γ : Ctx) : Query Dt Δ Γ (.builtin "ord::lt") ūlt (Γ.mark []) :=
  ⟨[(.inp, rat), (.inp, rat)], ⟨ltSchema, rfl, inst0 rat, inst0_ok nf_rat,
      by simp [ltSchema, Schema.inst, inst0, nfParam]⟩,
    .cons (.const .intRat) (fun _ => gr_const _ _)
      (.cons (.const .intRat) (fun _ => gr_const _ _) .nil),
    rfl⟩

theorem setv_gr (Γ : Ctx) : Γ.gr (.setv [lit 1, lit 2]) := fun x hx => by
  simp [lit, Term.vars, Term.varsL] at hx

/-- `set::to_list({1, 2}, l)` at `int` and at `rat`. -/
example (Δ : NCtx) :
    Query Dt Δ (Γl int) (.builtin "set::to_list") ūtl ((Γl int).mark [l]) :=
  ⟨[(.inp, .set int), (.out, listTy int)], ⟨toListSchema, rfl, toList_instance.mpr ⟨int, nf_int, rfl⟩⟩,
    .cons (.set (fun v hv => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl <;> exact .const .int) nf_int) (fun _ => setv_gr _)
      (.cons (.var (m := .u) rfl) (fun h => by cases h) .nil),
    rfl⟩

example (Δ : NCtx) :
    Query Dt Δ (Γl rat) (.builtin "set::to_list") ūtl ((Γl rat).mark [l]) :=
  ⟨[(.inp, .set rat), (.out, listTy rat)], ⟨toListSchema, rfl, toList_instance.mpr ⟨rat, nf_rat, rfl⟩⟩,
    .cons (.set (fun v hv => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl <;> exact .const .intRat) nf_rat) (fun _ => setv_gr _)
      (.cons (.var (m := .u) rfl) (fun h => by cases h) .nil),
    rfl⟩

/-- The completions: `()` for `ord::lt(1, 2)`, `(cons(1, cons(2, nil)))` for
`set::to_list({1, 2}, l)`, whichever instance typed the call. -/
example : Pt.completions "ord::lt" [lit 1, lit 2] = [[]] := rfl

example : Pt.completions "set::to_list" [.setv [lit 1, lit 2]] =
    [[consT (lit 1) (consT (lit 2) nilT)]] := rfl

/-- The completion is a value of type `list(int)` and of type `list(rat)`. -/
example (Δ : NCtx) (Γ : Ctx) : HasTy Dt Δ Γ (consT (lit 1) (consT (lit 2) nilT)) (listTy int) :=
  cons_ty (.const .int) (cons_ty (.const .int) (nil_ty _ _ _))

example (Δ : NCtx) (Γ : Ctx) : HasTy Dt Δ Γ (consT (lit 1) (consT (lit 2) nilT)) (listTy rat) :=
  cons_ty (.const .intRat) (cons_ty (.const .intRat) (nil_ty _ _ _))

/-- The S-BUILTIN step of the branch `⟨l, set::to_list({1, 2}, l) . 0⟩`: one
successor, `l = cons(1, cons(2, nil))`; the step has no premise about a type. -/
example : SStep Pt [([.var l], .call (.builtin "set::to_list") ūtl .nil)]
    [([.var l], .unify (.var l) (consT (lit 1) (consT (lit 2) nilT)) .nil)] :=
  SStep.builtin (sch := toListSchema) rfl rfl

/-- Wrong: the rational `1` as a value of its own. It is not a term of any
type; the integer `1` is the only term of the value `1`. -/
example (Δ : NCtx) (Γ : Ctx) (τ : Ty) : ¬ HasTy Dt Δ Γ (.const (.rat 1)) τ := by
  intro h
  cases const_ty h with
  | rat hq => exact hq rfl

end R29

/-! ### R30. Closed types in the processes of a state (§4.1, erratum E1)

`Φ = M = ∅`, no `Ext` (the program `Pd` of `RegressionDyn.lean`), `Δ = ∅`, and
the one task `⟨(νc:⋄α, 1) c(y) . (∃x:⋄α) (x = y) . 0, run⟩`. The task is not
typed in a state of v0.10.1 (`WTC`): the types written in its binders are not
closed. With only "every type in `Δ` is closed" (v0.10) it would be, by (newc),
(recv), (exists) and (unify) at `⋄α`; after R-NEWC every world of closed types
gives `c` a type `ch(τ)` with `τ` closed, (recv) gives `y : τ`, and (unify)
needs `⋄α = τ`. Without any closedness condition the successor is typed, in
the world `c : ch(⋄α)` (below; in general this is Theorem 1 for `WT`,
`theorem1'`). -/
namespace R30

/-- the name-free parameter `⋄α` -/
def nα : TParam := ⟨0, true⟩
def y : Var := 50
def x : Var := 51
def i₀ : Ident := 0

/-- `c(y) . (∃x:⋄α) (x = y) . 0` -/
def Q : Proc := .act (.recv (.name c) y) (.ex x (.param nα) (.act (.unify (.var x) (.var y)) .nil))
/-- `(νc:⋄α, 1) c(y) . (∃x:⋄α) (x = y) . 0` -/
def P₃₀ : Proc := .newc c (.param nα) 1 Q

/-- `⟨∅, ∅, {⟨P₃₀, run⟩}⟩` -/
def S : State := ⟨fun _ => none, fun _ => none, setAt (fun _ => none) i₀ (some ⟨P₃₀, .run⟩)⟩
/-- the state after R-NEWC -/
def S' : State :=
  ⟨fun _ => none, setAt (fun _ => none) c (some ([], 1)), setAt S.T i₀ (some ⟨Q, .run⟩)⟩

theorem typed : Typed Dd VSet.empty Ctx.empty NCtx.empty PCtx.empty P₃₀ :=
  .newc rfl (.recv (.chan rfl) (gr_name _ _) rfl rfl (fun _ _ h => by cases h)
    (.ex rfl rfl (.unify (.var (m := .u) rfl) (.var (m := .g) rfl) typed_nil)))

/-- With only "every type in `Δ` is closed" (v0.10), the state is well-typed
under `Δ = ∅`. -/
theorem wt : WT Pd NCtx.empty S ∧ NCtx.empty.Closed := by
  refine ⟨⟨fun _ => PCtx.empty, ?_⟩, fun n τ h => by cases h⟩
  constructor
  · exact ⟨[], fun n hn => absurd rfl hn⟩
  · exact ⟨[], fun n hn => absurd rfl hn⟩
  · refine ⟨[i₀], fun n hn => ?_⟩
    by_cases hni : n = i₀
    · exact List.mem_singleton.mpr hni
    · have hn' : setAt (fun _ => (none : Option Task)) i₀ (some ⟨P₃₀, .run⟩) n ≠ none := hn
      rw [setAt_other _ _ hni] at hn'
      exact absurd rfl hn'
  · intro n
    constructor
    · intro hn
      exact absurd rfl hn
    · intro hn
      rcases hn with hn | hn | hn
      · exact absurd rfl hn
      · exact absurd rfl hn
      · exact absurd rfl hn
  · exact fun n hn => absurd rfl hn
  · intro n σ hn
    cases hn
  · intro φ f hφ
    cases hφ
  · intro c q κ hc
    cases hc
  · intro n t hn
    have hn' : setAt (fun _ => (none : Option Task)) i₀ (some ⟨P₃₀, .run⟩) n = some t := hn
    by_cases hni : n = i₀
    · rw [hni, setAt_same] at hn'
      rw [← Option.some.inj hn']
      refine ⟨⟨Ctx.empty, fun x τ m hx => (by cases hx), typed⟩, trivial, fun Ξ A e => ?_⟩
      have e' : Status.run = Status.srch Ξ A := e
      cases e'
    · rw [setAt_other _ _ hni] at hn'
      cases hn'
  · exact fun n hn w => rfl
  · exact fun n₁ n₂ w _ _ => rfl
  · intro w τ
    constructor
    · rintro ⟨n, hn⟩
      cases hn
    · rintro ⟨φ, _, hΦ, _⟩
      cases hΦ

/-- In v0.10.1 the state is not well-typed under any world: the types written
in the binders of its task are not closed. -/
theorem not_wtc (Δ : NCtx) : ¬ WTC Pd Δ S := by
  intro h
  have hc : P₃₀.TClosed := h.tclosed i₀ ⟨P₃₀, .run⟩ rfl
  have h1 : (Ty.param nα).params = [] := hc.1
  cases h1

/-- R-NEWC. -/
theorem step : Step Pd S .tau (some S') := by
  refine .task (.local (i := i₀) (t := ⟨P₃₀, .run⟩) rfl (.newc ⟨rfl, rfl, rfl⟩ ?_))
  rintro ⟨j, tj, hj, hT, -⟩
  have hT' : setAt (fun _ => (none : Option Task)) i₀ (some ⟨P₃₀, .run⟩) j = some tj := hT
  rw [setAt_other _ _ hj] at hT'
  cases hT'

/-- After R-NEWC no world of closed types types the task, under any context:
(recv) gives `y` the payload type `τ` of `c`, which is closed, and (unify)
needs `⋄α = τ`. -/
theorem not_typed_closed {O : VSet} {Γ : Ctx} {Δ' : NCtx} {Pi : PCtx} (hΔ : Δ'.Closed) :
    ¬ Typed Dd O Γ Δ' Pi Q := by
  intro h
  have h' : Typed Dd O Γ Δ' Pi (.act (.recv (.name c) y)
      (.ex x (.param nα) (.act (.unify (.var x) (.var y)) .nil))) := h
  cases h' with
  | @recv _ _ _ _ _ τ _ hk _ _ _ _ hR =>
    cases hk with
    | chan hc =>
      cases hR with
      | ex _ _ hU =>
        cases hU with
        | unify h₁ h₂ _ =>
          obtain ⟨m₁, e₁⟩ := var_ty h₁
          obtain ⟨m₂, e₂⟩ := var_ty h₂
          have e₁' : ((Γ.ext y τ .g).ext x (.param nα) .u) x = some (.param nα, .u) := by
            simp [Ctx.ext]
          have e₂' : ((Γ.ext y τ .g).ext x (.param nα) .u) y = some (τ, .g) := by
            simp [Ctx.ext, x, y]
          rw [e₁'] at e₁
          rw [e₂'] at e₂
          cases e₁
          cases e₂
          have h1 : (Ty.ch (.param nα)).params = [] := hΔ c _ hc
          cases h1

/-- Hence no world of closed types types the successor state. -/
theorem not_wt_closed (Δ' : NCtx) (hΔ : Δ'.Closed) : ¬ WT Pd Δ' S' := by
  rintro ⟨Pis, h⟩
  obtain ⟨Γ, _, hQ⟩ := (h.tasks i₀ ⟨Q, .run⟩ rfl).proc
  exact not_typed_closed hΔ hQ

/-- Without the closedness of `Δ` the successor's task is typed, in the world
`c : ch(⋄α)`. -/
example : Typed Dd VSet.empty Ctx.empty (NCtx.empty.ext c (.ch (.param nα))) PCtx.empty Q :=
  .recv (.chan rfl) (gr_name _ _) rfl rfl (fun _ _ h => by cases h)
    (.ex rfl rfl (.unify (.var (m := .u) rfl) (.var (m := .g) rfl) typed_nil))

end R30

end StreamLog
