/-
StreamLog v0.13.12, §3.6: **the definition of a flat predicate, in the words of the
specification**.

`FlatFor` (`Extension.lean`) says of the GPU-eligible predicates what the finiteness of their
extensions needs (Lemma 7(a)): the numbering of the groups, and that a recursive group creates no
value. This file states the definition itself: the row types, the relation positions, the seven
forms of goals of a flat clause with the row patterns of `member`, and where the forms that create
values may occur.

* `Ty.IsEnum`, `Ty.IsRecord`, `Ty.IsRow`: enumerations, record types and row types.
* `Decls.FlatCall`, `Decls.FlatTest`, `Decls.FlatMember`, `Decls.FlatComputing`: the atoms of the
  forms 2 to 5; `Goal.FlatBody`: the seven forms.
* `Flat36`: `root` and what is reachable from it are flat.
* `Flat36.flatFor`: such a predicate satisfies `FlatFor`. `Eligible.flat36`: a predicate that is
  eligible in v0.11 is flat.

Readings. `ρ` numbers the groups (§1.9) in an order in which each comes after those it uses, as in
`FlatFor`; a finite program has such a numbering. "Whose types, at the instance of the call, are
all base types" is asked of the schema: in the table of §1.8 a built-in with an output and a type
parameter has a position of a type `set(·)`, so the two agree. A row type is name-free by the
sentence of §3.6 that says so (in `set(ρ)` it has to be, §1.2): that is a conjunct of `Ty.IsRow`,
because `δ(ch(int))` is an enumeration by the wording if `δ` has constants only. The clauses of a
table are equations between a parameter and a constant (§1.6), hence of form 1.
-/
import StreamLog.Extension
import StreamLog.Builtin

namespace StreamLog

/-! ### Row types -/

/-- A base type (§1.2). -/
def Ty.IsBase (τ : Ty) : Prop := ∃ b, τ = .base b

/-- An **enumeration** (§3.6): a data type all of whose constructors are constants (a constant
that is declared as a constructor has no arguments, `Term.ConstLike`). -/
def Ty.IsEnum (D : Decls) (τ : Ty) : Prop :=
  ∃ δ targs, τ = .data δ targs ∧ ∀ g τs, D.conSig g = some (τs, δ) → τs = []

/-- A **record type** (§3.6): an instance of a data type each of whose constructors is a constant
or takes arguments of base types and enumerations only. -/
def Ty.IsRecord (D : Decls) (τ : Ty) : Prop :=
  ∃ δ targs, τ = .data δ targs ∧
    ∀ g τs, D.ConInst g τs δ targs → ∀ τ', τ' ∈ τs → τ'.IsBase ∨ τ'.IsEnum D

/-- A **row type** (§3.6): a closed type that is a base type, an enumeration or a record type.
Row types are name-free. -/
def Ty.IsRow (D : Decls) (τ : Ty) : Prop :=
  τ.Closed ∧ τ.NameFree D ∧ (τ.IsBase ∨ τ.IsEnum D ∨ τ.IsRecord D)

/-! ### The seven forms -/

/-- Form 2: a call in which every relation position holds a relation parameter of the clause and
every other position a simple term. -/
def Decls.FlatCall (D : Decls) (rel : List Var) (r : Ref) (ū : List Term) : Prop :=
  ∃ sig, D.predSig r.sym = some sig ∧
    (∀ u, u ∈ pick .inp (sig.map Prod.fst) ū → ∃ x, x ∈ rel ∧ u = .var x) ∧
    (∀ u, u ∈ pick .out (sig.map Prod.fst) ū → u.Simple rel)

/-- Form 3: a call of a test (§1.8) whose arguments are simple terms. -/
def Decls.FlatTest (D : Decls) (rel : List Var) (b : Sym) (ū : List Term) : Prop :=
  (∃ sch, D.builtinSig b = some sch ∧ ∀ e, e ∈ sch → e.1 = .inp) ∧ ∀ u, u ∈ ū → u.Simple rel

/-- A **row pattern** (§3.6) for the element type `τ`: a simple term if `τ` is a base type or an
enumeration; a constant, or a constructor applied to simple terms, if it is a record type. -/
def Term.RowPattern (D : Decls) (rel : List Var) (τ : Ty) (t : Term) : Prop :=
  ((τ.IsBase ∨ τ.IsEnum D) ∧ t.Simple rel) ∨
  (τ.IsRecord D ∧ (t.ConstLike ∨ ∃ g ts, t = .con g ts ∧ ∀ u, u ∈ ts → u.Simple rel))

/-- The parameter `s` of the clause head `ys` is a relation parameter with the element type `τ`. -/
def RelParam (sig : List (IO × Ty)) (ys : List Var) (s : Var) (τ : Ty) : Prop :=
  ((.inp, .set τ), s) ∈ sig.zip ys

/-- Form 4: `member(t, s)`, where `s` is a relation parameter and `t` is a row pattern. -/
def Decls.FlatMember (D : Decls) (sig : List (IO × Ty)) (ys : List Var) (b : Sym)
    (ū : List Term) : Prop :=
  b = "member" ∧ D.builtinSig b = some memberSchema ∧
    ∃ t s τ, ū = [t, .var s] ∧ RelParam sig ys s τ ∧ t.RowPattern D (relParams sig ys) τ

/-- A **computing built-in** (§3.6): one other than `member` that has an output and whose types
are all base types. -/
def Decls.Computing (D : Decls) (b : Sym) : Prop :=
  b ≠ "member" ∧ ∃ sch, D.builtinSig b = some sch ∧ (∃ e, e ∈ sch ∧ e.1 = .out) ∧
    ∀ e, e ∈ sch → e.2.IsBase

/-- Form 5: a call of a computing built-in whose arguments are simple terms. -/
def Decls.FlatComputing (D : Decls) (rel : List Var) (b : Sym) (ū : List Term) : Prop :=
  D.Computing b ∧ ∀ u, u ∈ ū → u.Simple rel

/-- An atom of one of the forms 2 to 5. -/
def Decls.FlatAtom (D : Decls) (sig : List (IO × Ty)) (ys : List Var) :
    PredSym → List Term → Prop
  | .user r, ū => D.FlatCall (relParams sig ys) r ū
  | .builtin b, ū => D.FlatTest (relParams sig ys) b ū ∨ D.FlatMember sig ys b ū ∨
      D.FlatComputing (relParams sig ys) b ū

/-- An atom of one of the forms 2 and 4. -/
def Decls.FlatSource (D : Decls) (sig : List (IO × Ty)) (ys : List Var) :
    PredSym → List Term → Prop
  | .user r, ū => D.FlatCall (relParams sig ys) r ū
  | .builtin b, ū => D.FlatMember sig ys b ū

/-- **The goals of a flat clause** (§3.6) with the head `ys` of a predicate with the signature
`sig`: 1. `∃`, and equations between simple terms; 2 to 5. the calls of `FlatAtom`; 6. a negated
call of such an atom; 7. an aggregate whose atom is of the form 2 or 4 and whose destination is a
simple term. -/
def Goal.FlatBody (D : Decls) (sig : List (IO × Ty)) (ys : List Var) : Goal → Prop
  | .nil => True
  | .unify t₁ t₂ G =>
      t₁.Simple (relParams sig ys) ∧ t₂.Simple (relParams sig ys) ∧ G.FlatBody D sig ys
  | .ex _ _ G => G.FlatBody D sig ys
  | .call q ū G => D.FlatAtom sig ys q ū ∧ G.FlatBody D sig ys
  | .neg q ū G => D.FlatAtom sig ys q ū ∧ G.FlatBody D sig ys
  | .agg _ d _ q ū G =>
      D.FlatSource sig ys q ū ∧ d.Simple (relParams sig ys) ∧ G.FlatBody D sig ys

/-- No goal is of a form that **creates values** (§3.6): 5 or 7. -/
def Goal.NoValues (D : Decls) : Goal → Prop
  | .nil => True
  | .unify _ _ G => G.NoValues D
  | .ex _ _ G => G.NoValues D
  | .call (.user _) _ G => G.NoValues D
  | .call (.builtin b) _ G => ¬ D.Computing b ∧ G.NoValues D
  | .neg _ _ G => G.NoValues D
  | .agg _ _ _ _ _ _ => False

/-- **`root` is GPU-eligible** (§3.6): it and every predicate reachable from it are flat. `ρ`
numbers the groups of the program (§1.9) in an order in which each comes after those it uses.

* `sig`: the signature is closed, and each `+` position is a relation position: its type is
  `set(τ)` for a row type `τ`;
* `plain`: a call of a predicate without type parameters is at its only instance;
* `forms`: each clause is built from the seven forms;
* `rank`: a clause uses predicates of its own group and of earlier ones;
* `values`: the forms 5 and 7 occur only in the clauses of a predicate whose group is not
  recursive. -/
structure Flat36 (D : Decls) (cls : Sym → List (List Var × Goal)) (ρ : Sym → Nat)
    (root : Sym) : Prop where
  sig : ∀ q, PReach cls root q → ∃ sig, D.predSig q = some sig ∧ ∀ e, e ∈ sig →
    e.2.Closed ∧ (e.1 = .inp → ∃ τ, e.2 = .set τ ∧ τ.IsRow D)
  plain : ∀ q, PReach cls root q → ∀ c, c ∈ cls q → c.2.AllCalls (fun r => r.inst = Inst.id)
  forms : ∀ q sig, PReach cls root q → D.predSig q = some sig → ∀ c, c ∈ cls q →
    c.2.FlatBody D sig c.1
  rank : ∀ q, PReach cls root q → ∀ c, c ∈ cls q → ∀ q', c.2.Calls q' → ρ q' ≤ ρ q
  values : ∀ q, PReach cls root q →
    (∀ c, c ∈ cls q → ∀ q', c.2.Calls q' → ρ q' < ρ q) ∨
    (∀ q', PReach cls root q' → ρ q' = ρ q → ∀ c, c ∈ cls q' → c.2.NoValues D)

/-! ### What follows from the definition -/

theorem mem_relParams : ∀ {sig : List (IO × Ty)} {ys : List Var} {e : IO × Ty} {y : Var},
    (e, y) ∈ sig.zip ys → e.1 = .inp → y ∈ relParams sig ys
  | [], _, _, _, h, _ => by simp at h
  | _ :: _, [], _, _, h, _ => by simp at h
  | (m, τ) :: sig, y' :: ys, e, y, h, hio => by
    simp only [List.zip_cons_cons, List.mem_cons, Prod.mk.injEq] at h
    unfold relParams
    simp only [List.map_cons, pick]
    rcases h with ⟨rfl, rfl⟩ | h
    · simp only at hio
      simp [hio]
    · have ih := mem_relParams h hio
      unfold relParams at ih
      split
      · exact List.mem_cons_of_mem _ ih
      · exact ih

/-- A flat clause without the forms 5 and 7 creates no value in the sense of `FlatFor`. -/
theorem Goal.FlatBody.noCreate {D : Decls} {sig : List (IO × Ty)} {ys : List Var} :
    ∀ {G : Goal}, G.FlatBody D sig ys → G.NoValues D → G.NoCreate D (relParams sig ys)
  | .nil, _, _ => trivial
  | .unify _ _ G, h, hv => ⟨h.1, h.2.1, Goal.FlatBody.noCreate (G := G) h.2.2 hv⟩
  | .ex _ _ G, h, hv => Goal.FlatBody.noCreate (G := G) h hv
  | .neg _ _ G, h, hv => Goal.FlatBody.noCreate (G := G) h.2 hv
  | .agg _ _ _ _ _ _, _, hv => hv.elim
  | .call (.user _) _ G, h, hv => by
    refine ⟨fun sig' hs => ?_, Goal.FlatBody.noCreate (G := G) h.2 hv⟩
    obtain ⟨sig'', hs', hin, hout⟩ := h.1
    rw [hs] at hs'
    cases hs'
    exact ⟨hin, hout⟩
  | .call (.builtin b) ū G, h, hv => by
    refine ⟨fun sch hsch => ?_, Goal.FlatBody.noCreate (G := G) h.2 hv.2⟩
    rcases h.1 with ⟨⟨sch', hs', hinp⟩, _⟩ | ⟨_, hs', t, s, τ, rfl, hs, _⟩ | hc
    · rw [hsch] at hs'
      cases hs'
      refine .inl (pick_eq_nil ū (fun m' hm => ?_))
      obtain ⟨e, he, rfl⟩ := List.mem_map.1 hm
      rw [hinp e he]; decide
    · rw [hsch] at hs'
      cases hs'
      refine .inr (fun u hu => ⟨s, mem_relParams hs rfl, ?_⟩)
      simpa [memberSchema, Schema.modes, pick] using hu
    · exact absurd hc.1 hv.1

/-- **A flat predicate satisfies `FlatFor`**, so its extension is finite (`flat_finite`). -/
theorem Flat36.flatFor {D : Decls} {cls : Sym → List (List Var × Goal)} {ρ : Sym → Nat}
    {root : Sym} (F : Flat36 D cls ρ root) : FlatFor D cls ρ root where
  sig := fun q hq => by
    obtain ⟨sig, hs, h⟩ := F.sig q hq
    exact ⟨sig, hs, fun e he => (h e he).1⟩
  plain := F.plain
  rank := F.rank
  groups := fun q hq => (F.values q hq).imp id fun h q' sig hq' hρ hs c hc =>
    (F.forms q' sig hq' hs c hc).noCreate (h q' hq' hρ c hc)

/-! ### The eligible predicates of v0.11 -/

theorem Goal.flatBody_of_v11 {D : Decls} {sig : List (IO × Ty)} {ys : List Var}
    (hrel : relParams sig ys = []) : ∀ {G : Goal}, G.Positive →
    (∀ t, G.Terms t → (∃ x, t = .var x) ∨ t.ConstLike) →
    (∀ b, G.Builtins b → ∃ sch, D.builtinSig b = some sch ∧ ∀ e, e ∈ sch → e.1 = .inp) →
    (∀ q, G.Calls q → ∃ sig, D.predSig q = some sig ∧ ∀ e, e ∈ sig → e.1 = .out) →
    G.FlatBody D sig ys ∧ G.NoValues D
  | .nil, _, _, _, _ => ⟨trivial, trivial⟩
  | .unify t₁ t₂ G, hp, ht, hb, hc => by
    have simple : ∀ t : Term, (∃ x, t = .var x) ∨ t.ConstLike → t.Simple (relParams sig ys) := by
      intro t h
      rw [hrel]
      exact h.imp (fun ⟨x, e⟩ => ⟨x, e, List.not_mem_nil⟩) id
    have ih := Goal.flatBody_of_v11 hrel (G := G) hp (fun t h => ht t (.inr (.inr h))) hb hc
    exact ⟨⟨simple _ (ht _ (.inl rfl)), simple _ (ht _ (.inr (.inl rfl))), ih.1⟩, ih.2⟩
  | .call (.user r) ū G, hp, ht, hb, hc => by
    have ih := Goal.flatBody_of_v11 hrel (G := G) hp (fun t h => ht t (.inr h)) hb
      (fun q h => hc q (.inr h))
    obtain ⟨sig', hs', hout⟩ := hc r.sym (.inl rfl)
    refine ⟨⟨⟨sig', hs', fun u hu => ?_, fun u hu => ?_⟩, ih.1⟩, ih.2⟩
    · rw [pick_eq_nil ū (fun m' hm => by
        obtain ⟨e, he, rfl⟩ := List.mem_map.1 hm
        rw [hout e he]; decide)] at hu
      cases hu
    · rw [hrel]
      exact (ht u (.inl (mem_of_mem_pick hu))).imp (fun ⟨x, e⟩ => ⟨x, e, List.not_mem_nil⟩) id
  | .call (.builtin b) ū G, hp, ht, hb, hc => by
    have ih := Goal.flatBody_of_v11 hrel (G := G) hp (fun t h => ht t (.inr h))
      (fun b' h => hb b' (.inr h)) hc
    obtain ⟨sch, hs, hinp⟩ := hb b (.inl rfl)
    refine ⟨⟨.inl ⟨⟨sch, hs, hinp⟩, fun u hu => ?_⟩, ih.1⟩, fun hcomp => ?_, ih.2⟩
    · rw [hrel]
      exact (ht u (.inl hu)).imp (fun ⟨x, e⟩ => ⟨x, e, List.not_mem_nil⟩) id
    · obtain ⟨_, sch', hs', ⟨e, he, ho⟩, _⟩ := hcomp
      rw [hs] at hs'
      cases hs'
      rw [hinp e he] at ho
      cases ho
  | .ex _ _ G, hp, ht, hb, hc => Goal.flatBody_of_v11 hrel (G := G) hp ht hb hc
  | .neg _ _ _, hp, _, _, _ => hp.elim
  | .agg _ _ _ _ _ _, hp, _, _, _ => hp.elim

/-- **A predicate that is eligible in v0.11 is flat** (§3.6), with no relation position and with
goals of the forms 1 to 3 only. -/
theorem Eligible.flat36 {P : Program} {cls : Sym → List (List Var × Goal)} {root : Sym}
    (he : Eligible P cls root)
    (hpl : ∀ q, PReach cls root q → ∀ c, c ∈ cls q → c.2.AllCalls (fun r => r.inst = Inst.id)) :
    Flat36 P.D cls (fun _ => 0) root := by
  have key : ∀ q sig, PReach cls root q → P.D.predSig q = some sig → ∀ c, c ∈ cls q →
      c.2.FlatBody P.D sig c.1 ∧ c.2.NoValues P.D := by
    intro q sig hq hs c hc
    have hrel : relParams sig c.1 = [] := by
      obtain ⟨sig', hs', h⟩ := he.outs q hq
      rw [hs] at hs'
      cases hs'
      exact pick_eq_nil c.1 (fun m' hm => by
        obtain ⟨e, hm', rfl⟩ := List.mem_map.1 hm
        rw [(h e hm').1]; decide)
    refine Goal.flatBody_of_v11 hrel (he.positive q hq c hc) (he.terms q hq c hc)
      (he.tests q hq c hc) (fun q'' hcall => ?_)
    obtain ⟨sig', hs', h⟩ := he.outs q'' (.step hq hc hcall)
    exact ⟨sig', hs', fun e hm => (h e hm).1⟩
  exact
    { sig := fun q hq => by
        obtain ⟨sig, hs, h⟩ := he.outs q hq
        exact ⟨sig, hs, fun e hm => ⟨(h e hm).2, fun hio => by rw [(h e hm).1] at hio; cases hio⟩⟩
      plain := hpl
      forms := fun q sig hq hs c hc => (key q sig hq hs c hc).1
      rank := fun _ _ _ _ _ _ => Nat.le_refl _
      values := fun _ _ => .inr fun q' hq' _ c hc => by
        obtain ⟨sig, hs, _⟩ := he.outs q' hq'
        exact (key q' sig hq' hs c hc).2 }

end StreamLog
