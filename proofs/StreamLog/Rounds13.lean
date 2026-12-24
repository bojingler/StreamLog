/-
StreamLog v0.13.12, §3.6 and §4.2: **Lemma 7(a), the rounds**. The immediate-consequence operator
`T_C` of one component of the relation instances, iterated from the empty set, reaches its least
fixpoint after finitely many rounds, and that fixpoint holds the atoms of the perfect model.
`Evaluation13.lean` takes the components one after the other and comes to `ext(p)(V̄)`.

* `RInst`: a **relation instance** `q[W̄]`; `Decls.instOf`: the instance that an atom belongs to.
  An atom `q[W̄](ō)` is kept as `q` with all its arguments, `W̄` at the `+` positions.
* `Uses`: `q[W̄]` *uses* `q'[W̄']`, by an atom of a clause of `q` in a call, a negated call or an
  aggregate, its relation arguments taken at `W̄`.
* `Goal.BodyIn`: every goal of `Gγ` holds, with the calls of the component read in `I`, and all
  other atoms, the negated ones and those of aggregates among them, in `E`.
* `Conseq`: `T_C`, for given `E`; `rounds`: `T_C` applied `n` times to the empty set.
* `rounds_mono`, `rounds_least`: the rounds grow, and stay in every set closed under `T_C`; so a
  round that adds nothing is `lfp(T_C)` (`rounds_lfp`).
* `conseq_sound`, `conseq_complete`: if `E` holds the atoms of the model at the instances that `C`
  uses outside `C`, the atoms of the model at the instances of `C` are closed under `T_C`, and are
  contained in every set closed under it: they are `lfp(T_C)`.
* `rounds_stable`: after finitely many rounds nothing is new.

The program satisfies `Program.Standing13`. Of the definition of *flat* (§3.6, `Flat36`) the rounds
need, beyond what finiteness needs, that an atom of a clause has relation parameters of the clause
at its relation positions (forms 2, 6 and 7): `RelFlat`, by `Program.Standing13.relFlat`. Without it
the relation arguments of an atom are not known before the clause is evaluated, and `Inst(p[V̄])` is
not defined (`RegressionRounds13.lean`). What has `Program.Core13` as its hypothesis does not need
it.

Reading: the tuples `S` of an aggregate range over all terms, as in `Program.TupleIn`; the modes
make them values of the types `τ̄`.
-/
import StreamLog.InstInv13

namespace StreamLog

/-! ### Relation instances -/

/-- A **relation instance** `q[W̄]` (§3.6): a predicate with values for its relation positions. -/
abbrev RInst := Sym × List Term

/-- A set of ground atoms `q(ā)`, `ā` all the arguments, those at the relation positions
included. -/
abbrev AtomSet := Sym → List Term → Prop

/-- A set of atoms as an interpretation: an eligible predicate has no type parameters, so the
instance that a call records says nothing. -/
def asInterp (A : AtomSet) : Interp := fun r vs => A r.sym vs

/-- The arguments of an atom of `q` at the `+` positions. -/
def Decls.relArgs (D : Decls) (q : Sym) (vs : List Term) : List Term :=
  match D.predSig q with
  | some sig => pick .inp (sig.map Prod.fst) vs
  | none => []

/-- The relation instance of an atom. -/
def Decls.instOf (D : Decls) (q : Sym) (vs : List Term) : RInst := (q, D.relArgs q vs)

/-- `r(ū)` is an atom of the goal, in a call, a negated call or an aggregate. -/
def Goal.Atom : Goal → Ref → List Term → Prop
  | .nil, _, _ => False
  | .unify _ _ G, r, a => G.Atom r a
  | .call p ū G, r, a => (p = .user r ∧ ū = a) ∨ G.Atom r a
  | .ex _ _ G, r, a => G.Atom r a
  | .neg p ū G, r, a => (p = .user r ∧ ū = a) ∨ G.Atom r a
  | .agg _ _ _ p ū G, r, a => (p = .user r ∧ ū = a) ∨ G.Atom r a

/-- **`x` uses `y`** (§3.6): a clause of the predicate of `x` contains an atom of the predicate of
`y` whose relation arguments become those of `y` when the relation parameters of the clause are
replaced by those of `x`. -/
def Uses (P : Program) (cls : Sym → List (List Var × Goal)) (x y : RInst) : Prop :=
  ∃ sig c r ū, P.D.predSig x.1 = some sig ∧ c ∈ cls x.1 ∧ c.2.Atom r ū ∧ y.1 = r.sym ∧
    y.2 = P.D.relArgs r.sym (Term.substL (Subst.zip (relParams sig c.1) x.2) ū)

/-- **The relation arguments of an atom are relation parameters of its clause** (§3.6, forms 2, 6
and 7), in every clause of a predicate reachable from `root`. -/
def RelFlat (D : Decls) (cls : Sym → List (List Var × Goal)) (root : Sym) : Prop :=
  ∀ q, PReach cls root q → ∀ sig c r ū, D.predSig q = some sig → c ∈ cls q → c.2.Atom r ū →
    ∀ u, u ∈ D.relArgs r.sym ū → ∃ y, y ∈ relParams sig c.1 ∧ u = .var y

theorem Goal.FlatBody.atom {D : Decls} {sig : List (IO × Ty)} {ys : List Var} {r : Ref}
    {ū : List Term} : ∀ {G : Goal}, G.FlatBody D sig ys → G.Atom r ū →
      D.FlatCall (relParams sig ys) r ū
  | .nil, _, h => h.elim
  | .unify _ _ G, hG, h => Goal.FlatBody.atom (G := G) hG.2.2 h
  | .ex _ _ G, hG, h => Goal.FlatBody.atom (G := G) hG h
  | .call _ _ G, hG, h => by
    rcases h with ⟨rfl, rfl⟩ | h
    · exact hG.1
    · exact Goal.FlatBody.atom (G := G) hG.2 h
  | .neg _ _ G, hG, h => by
    rcases h with ⟨rfl, rfl⟩ | h
    · exact hG.1
    · exact Goal.FlatBody.atom (G := G) hG.2 h
  | .agg _ _ _ _ _ G, hG, h => by
    rcases h with ⟨rfl, rfl⟩ | h
    · exact hG.1
    · exact Goal.FlatBody.atom (G := G) hG.2.2 h

/-- The form 2 of the goals of a flat clause, in a call, a negated call or an aggregate (§3.6). -/
theorem Flat36.relFlat {D : Decls} {cls : Sym → List (List Var × Goal)} {ρ : Sym → Nat}
    {root : Sym} (F : Flat36 D cls ρ root) : RelFlat D cls root := by
  intro q hq sig c r ū hsig hc ha u hu
  obtain ⟨sig', hs', hin, _⟩ := (F.forms q sig hq hsig c hc).atom ha
  unfold Decls.relArgs at hu
  rw [hs'] at hu
  exact hin u hu

theorem Program.Standing13.relFlat {P : Program} {cls : Sym → List (List Var × Goal)}
    {ℓ : Sym → Nat} (h : P.Standing13 cls ℓ) {p : Sym} (he : P.D.gpuEligible p) :
    RelFlat P.D cls p := by
  obtain ⟨_, F⟩ := h.eligible p he
  exact F.relFlat

/-- The relation arguments of `x` are values of the types of the relation positions, without
names: values of the empty world. -/
def RInst.Typed (D : Decls) (x : RInst) : Prop :=
  ∃ sig, D.predSig x.1 = some sig ∧
    TyL D NCtx.empty Ctx.empty x.2 (pick .inp (sig.map Prod.fst) (sig.map Prod.snd))

/-! ### The immediate-consequence operator of a component -/

/-- **Every goal of `Gγ` holds** (§3.6): an equation between identical values; a call of an
instance of the component `C` if its atom is in `I`, of another one if it is in `E`; a built-in in
`⟦b⟧`; a negated call if its atom is not in `E` (or `⟦b⟧`); an aggregate if `agg(S)` is the
destination, for the finite set `S` of the tuples at which its atom is in `E` (or `⟦b⟧`). The
`∃`-variables have values of their types that contain no name. -/
def Goal.BodyIn (P : Program) (C : RInst → Prop) (E I : AtomSet) : Goal → Subst → Prop
  | .nil, _ => True
  | .unify t₁ t₂ G, σ => t₁.subst σ = t₂.subst σ ∧ G.BodyIn P C E I σ
  | .ex x τ G, σ => ∃ v, WVal P NCtx.empty τ v ∧ G.BodyIn P C E I (σ.upd x v)
  | .call (.user r) ū G, σ =>
      ((C (P.D.instOf r.sym (Term.substL σ ū)) ∧ I r.sym (Term.substL σ ū)) ∨
        (¬ C (P.D.instOf r.sym (Term.substL σ ū)) ∧ E r.sym (Term.substL σ ū))) ∧
      G.BodyIn P C E I σ
  | .call (.builtin b) ū G, σ =>
      (∃ sch, P.D.builtinSig b = some sch ∧ P.Completes b sch
        (pick .inp sch.modes (Term.substL σ ū)) (pick .out sch.modes (Term.substL σ ū))) ∧
      G.BodyIn P C E I σ
  | .neg q ū G, σ => (P.withModel (asInterp E)).NegHolds σ q ū ∧ G.BodyIn P C E I σ
  | .agg k d zs q ū G, σ =>
      (P.withModel (asInterp E)).AggHolds σ k d zs q ū ∧ G.BodyIn P C E I σ

/-- **`T_C(I)`** (§3.6) for a component `C`, over the atoms `E` of the components before it: the
heads, at instances of `C`, of the clause instances whose variables have name-free values of their
types and whose bodies hold. -/
def Conseq (P : Program) (cls : Sym → List (List Var × Goal)) (C : RInst → Prop)
    (E I : AtomSet) : AtomSet := fun q vs =>
  C (P.D.instOf q vs) ∧ ∃ sig c σ, P.D.predSig q = some sig ∧ c ∈ cls q ∧ c.1.map σ.app = vs ∧
    TyL P.D NCtx.empty Ctx.empty vs (sig.map Prod.snd) ∧ c.2.BodyIn P C E I σ

/-- `T_C` applied `n` times to the empty set. -/
def rounds (P : Program) (cls : Sym → List (List Var × Goal)) (C : RInst → Prop)
    (E : AtomSet) : Nat → AtomSet
  | 0 => fun _ _ => False
  | n + 1 => Conseq P cls C E (rounds P cls C E n)

section Mono

variable {P : Program} {cls : Sym → List (List Var × Goal)} {C : RInst → Prop} {E I I' : AtomSet}

theorem Goal.BodyIn.mono (hI : ∀ q vs, I q vs → I' q vs) :
    ∀ {G : Goal} {σ : Subst}, G.BodyIn P C E I σ → G.BodyIn P C E I' σ
  | .nil, _, _ => trivial
  | .unify _ _ G, _, h => ⟨h.1, Goal.BodyIn.mono hI (G := G) h.2⟩
  | .ex _ _ G, _, ⟨v, hv, h⟩ => ⟨v, hv, Goal.BodyIn.mono hI (G := G) h⟩
  | .call (.user _) _ G, _, h =>
    ⟨h.1.imp (fun ⟨hc, hi⟩ => ⟨hc, hI _ _ hi⟩) id, Goal.BodyIn.mono hI (G := G) h.2⟩
  | .call (.builtin _) _ G, _, h => ⟨h.1, Goal.BodyIn.mono hI (G := G) h.2⟩
  | .neg _ _ G, _, h => ⟨h.1, Goal.BodyIn.mono hI (G := G) h.2⟩
  | .agg _ _ _ _ _ G, _, h => ⟨h.1, Goal.BodyIn.mono hI (G := G) h.2⟩

/-- **`T_C` is monotone** in `I`. -/
theorem conseq_mono (hI : ∀ q vs, I q vs → I' q vs) {q : Sym} {vs : List Term}
    (h : Conseq P cls C E I q vs) : Conseq P cls C E I' q vs := by
  obtain ⟨hC, sig, c, σ, hs, hc, hv, ht, hb⟩ := h
  exact ⟨hC, sig, c, σ, hs, hc, hv, ht, hb.mono hI⟩

theorem rounds_succ : ∀ n q vs, rounds P cls C E n q vs → rounds P cls C E (n + 1) q vs
  | 0, _, _, h => h.elim
  | n + 1, _, _, h => conseq_mono (rounds_succ n) h

/-- The rounds grow. -/
theorem rounds_mono {n m : Nat} (h : n ≤ m) {q : Sym} {vs : List Term}
    (hr : rounds P cls C E n q vs) : rounds P cls C E m q vs := by
  induction h with
  | refl => exact hr
  | step _ ih => exact rounds_succ _ _ _ ih

/-- The rounds stay in every set closed under `T_C`. So a round that adds nothing is the least
fixpoint of `T_C`. -/
theorem rounds_least (hI : ∀ q vs, Conseq P cls C E I q vs → I q vs) :
    ∀ n q vs, rounds P cls C E n q vs → I q vs
  | 0, _, _, h => h.elim
  | n + 1, _, _, h => hI _ _ (conseq_mono (rounds_least hI n) h)

/-- **A round `R` that adds nothing is the least fixpoint of `T_C`**: `T_C(R) = R`, and `R` is in
every set closed under `T_C`. -/
theorem rounds_lfp {n : Nat}
    (hn : ∀ q vs, rounds P cls C E (n + 1) q vs → rounds P cls C E n q vs) :
    (∀ q vs, Conseq P cls C E (rounds P cls C E n) q vs ↔ rounds P cls C E n q vs) ∧
      ∀ I : AtomSet, (∀ q vs, Conseq P cls C E I q vs → I q vs) →
        ∀ q vs, rounds P cls C E n q vs → I q vs :=
  ⟨fun q vs => ⟨hn q vs, rounds_succ n q vs⟩, fun _ hI => rounds_least hI n⟩

end Mono

/-! ### The atoms of a clause -/

theorem Decls.relArgs_eq {D : Decls} {q : Sym} {sig : List (IO × Ty)}
    (h : D.predSig q = some sig) (vs : List Term) :
    D.relArgs q vs = pick .inp (sig.map Prod.fst) vs := by
  unfold Decls.relArgs; rw [h]

theorem Decls.relArgs_substL (D : Decls) (q : Sym) (θ : Subst) (ū : List Term) :
    D.relArgs q (Term.substL θ ū) = Term.substL θ (D.relArgs q ū) := by
  unfold Decls.relArgs
  split
  · exact pick_substL _ _ _ _
  · simp [Term.substL]

/-- **The atoms of a well-typed goal are queries** under contexts that have the variables of the
context of the goal at their types. -/
theorem PTyped.atoms {D : Decls} {Δ : NCtx} {O : VSet} {Γ : Ctx} {G : Goal}
    (h : PTyped D Δ O Γ G) : ∀ r ū, G.Atom r ū →
      ∃ Γ' sig, HasPredSig D (.user r) sig ∧ QArgs D Δ Γ' sig ū ∧
        ∀ x τ m, Γ x = some (τ, m) → ∃ m', Γ' x = some (τ, m') := by
  induction h with
  | nil _ => intro _ _ h; exact h.elim
  | unify _ _ _ ih =>
    intro r ū h
    obtain ⟨Γ', sig, hs, ha, hx⟩ := ih r ū h
    refine ⟨Γ', sig, hs, ha, fun x τ m he => ?_⟩
    obtain ⟨m', hm'⟩ := Ctx.markEq_some he
    exact hx x τ m' hm'
  | call hq _ ih =>
    intro r ū h
    obtain ⟨sig, hs, ha, rfl⟩ := hq
    rcases h with ⟨rfl, rfl⟩ | h
    · exact ⟨_, sig, hs, ha, fun x τ m he => ⟨m, he⟩⟩
    · obtain ⟨Γ', sig', hs', ha', hx⟩ := ih r ū h
      refine ⟨Γ', sig', hs', ha', fun x τ m he => ?_⟩
      obtain ⟨m', hm'⟩ := Ctx.mark_some he
      exact hx x τ m' hm'
  | @ex O Γ y τ₀ G hy _ ih =>
    intro r ū h
    obtain ⟨Γ', sig, hs, ha, hx⟩ := ih r ū h
    refine ⟨Γ', sig, hs, ha, fun x τ m he => hx x τ m ?_⟩
    have hne : x ≠ y := fun e => by rw [e, hy] at he; cases he
    simp [Ctx.ext, hne, he]
  | neg hq _ _ ih =>
    intro r ū h
    obtain ⟨sig, hs, ha, rfl⟩ := hq
    rcases h with ⟨rfl, rfl⟩ | h
    · exact ⟨_, sig, hs, ha, fun x τ m he => ⟨m, he⟩⟩
    · exact ih r ū h
  | @agg O Γ Γ₁ k d zs q ū' G τ₀ hfr _ hq _ _ _ _ _ ih =>
    intro r ū h
    obtain ⟨sig, hs, ha, rfl⟩ := hq
    rcases h with ⟨rfl, rfl⟩ | h
    · refine ⟨_, sig, hs, ha, fun x τ m he => ⟨m, ?_⟩⟩
      have hx : x ∉ zs.map Prod.fst := by
        intro hx
        obtain ⟨z, hz, rfl⟩ := List.mem_map.1 hx
        rw [hfr z hz] at he; cases he
      rw [Ctx.extL_not_mem Γ zs hx]
      exact he
    · obtain ⟨Γ', sig', hs', ha', hx⟩ := ih r ū h
      refine ⟨Γ', sig', hs', ha', fun x τ m he => ?_⟩
      obtain ⟨m', hm'⟩ := Ctx.mark_some he
      exact hx x τ m' hm'

/-- Relation parameters have the same values under every substitution that maps them to `W̄`. -/
theorem substL_params {rel : List Var} {W : List Term} {θ : Subst} (h : rel.map θ.app = W)
    {us : List Term} (hu : ∀ u, u ∈ us → ∃ y, y ∈ rel ∧ u = .var y) :
    Term.substL θ us = Term.substL (Subst.zip rel W) us := by
  rw [Term.substL_eq_map, Term.substL_eq_map]
  apply List.map_congr_left
  intro u hu'
  obtain ⟨y, hy, rfl⟩ := hu u hu'
  subst h
  exact (Subst.app_of_some (Subst.zip_map_app θ hy)).symm

theorem TyL.closed {D : Decls} {Δ : NCtx} : ∀ {ts : List Term} {τs : List Ty},
    TyL D Δ Ctx.empty ts τs → ∀ t, t ∈ ts → t.vars = []
  | _, _, .cons h hs, t, ht => by
    rcases List.mem_cons.1 ht with rfl | ht
    · exact List.eq_nil_iff_forall_not_mem.2 fun z hz => h.vars_dom z hz rfl
    · exact TyL.closed hs t ht

/-- The converse of `inpVW_pick`. -/
theorem inpVW_of_pick {D : Decls} {Δ : NCtx} : ∀ {sig : List (IO × Ty)} {vs : List Term},
    vs.length = sig.length →
    TyL D Δ Ctx.empty (pick .inp (sig.map Prod.fst) vs)
      (pick .inp (sig.map Prod.fst) (sig.map Prod.snd)) → InpVW D Δ sig vs
  | [], [], _, _ => fun _ _ h => by simp at h
  | (m, τ) :: sig, v :: vs, hl, h => by
    intro e w hew hio
    simp only [List.zip_cons_cons, List.mem_cons, Prod.mk.injEq] at hew
    cases m with
    | inp =>
      simp only [List.map_cons, pick, ite_true] at h
      cases h with
      | cons hty hrest =>
        rcases hew with ⟨rfl, rfl⟩ | hew
        · exact ⟨fun z hz => hty.vars_dom z hz rfl, hty⟩
        · exact inpVW_of_pick (by simpa using hl) hrest e w hew hio
    | out =>
      simp only [List.map_cons, pick, reduceCtorEq, ite_false] at h
      rcases hew with ⟨rfl, rfl⟩ | hew
      · cases hio
      · exact inpVW_of_pick (by simpa using hl) h e w hew hio
  | [], _ :: _, hl, _ => by simp at hl
  | _ :: _, [], hl, _ => by simp at hl

/-- A relation parameter has a value of the type of its position. -/
theorem relParams_ty {D : Decls} {Δ : NCtx} : ∀ {sig : List (IO × Ty)} {ys : List Var}
    {W : List Term}, ys.length = sig.length → ys.Nodup →
    TyL D Δ Ctx.empty W (pick .inp (sig.map Prod.fst) (sig.map Prod.snd)) →
    ∀ y, y ∈ relParams sig ys → ∃ τ m, qparamCtx sig ys y = some (τ, m) ∧
      HasTy D Δ Ctx.empty ((Subst.zip (relParams sig ys) W).app y) τ
  | [], ys, _, _, _, _, y, hy => by simp [relParams, pick] at hy
  | _ :: _, [], _, _, _, _, y, hy => by simp [relParams, pick] at hy
  | (m, τ) :: sig, y' :: ys, W, hl, hnd, h, y, hy => by
    have hnd' := List.nodup_cons.1 hnd
    have hl' : ys.length = sig.length := by simpa using hl
    cases m with
    | out =>
      simp only [List.map_cons, pick, reduceCtorEq, ite_false] at h
      have e : relParams ((.out, τ) :: sig) (y' :: ys) = relParams sig ys := by
        simp [relParams, pick]
      rw [e] at hy ⊢
      have hne : y ≠ y' := fun e' => hnd'.1 (e' ▸ mem_of_mem_pick hy)
      obtain ⟨τ', m', hc, ht⟩ := relParams_ty hl' hnd'.2 h y hy
      exact ⟨τ', m', by simp [qparamCtx, Ctx.ext, hne, hc], ht⟩
    | inp =>
      simp only [List.map_cons, pick, ite_true] at h
      have e : relParams ((.inp, τ) :: sig) (y' :: ys) = y' :: relParams sig ys := by
        simp [relParams, pick]
      rw [e] at hy ⊢
      cases h with
      | @cons w _ W' _ hw hW =>
        by_cases hyy : y = y'
        · subst hyy
          refine ⟨τ, .g, by simp [qparamCtx, Ctx.ext], ?_⟩
          show HasTy D Δ Ctx.empty (((Subst.zip (relParams sig ys) W').upd y w).app y) τ
          rw [Subst.app_upd_self]
          exact hw
        · obtain ⟨τ', m', hc, ht⟩ := relParams_ty hl' hnd'.2 hW y
            ((List.mem_cons.1 hy).resolve_left hyy)
          refine ⟨τ', m', by simp [qparamCtx, Ctx.ext, hyy, hc], ?_⟩
          show HasTy D Δ Ctx.empty (((Subst.zip (relParams sig ys) W').upd y' w).app y) τ'
          rw [Subst.app_upd_ne _ hyy]
          exact ht

theorem TyL.subst_vars {D : Decls} {Δ : NCtx} {Γ : Ctx} {θ : Subst} :
    ∀ {us : List Term} {τs : List Ty}, TyL D Δ Γ us τs →
    (∀ u, u ∈ us → ∃ y, u = .var y ∧ ∀ τ m, Γ y = some (τ, m) →
      HasTy D Δ Ctx.empty (θ.app y) τ) → TyL D Δ Ctx.empty (Term.substL θ us) τs
  | _, _, .nil, _ => by simp only [Term.substL]; exact .nil
  | _, _, .cons h hs, hu => by
    simp only [Term.substL]
    obtain ⟨y, rfl, hy⟩ := hu _ List.mem_cons_self
    obtain ⟨m, hm⟩ := h.var_inv
    exact .cons (hy _ _ hm) (TyL.subst_vars hs fun u h => hu u (List.mem_cons_of_mem _ h))

section Semantics

variable {P : Program} {cls : Sym → List (List Var × Goal)} {ℓ : Sym → Nat} {p : Sym}

/-- An instance that is reachable from an eligible predicate, at typed relation arguments. -/
structure RInst.Good (P : Program) (cls : Sym → List (List Var × Goal)) (p : Sym) (x : RInst) :
    Prop where
  reach : PReach cls p x.1
  typed : x.Typed P.D

/-- What the rest `G` of a clause body of the instance `x` keeps under `σ`: the relation
parameters `rel` have the values of `x` and are bound nowhere in `G`, and the atoms of `G` belong
to instances that `x` uses, whatever the other variables are. -/
structure InBody (P : Program) (cls : Sym → List (List Var × Goal)) (ℓ : Sym → Nat) (x : RInst)
    (rel : List Var) (G : Goal) (σ : Subst) : Prop where
  vals : rel.map σ.app = x.2
  fresh : ∀ y, y ∈ rel → y ∉ G.bv
  strat : G.Strat ℓ (ℓ x.1)
  plain : G.AllCalls (fun r => r.inst = Inst.id)
  atoms : ∀ r ū, G.Atom r ū → ∃ sig, P.D.predSig r.sym = some sig ∧ InstSubst P.D r.inst ∧
    ū.length = sig.length ∧
    ∀ θ : Subst, rel.map θ.app = x.2 → Uses P cls x (P.D.instOf r.sym (Term.substL θ ū))

theorem Goal.Atom.calls : ∀ {G : Goal} {r : Ref} {ū : List Term}, G.Atom r ū → G.Calls r.sym
  | .nil, _, _, h => h.elim
  | .unify _ _ G, _, _, h => Goal.Atom.calls (G := G) h
  | .ex _ _ G, _, _, h => Goal.Atom.calls (G := G) h
  | .call (.user _) _ G, _, _, h => h.imp (fun h => by cases h.1; rfl) (Goal.Atom.calls (G := G))
  | .call (.builtin _) _ G, _, _, h =>
    h.elim (fun h => by cases h.1) (Goal.Atom.calls (G := G))
  | .neg (.user _) _ G, _, _, h => h.imp (fun h => by cases h.1; rfl) (Goal.Atom.calls (G := G))
  | .neg (.builtin _) _ G, _, _, h =>
    h.elim (fun h => by cases h.1) (Goal.Atom.calls (G := G))
  | .agg _ _ _ (.user _) _ G, _, _, h =>
    h.imp (fun h => by cases h.1; rfl) (Goal.Atom.calls (G := G))
  | .agg _ _ _ (.builtin _) _ G, _, _, h =>
    h.elim (fun h => by cases h.1) (Goal.Atom.calls (G := G))

theorem Goal.Atom.level {L : Nat} : ∀ {G : Goal} {r : Ref} {ū : List Term}, G.Atom r ū →
    G.Strat ℓ L → ℓ r.sym ≤ L
  | .nil, _, _, h, _ => h.elim
  | .unify _ _ G, _, _, h, hs => Goal.Atom.level (G := G) h hs
  | .ex _ _ G, _, _, h, hs => Goal.Atom.level (G := G) h hs
  | .call (.user _) _ G, _, _, h, hs =>
    h.elim (fun h => by cases h.1; exact hs.1) (fun h => Goal.Atom.level (G := G) h hs.2)
  | .call (.builtin _) _ G, _, _, h, hs =>
    h.elim (fun h => by cases h.1) (fun h => Goal.Atom.level (G := G) h hs)
  | .neg _ _ G, _, _, h, hs =>
    h.elim (fun h => by cases h.1; exact Nat.le_of_lt hs.1)
      (fun h => Goal.Atom.level (G := G) h hs.2)
  | .agg _ _ _ _ _ G, _, _, h, hs =>
    h.elim (fun h => by cases h.1; exact Nat.le_of_lt hs.1)
      (fun h => Goal.Atom.level (G := G) h hs.2)

/-- An instance uses instances of its level or of lower ones. -/
theorem Uses.level (hs : Stratified cls ℓ) {x y : RInst} (h : Uses P cls x y) :
    ℓ y.1 ≤ ℓ x.1 := by
  obtain ⟨sig, c, r, ū, _, hc, ha, hy, _⟩ := h
  rw [hy]
  exact ha.level (hs _ _ hc)

/-- What an instance uses is reachable, and its relation arguments are typed. -/
theorem Uses.good (hP : P.Standing13 cls ℓ) (he : P.D.gpuEligible p)
    {x y : RInst} (hx : x.Good P cls p) (h : Uses P cls x y) : y.Good P cls p := by
  obtain ⟨ρ, F⟩ := hP.flat _ he
  obtain ⟨sig, c, r, ū, hsig, hc, ha, hy, hy₂⟩ := h
  have hr : PReach cls p r.sym := .step hx.reach hc ha.calls
  refine ⟨hy ▸ hr, ?_⟩
  have hcok := hP.clauses.pred _ sig hsig c hc
  obtain ⟨Γ', sig', ⟨sig₀, h₀, _, rfl⟩, hqa, hΓ⟩ := hcok.typed.atoms r ū ha
  obtain ⟨sig₁, h₁, hcl⟩ := F.sig _ hr
  rw [h₀] at h₁; cases h₁
  rw [Schema.inst_of_closed hcl] at hqa
  obtain ⟨sig₂, h₂, hW⟩ := hx.typed
  rw [hsig] at h₂; cases h₂
  refine ⟨sig₀, by rw [hy]; exact h₀, ?_⟩
  rw [hy₂, Decls.relArgs_substL]
  have hflat := hP.relFlat he _ hx.reach sig c r ū hsig hc ha
  rw [Decls.relArgs_eq h₀] at hflat ⊢
  refine TyL.subst_vars (hqa.pick_typed .inp) fun u hu => ?_
  obtain ⟨y', hy', rfl⟩ := hflat u hu
  refine ⟨y', rfl, fun τ m hm => ?_⟩
  obtain ⟨τ', m', hq, ht⟩ := relParams_ty hcok.arity hcok.linear hW y' hy'
  obtain ⟨m'', hm''⟩ := hΓ y' τ' m' hq
  rw [hm] at hm''; cases hm''
  exact ht

/-- A clause body of the instance `x`, its relation parameters at the values of `x`. -/
theorem inBody_clause (hP : P.Standing13 cls ℓ) (he : P.D.gpuEligible p)
    {x : RInst} (hx : x.Good P cls p) {sig : List (IO × Ty)}
    (hsig : P.D.predSig x.1 = some sig) {c : List Var × Goal} (hc : c ∈ cls x.1) {σ : Subst}
    (hv : (relParams sig c.1).map σ.app = x.2) :
    InBody P cls ℓ x (relParams sig c.1) c.2 σ := by
  obtain ⟨ρ, F⟩ := hP.flat _ he
  have hcok := hP.clauses.pred _ sig hsig c hc
  refine ⟨hv, fun y hy hb => ?_, hP.strat _ _ hc, F.plain _ hx.reach c hc, fun r ū ha => ?_⟩
  · have h₁ := isG_qparamCtx hcok.linear hy
    have h₂ := hcok.typed.bv_fresh y hb
    simp [Ctx.isG, h₂] at h₁
  · obtain ⟨Γ', sig', ⟨sig₀, h₀, hi, rfl⟩, hqa, _⟩ := hcok.typed.atoms r ū ha
    refine ⟨sig₀, h₀, hi, ?_, fun θ hθ => ⟨sig, c, r, ū, hsig, hc, ha, rfl, ?_⟩⟩
    · rw [← hqa.length_eq]; simp [Schema.inst]
    · show P.D.relArgs r.sym (Term.substL θ ū) = _
      rw [Decls.relArgs_substL, Decls.relArgs_substL]
      exact substL_params hθ (hP.relFlat he _ hx.reach sig c r ū hsig hc ha)

/-- The atoms of the model at the identity instance, as a set of atoms. -/
noncomputable def modelSet (P : Program) (cls : Sym → List (List Var × Goal)) (ℓ : Sym → Nat) :
    AtomSet := fun q vs => PerfectModel P cls NCtx.empty ℓ ⟨q, Inst.id⟩ vs

/-- The model at a typed instance does not depend on the type instance of the call. -/
theorem model_inst (hP : P.Core13 cls ℓ) (he : P.D.gpuEligible p) {r : Ref}
    {vs : List Term} (hg : (P.D.instOf r.sym vs).Good P cls p) {sig : List (IO × Ty)}
    (hsig : P.D.predSig r.sym = some sig) (hi : InstSubst P.D r.inst)
    (hl : vs.length = sig.length) :
    modelSet P cls ℓ r.sym vs ↔ PerfectModel P cls NCtx.empty ℓ r vs := by
  obtain ⟨ρ, F⟩ := hP.flat _ he
  obtain ⟨sig₁, h₁, hW⟩ := hg.typed
  have h₁' : P.D.predSig r.sym = some sig₁ := h₁
  rw [hsig] at h₁'; cases h₁'
  have hin : InpVW P.D NCtx.empty sig vs := by
    refine inpVW_of_pick hl ?_
    have : TyL P.D NCtx.empty Ctx.empty (P.D.relArgs r.sym vs) _ := hW
    rwa [Decls.relArgs_eq hsig] at this
  have hinv := fun s s' hs hs' => PerfectModel.inst_inv hP.clauses hP.dataWF hP.builtins
    hP.aggregates hP.strat F.sig (Δ := NCtx.empty) (ℓ r.sym + 1) r.sym hg.reach
    (Nat.lt_succ_self _) s s' sig vs hs hs' hsig hl hin
  exact ⟨hinv _ _ instSubst_id hi, hinv _ _ hi instSubst_id⟩

/-- What the rounds need of a component: its instances are good, and of one level. -/
structure CompOk (P : Program) (cls : Sym → List (List Var × Goal)) (ℓ : Sym → Nat) (p : Sym)
    (C : RInst → Prop) : Prop where
  good : ∀ x, C x → x.Good P cls p
  level : ∀ x y, C x → C y → ℓ x.1 ≤ ℓ y.1

/-- `E` holds the atoms of the model at the instances that `C` uses outside `C`. -/
def EnvOk (P : Program) (cls : Sym → List (List Var × Goal)) (ℓ : Sym → Nat) (C : RInst → Prop)
    (E : AtomSet) : Prop :=
  ∀ x q vs, C x → Uses P cls x (P.D.instOf q vs) → ¬ C (P.D.instOf q vs) →
    (E q vs ↔ modelSet P cls ℓ q vs)

variable {C : RInst → Prop} {E : AtomSet}

/-- **A negated or aggregated atom is read alike in `E` and in the model**: it is not of the
component, by stratification. -/
theorem env_atom (hP : P.Standing13 cls ℓ) (he : P.D.gpuEligible p)
    (hC : CompOk P cls ℓ p C) (hE : EnvOk P cls ℓ C E) {x : RInst} (hx : C x) {r : Ref}
    {vs : List Term} (hU : Uses P cls x (P.D.instOf r.sym vs)) (hlt : ℓ r.sym < ℓ x.1)
    {sig : List (IO × Ty)} (hsig : P.D.predSig r.sym = some sig) (hi : InstSubst P.D r.inst)
    (hl : vs.length = sig.length) :
    asInterp E r vs ↔ PerfectModel P cls NCtx.empty ℓ r vs := by
  have hn : ¬ C (P.D.instOf r.sym vs) := fun h => by
    have := hC.level _ _ hx h
    exact absurd hlt (Nat.not_lt.2 this)
  exact (hE x _ _ hx hU hn).trans
    (model_inst hP.toCore13 he (Uses.good hP he (hC.good x hx) hU) hsig hi hl)

theorem neg_env (hP : P.Standing13 cls ℓ) (he : P.D.gpuEligible p)
    (hC : CompOk P cls ℓ p C) (hE : EnvOk P cls ℓ C E) {x : RInst} (hx : C x) {rel : List Var}
    {q : PredSym} {ū : List Term} {G : Goal} {σ : Subst}
    (hb : InBody P cls ℓ x rel (.neg q ū G) σ) :
    (P.withModel (asInterp E)).NegHolds σ q ū ↔
      (P.withModel (PerfectModel P cls NCtx.empty ℓ)).NegHolds σ q ū := by
  refine and_congr_right fun _ => ?_
  show P.negatesIn _ q _ = .exhausted ↔ P.negatesIn _ q _ = .exhausted
  rw [Program.negatesIn_exhausted, Program.negatesIn_exhausted]
  refine not_congr ?_
  cases q with
  | builtin b => exact Iff.rfl
  | user r =>
    obtain ⟨sig, hsig, hi, hl, hU⟩ := hb.atoms r ū (.inl ⟨rfl, rfl⟩)
    exact env_atom hP he hC hE hx (hU σ hb.vals) hb.strat.1 hsig hi
      (by rw [Term.length_substL, hl])

theorem agg_env (hP : P.Standing13 cls ℓ) (he : P.D.gpuEligible p)
    (hC : CompOk P cls ℓ p C) (hE : EnvOk P cls ℓ C E) {x : RInst} (hx : C x) {rel : List Var}
    {k : AggKind} {d : Term} {zs : List (Var × Ty)} {q : PredSym} {ū : List Term} {G : Goal}
    {σ : Subst} (hb : InBody P cls ℓ x rel (.agg k d zs q ū G) σ) :
    (P.withModel (asInterp E)).AggHolds σ k d zs q ū ↔
      (P.withModel (PerfectModel P cls NCtx.empty ℓ)).AggHolds σ k d zs q ū := by
  have e : P.collectsIn (asInterp E) q
      (canonAtom (zs.map Prod.fst) (Term.substL (σ.eraseL (zs.map Prod.fst)) ū)) zs.length =
      P.collectsIn (PerfectModel P cls NCtx.empty ℓ) q
      (canonAtom (zs.map Prod.fst) (Term.substL (σ.eraseL (zs.map Prod.fst)) ū)) zs.length := by
    refine Program.collectsIn_congr_inst fun w _ => ?_
    cases q with
    | builtin b => exact Iff.rfl
    | user r =>
      obtain ⟨sig, hsig, hi, hl, hU⟩ := hb.atoms r ū (.inl ⟨rfl, rfl⟩)
      unfold aggInst canonAtom
      rw [Term.substL_comp, Term.substL_comp]
      refine env_atom hP he hC hE hx (hU _ ?_) hb.strat.1 hsig hi
        (by rw [Term.length_substL, hl])
      rw [← hb.vals]
      apply List.map_congr_left
      intro y hy
      have hyz : y ∉ zs.map Prod.fst := fun h =>
        hb.fresh y hy (by rw [Goal.bv]; exact List.mem_append_left _ h)
      have hcl : (σ.app y).vars = [] := by
        obtain ⟨_, _, hW⟩ := (hC.good x hx).typed
        exact hW.closed _ (by rw [← hb.vals]; exact List.mem_map_of_mem hy)
      have e₁ : (σ.eraseL (zs.map Prod.fst)).app y = σ.app y := by
        simp [Subst.app, Subst.eraseL_not_mem hyz]
      rw [Subst.app_comp, e₁, Term.subst_no_vars hcl]
  show (_ ∧ ∃ S, P.collectsIn _ q _ _ = _ ∧ _) ↔ (_ ∧ ∃ S, P.collectsIn _ q _ _ = _ ∧ _)
  rw [e]
  exact Iff.rfl

/-! ### The rest of a body -/

theorem InBody.unify {x : RInst} {rel : List Var} {t₁ t₂ : Term} {G : Goal} {σ : Subst}
    (h : InBody P cls ℓ x rel (.unify t₁ t₂ G) σ) : InBody P cls ℓ x rel G σ :=
  ⟨h.vals, h.fresh, h.strat, h.plain, h.atoms⟩

theorem InBody.ex {x : RInst} {rel : List Var} {y : Var} {τ : Ty} {G : Goal} {σ : Subst}
    (h : InBody P cls ℓ x rel (.ex y τ G) σ) (v : Term) :
    InBody P cls ℓ x rel G (σ.upd y v) := by
  refine ⟨?_, fun z hz hb => h.fresh z hz (List.mem_cons_of_mem _ hb), h.strat, h.plain, h.atoms⟩
  rw [← h.vals]
  apply List.map_congr_left
  intro z hz
  have hne : z ≠ y := fun e => h.fresh z hz (by rw [e]; exact List.mem_cons_self)
  exact Subst.app_upd_ne _ hne

theorem InBody.call {x : RInst} {rel : List Var} {q : PredSym} {ū : List Term} {G : Goal}
    {σ : Subst} (h : InBody P cls ℓ x rel (.call q ū G) σ) : InBody P cls ℓ x rel G σ := by
  cases q with
  | builtin b => exact ⟨h.vals, h.fresh, h.strat, h.plain, fun r a ha => h.atoms r a (.inr ha)⟩
  | user q => exact ⟨h.vals, h.fresh, h.strat.2, h.plain.2, fun r a ha => h.atoms r a (.inr ha)⟩

theorem InBody.neg {x : RInst} {rel : List Var} {q : PredSym} {ū : List Term} {G : Goal}
    {σ : Subst} (h : InBody P cls ℓ x rel (.neg q ū G) σ) : InBody P cls ℓ x rel G σ :=
  ⟨h.vals, h.fresh, h.strat.2, h.plain, fun r a ha => h.atoms r a (.inr ha)⟩

theorem InBody.agg {x : RInst} {rel : List Var} {k : AggKind} {d : Term} {zs : List (Var × Ty)}
    {q : PredSym} {ū : List Term} {G : Goal} {σ : Subst}
    (h : InBody P cls ℓ x rel (.agg k d zs q ū G) σ) : InBody P cls ℓ x rel G σ :=
  ⟨h.vals, fun y hy hb => h.fresh y hy (by rw [Goal.bv]; exact List.mem_append_right _ hb),
    h.strat.2, h.plain, fun r a ha => h.atoms r a (.inr ha)⟩

/-! ### The least fixpoint is the model -/

/-- The atoms of the model at the instances of `C`. -/
noncomputable def compSet (P : Program) (cls : Sym → List (List Var × Goal)) (ℓ : Sym → Nat)
    (C : RInst → Prop) : AtomSet := fun q vs =>
  C (P.D.instOf q vs) ∧ modelSet P cls ℓ q vs

/-- A body that holds in the atoms of the model is a derivation in the model. -/
theorem body_derives (hP : P.Standing13 cls ℓ) (he : P.D.gpuEligible p)
    (hC : CompOk P cls ℓ p C) (hE : EnvOk P cls ℓ C E) {x : RInst} (hx : C x) {rel : List Var} :
    ∀ (G : Goal) (σ : Subst), InBody P cls ℓ x rel G σ → G.BodyIn P C E (compSet P cls ℓ C) σ →
      Derives (P.withModel (PerfectModel P cls NCtx.empty ℓ)) cls (WVal P NCtx.empty) σ G
  | .nil, _, _, _ => .nil
  | .unify _ _ G, σ, hb, h => .unify h.1 (body_derives hP he hC hE hx G σ hb.unify h.2)
  | .ex y _ G, σ, hb, ⟨v, hv, h⟩ =>
    .ex v hv (body_derives hP he hC hE hx G (σ.upd y v) (hb.ex v) h)
  | .call (.builtin _) _ G, σ, hb, ⟨⟨sch, hsch, hcm⟩, h⟩ =>
    .builtin hsch hcm (body_derives hP he hC hE hx G σ hb.call h)
  | .call (.user r) ū G, σ, hb, ⟨h₁, h⟩ => by
    have ih := body_derives hP he hC hE hx G σ hb.call h
    obtain ⟨_, _, _, _, hU⟩ := hb.atoms r ū (.inl ⟨rfl, rfl⟩)
    have hm : modelSet P cls ℓ r.sym (Term.substL σ ū) := by
      rcases h₁ with ⟨_, _, hm⟩ | ⟨hn, hm⟩
      · exact hm
      · exact (hE x _ _ hx (hU σ hb.vals) hn).1 hm
    have hr : r = ⟨r.sym, Inst.id⟩ := by
      have := hb.plain.1
      cases r; cases this; rfl
    have hm' : PerfectModel P cls NCtx.empty ℓ r (Term.substL σ ū) := by rw [hr]; exact hm
    have hq := ((PerfectModel.fixpoint hP.strat r _).1 hm').query
    cases hq with
    | call σ' hc hlen hpar hbd _ => exact .call σ' hc hlen hpar hbd ih
  | .neg _ _ G, σ, hb, h =>
    .neg ((neg_env hP he hC hE hx hb).1 h.1) (body_derives hP he hC hE hx G σ hb.neg h.2)
  | .agg _ _ _ _ _ G, σ, hb, h =>
    .agg ((agg_env hP he hC hE hx hb).1 h.1) (body_derives hP he hC hE hx G σ hb.agg h.2)

theorem instOf_eq {D : Decls} {q : Sym} {sig : List (IO × Ty)} (h : D.predSig q = some sig)
    {c : List Var × Goal} {σ : Subst} {vs : List Term} (hv : c.1.map σ.app = vs) :
    (relParams sig c.1).map σ.app = (D.instOf q vs).2 := by
  show _ = D.relArgs q vs
  rw [Decls.relArgs_eq h, ← hv, pick_map]
  rfl

/-- **Soundness of `T_C`**: the atoms of the model at the instances of `C` are closed under it. -/
theorem conseq_sound (hP : P.Standing13 cls ℓ) (he : P.D.gpuEligible p)
    (hC : CompOk P cls ℓ p C) (hE : EnvOk P cls ℓ C E) (q : Sym) (vs : List Term)
    (h : Conseq P cls C E (compSet P cls ℓ C) q vs) : compSet P cls ℓ C q vs := by
  obtain ⟨hc, sig, c, σ, hsig, hcl, hv, _, hb⟩ := h
  refine ⟨hc, (PerfectModel.fixpoint hP.strat _ _).2 ?_⟩
  have hd := body_derives hP he hC hE hc c.2 σ
    (inBody_clause hP he (hC.good _ hc) hsig hcl (instOf_eq hsig hv)) hb
  refine .call σ hcl (by rw [← hv]; simp) (fun y hy => ?_) (by rw [Goal.tsubst_id]; exact hd) .nil
  subst hv
  have hz := Subst.zip_map_app σ (Subst.zip_dom c.1 _ y hy)
  rw [Subst.app_of_some hz, Term.subst_empty]

/-- A clause instance whose body is derived in the model gives an atom of every set closed under
`T_C`, if its body holds there. -/
theorem conseq_of_clause (hP : P.Core13 cls ℓ) (he : P.D.gpuEligible p)
    (hC : CompOk P cls ℓ p C) {I : AtomSet} {q : Sym} {vs : List Term}
    (hc : C (P.D.instOf q vs)) (hm : modelSet P cls ℓ q vs) {sig : List (IO × Ty)}
    (hsig : P.D.predSig q = some sig) {c : List Var × Goal} (hcl : c ∈ cls q) {σ : Subst}
    (hv : c.1.map σ.app = vs) (hb : c.2.BodyIn P C E I σ) : Conseq P cls C E I q vs := by
  obtain ⟨ρ, F⟩ := hP.flat _ he
  have hg := hC.good _ hc
  have hl : vs.length = sig.length := by
    rw [← hv, List.length_map]; exact (hP.clauses.pred _ sig hsig c hcl).arity
  obtain ⟨sig₁, h₁, hW⟩ := hg.typed
  have h₁' : P.D.predSig q = some sig₁ := h₁
  rw [hsig] at h₁'; cases h₁'
  have hin : InpVW P.D NCtx.empty sig vs := by
    refine inpVW_of_pick hl ?_
    have : TyL P.D NCtx.empty Ctx.empty (P.D.relArgs q vs) _ := hW
    rwa [Decls.relArgs_eq hsig] at this
  obtain ⟨sig₂, h₂, hcs⟩ := F.sig q hg.reach
  rw [hsig] at h₂; cases h₂
  have hall := (world_levels hP.clauses hP.dataWF hP.builtins hP.aggregates hP.strat
    (Δ := NCtx.empty) (Δ' := NCtx.empty) (fun _ _ h => h) _ ⟨q, Inst.id⟩ sig vs
    (Nat.lt_succ_self _) ⟨sig, hsig, instSubst_id, (Schema.inst_of_closed hcs _).symm⟩ hl hin).2 hm
  exact ⟨hc, sig, c, σ, hsig, hcl, hv, hall.tyL hl, hb⟩

/-- A derivation in the model is a body that holds in every set closed under `T_C`. -/
theorem derives_body (hP : P.Standing13 cls ℓ) (he : P.D.gpuEligible p)
    (hC : CompOk P cls ℓ p C) (hE : EnvOk P cls ℓ C E) {I : AtomSet}
    (hI : ∀ q vs, Conseq P cls C E I q vs → I q vs) {G : Goal} {σ : Subst}
    (h : Derives (P.withModel (PerfectModel P cls NCtx.empty ℓ)) cls (WVal P NCtx.empty) σ G) :
    ∀ x rel, C x → InBody P cls ℓ x rel G σ → G.BodyIn P C E I σ := by
  induction h with
  | nil => intro _ _ _ _; trivial
  | unify he' _ ih => intro x rel hx hb; exact ⟨he', ih x rel hx hb.unify⟩
  | ex v hv _ ih => intro x rel hx hb; exact ⟨v, hv, ih x rel hx (hb.ex v)⟩
  | builtin hsch hcm _ ih => intro x rel hx hb; exact ⟨⟨_, hsch, hcm⟩, ih x rel hx hb.call⟩
  | neg hn _ ih =>
    intro x rel hx hb
    exact ⟨(neg_env hP he hC hE hx hb).2 hn, ih x rel hx hb.neg⟩
  | agg ha _ ih =>
    intro x rel hx hb
    exact ⟨(agg_env hP he hC hE hx hb).2 ha, ih x rel hx hb.agg⟩
  | @call σ r ū G c σ' hc hlen hpar hbd _ ihb ihg =>
    intro x rel hx hb
    refine ⟨?_, ihg x rel hx hb.call⟩
    obtain ⟨sig, hsig, _, hl, hU⟩ := hb.atoms r ū (.inl ⟨rfl, rfl⟩)
    have hU' := hU σ hb.vals
    have hi : r.inst = Inst.id := hb.plain.1
    have hm : modelSet P cls ℓ r.sym (Term.substL σ ū) := by
      have hr : r = ⟨r.sym, Inst.id⟩ := by cases r; cases hi; rfl
      have := (PerfectModel.fixpoint hP.strat r _).2 (modelAt_of_call hc hlen hpar hbd)
      rw [hr] at this
      exact this
    by_cases hy : C (P.D.instOf r.sym (Term.substL σ ū))
    · refine .inl ⟨hy, hI _ _ ?_⟩
      have hv := params_eq_actuals hlen (hP.clauses.pred _ sig hsig c hc).linear hpar
      rw [hi, Goal.tsubst_id] at ihb
      exact conseq_of_clause hP.toCore13 he hC hy hm hsig hc hv (ihb _ _ hy
        (inBody_clause hP he (hC.good _ hy) hsig hc (instOf_eq hsig hv)))
    · exact .inr ⟨hy, (hE x _ _ hx hU' hy).2 hm⟩

/-- **Completeness of `T_C`**: every set closed under it has the atoms of the model at the
instances of `C`. -/
theorem conseq_complete (hP : P.Standing13 cls ℓ) (he : P.D.gpuEligible p)
    (hC : CompOk P cls ℓ p C) (hE : EnvOk P cls ℓ C E) {I : AtomSet}
    (hI : ∀ q vs, Conseq P cls C E I q vs → I q vs) (q : Sym) (vs : List Term)
    (h : compSet P cls ℓ C q vs) : I q vs := by
  obtain ⟨hc, hm⟩ := h
  obtain ⟨sig, hsig, _⟩ := (hC.good _ hc).typed
  have hsig' : P.D.predSig q = some sig := hsig
  obtain ⟨c, σ', hcl, _, hv, hd⟩ := modelAt_inv (P := P.withModel _) hP.clauses.withModel hsig'
    ((PerfectModel.fixpoint hP.strat _ _).1 hm)
  exact hI _ _ (conseq_of_clause hP.toCore13 he hC hc hm hsig' hcl hv
    (derives_body hP he hC hE hI hd _ _ hc
      (inBody_clause hP he (hC.good _ hc) hsig hcl (instOf_eq hsig' hv))))

/-- **A round that adds nothing is the least fixpoint, and it is the model** at the instances of
the component. -/
theorem rounds_fixpoint (hP : P.Standing13 cls ℓ) (he : P.D.gpuEligible p)
    (hC : CompOk P cls ℓ p C) (hE : EnvOk P cls ℓ C E) {n : Nat}
    (hn : ∀ q vs, rounds P cls C E (n + 1) q vs → rounds P cls C E n q vs) (q : Sym)
    (vs : List Term) :
    rounds P cls C E n q vs ↔ C (P.D.instOf q vs) ∧ modelSet P cls ℓ q vs :=
  ⟨rounds_least (conseq_sound hP he hC hE) n q vs, conseq_complete hP he hC hE hn q vs⟩

/-! ### Finitely many rounds -/

/-- An increasing sequence of subsets of a finite set stops. -/
theorem chain_stops {α : Type} {X : Nat → α → Prop} (hX : ∀ n m, n ≤ m → ∀ a, X n a → X m a) :
    ∀ L : List α, ∃ N, ∀ a, a ∈ L → ∀ m, X m a → X N a
  | [] => ⟨0, fun _ h => absurd h List.not_mem_nil⟩
  | a :: L => by
    obtain ⟨N, hN⟩ := chain_stops hX L
    by_cases h : ∃ m, X m a
    · obtain ⟨m, hm⟩ := h
      refine ⟨max N m, fun b hb k hk => ?_⟩
      rcases List.mem_cons.1 hb with rfl | hb
      · exact hX _ _ (Nat.le_max_right _ _) _ hm
      · exact hX _ _ (Nat.le_max_left _ _) _ (hN b hb k hk)
    · refine ⟨N, fun b hb k hk => ?_⟩
      rcases List.mem_cons.1 hb with rfl | hb
      · exact absurd ⟨k, hk⟩ h
      · exact hN b hb k hk

/-- The model has finitely many atoms at finitely many instances. -/
theorem compSet_finite (hP : P.Core13 cls ℓ) (he : P.D.gpuEligible p)
    (hC : CompOk P cls ℓ p C) {L : List RInst} (hL : ∀ x, C x → x ∈ L) :
    ∃ A : List (Sym × List Term), ∀ q vs, compSet P cls ℓ C q vs → (q, vs) ∈ A := by
  obtain ⟨ρ, F⟩ := hP.flat _ he
  have hrow : ∀ x : RInst, x ∈ L → ∃ A : List (Sym × List Term), ∀ a : Sym × List Term,
      (C x ∧ P.D.instOf a.1 a.2 = x ∧ modelSet P cls ℓ a.1 a.2) → a ∈ A := by
    intro x _
    by_cases hx : C x
    · obtain ⟨sig, hsig, _⟩ := (hC.good x hx).typed
      obtain ⟨l, hl⟩ := flat_finite (P := P.withModel (PerfectModel P cls NCtx.empty ℓ))
        (Δ := NCtx.empty) hP.clauses.withModel hP.builtins.withModel' hP.finite F (ρ x.1) x.1 rfl
        (hC.good x hx).reach sig hsig x.2
      refine ⟨l.map fun w => (x.1, weave (sig.map Prod.fst) x.2 w), ?_⟩
      rintro ⟨q, vs⟩ ⟨_, hi, hm⟩
      subst hi
      have hsig' : P.D.predSig q = some sig := hsig
      have hd := (PerfectModel.fixpoint hP.strat _ _).1 hm
      have hin : pick .inp (sig.map Prod.fst) vs = P.D.relArgs q vs :=
        (Decls.relArgs_eq hsig' vs).symm
      refine List.mem_map.2 ⟨_, hl vs hd hin, ?_⟩
      obtain ⟨c, σ, hc, _, hv, _⟩ := modelAt_inv (P := P.withModel _) hP.clauses.withModel hsig' hd
      show (q, weave (sig.map Prod.fst) (P.D.relArgs q vs) _) = (q, vs)
      have hlen : vs.length = (sig.map Prod.fst).length := by
        have hv' : c.1.map σ.app = vs := hv
        rw [← hv', List.length_map, List.length_map]
        exact (hP.clauses.pred _ sig hsig' c hc).arity
      rw [← hin, weave_pick _ _ hlen]
    · exact ⟨[], fun _ h => absurd h.1 hx⟩
  obtain ⟨A, hA⟩ := list_union L hrow
  exact ⟨A, fun q vs h => hA _ (hL _ h.1) (q, vs) ⟨h.1, rfl, h.2⟩⟩

/-- **After finitely many rounds nothing is new** (Lemma 7(a)), for a component of finitely many
instances. -/
theorem rounds_stable (hP : P.Standing13 cls ℓ) (he : P.D.gpuEligible p)
    (hC : CompOk P cls ℓ p C) (hE : EnvOk P cls ℓ C E)
    {L : List RInst} (hL : ∀ x, C x → x ∈ L) :
    ∃ n, ∀ m q vs, rounds P cls C E m q vs → rounds P cls C E n q vs := by
  obtain ⟨A, hA⟩ := compSet_finite hP.toCore13 he hC hL
  obtain ⟨n, hn⟩ := chain_stops (X := fun n (a : Sym × List Term) => rounds P cls C E n a.1 a.2)
    (fun _ _ h _ hr => rounds_mono h hr) A
  exact ⟨n, fun m q vs h =>
    hn (q, vs) (hA _ _ (rounds_least (conseq_sound hP he hC hE) m q vs h)) m h⟩

end Semantics

end StreamLog
