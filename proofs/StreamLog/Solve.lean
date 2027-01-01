/-
StreamLog v0.13.14, §3.6: **the body of a flat clause, solved from left to right**, as a function.

`solve` finds, from what is known of the variables, every environment in which the body holds (`Goal.BodyIn`): `solve_sound`, `solve_complete`. Calls are answered
from `rows`, negated calls and aggregates from `low`, the rows of the levels below. It gives no answer where it cannot decide: at an equation of which no side is known,
at a binder that is not fresh, and if a variable gets no value of its type that `valueTy` can judge.
-/
import StreamLog.Matching

namespace StreamLog

/-- The values of a list of variables, if all are known. -/
def valsOf (e : Env) : List Var → Option (List Term)
  | [] => some []
  | x :: xs => match e.lookup x, valsOf e xs with | some v, some vs => some (v :: vs) | _, _ => none

theorem valsOf_eq {e : Env} {σ : Subst} (h : Agrees e σ) : ∀ {xs : List Var} {vs : List Term}, valsOf e xs = some vs →
    xs.map σ.app = vs
  | [], _, hv => by cases hv; rfl
  | x :: xs, vs, hv => by
    unfold valsOf at hv
    split at hv
    · rename_i v ws h₁ h₂
      cases hv
      rw [List.map_cons, h x v h₁, valsOf_eq h h₂]
    · cases hv

/-- The environment without the variables of the list. -/
def Env.without (e : Env) (xs : List Var) : Env := e.filter (fun p => p.1 ∉ xs)

theorem Env.lookup_without (e : Env) (xs : List Var) (x : Var) :
    (e.without xs).lookup x = if x ∈ xs then none else e.lookup x := by
  have := lookup_filter_key (fun n => decide (n ∉ xs)) e x
  unfold Env.without
  rw [this]
  by_cases h : x ∈ xs <;> simp [h]

/-- The tuples of an aggregate: the values of its variables wherever its atom holds (§3.4). The other variables of the atom are to be known. -/
def tuplesF (P : Program) (low : Sym → List (List Term)) (xs : List Var) (q : PredSym) (ū : List Term) (e : Env) :
    Option (List (List Term)) :=
  let e₀ := e.without xs
  if decide xs.Nodup && (Term.varsL ū).all (fun x => decide (x ∈ xs) ||
      (match e₀.lookup x with | some v => decide (v.vars = []) | none => false)) then
    (atomsF P low q ū e₀).bind (fun es => allOf (fun e' => (valsOf e' xs).map (fun w => [w])) es)
  else none

/-- The environments in which the goal holds, from `e` on. `av` holds the variables that may not be bound again. -/
def solve (P : Program) (cons : List Sym) (rows low : Sym → List (List Term)) : Goal → List Var → Env → Option (List Env)
  | .nil, _, e => some [e]
  | .unify t₁ t₂ G, av, e =>
    match valT e t₁ with
    | some v => match matchT t₂ v e with | some e' => solve P cons rows low G av e' | none => some []
    | none => match valT e t₂ with
      | some v => match matchT t₁ v e with | some e' => solve P cons rows low G av e' | none => some []
      | none => none
  | .ex x τ G, av, e =>
    if x ∈ av ∨ (e.lookup x).isSome then none
    else (solve P cons rows low G (x :: av) e).bind (fun es =>
      if es.all (fun e' => match e'.lookup x with | some v => valueTy P.D cons v τ && decide (v.vars = []) | none => false)
      then some es else none)
  | .call q ū G, av, e => (atomsF P rows q ū e).bind (fun es => allOf (solve P cons rows low G av) es)
  | .neg q ū G, av, e =>
    match valL e ū with
    | some vs =>
      if Term.varsL vs = [] then
        match atomsF P low q ū e with
        | some [] => solve P cons rows low G av e
        | some _ => some []
        | none => none
      else none
    | none => none
  | .agg k d zs q ū G, av, e =>
    match tuplesF P low (zs.map Prod.fst) q ū e with
    | some S => match P.aggregate k S with
      | some v => match matchT d v e with | some e' => solve P cons rows low G av e' | none => some []
      | none => some []
    | none => none

/-! ### Aggregates -/

section Tuples

variable {P : Program} {low : Sym → List (List Term)} {E : AtomSet}

theorem app_eraseL_not {σ : Subst} : ∀ {xs : List Var} {x : Var}, x ∉ xs → (σ.eraseL xs).app x = σ.app x
  | [], _, _ => rfl
  | y :: ys, x, h => by
    have hx : x ≠ y := fun e => h (by rw [e]; exact List.mem_cons_self)
    have hy : x ∉ ys := fun e => h (List.mem_cons_of_mem _ e)
    rw [Subst.eraseL, app_eraseL_not hy]
    simp [Subst.app, Subst.erase, hx]

theorem app_eraseL_mem {σ : Subst} : ∀ {xs : List Var} {x : Var}, x ∈ xs → (σ.eraseL xs).app x = .var x
  | y :: ys, x, h => by
    by_cases hy : x ∈ ys
    · rw [Subst.eraseL]; exact app_eraseL_mem hy
    · rcases List.mem_cons.mp h with rfl | h
      · rw [Subst.eraseL, app_eraseL_not hy]
        simp [Subst.app, Subst.erase]
      · exact absurd h hy

/-- **The tuples that `tuplesF` finds are those of §3.4.** -/
theorem tuplesF_iff (hB : BuiltinsOk P) (hlow : ∀ q vs, vs ∈ low q ↔ E q vs) {xs : List Var} {q : PredSym} {ū : List Term}
    {e : Env} {S : List (List Term)} {σ : Subst} (ha : Agrees e σ) (h : tuplesF P low xs q ū e = some S) :
    (∀ x, x ∈ Term.varsL ū → x ∉ xs → (σ.app x).vars = []) ∧
      ∀ w, w ∈ S ↔ P.TupleIn (asInterp E) q (canonAtom xs (Term.substL (σ.eraseL xs) ū)) xs.length w := by
  unfold tuplesF at h
  dsimp only at h
  split at h
  · rename_i hc
    rw [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hc
    obtain ⟨hnd, hg⟩ := hc
    obtain ⟨es, hes, hS⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨hmem, hall⟩ := allOf_mem hS
    -- the group is known and ground
    have hgrp : ∀ x, x ∈ Term.varsL ū → x ∉ xs → ∃ v, (e.without xs).lookup x = some v ∧ σ.app x = v ∧ v.vars = [] := by
      intro x hx hn
      have := hg x hx
      rw [Bool.or_eq_true, decide_eq_true_eq] at this
      rcases this with this | this
      · exact absurd this hn
      · split at this
        · rename_i v hv
          refine ⟨v, hv, ?_, by simpa using this⟩
          rw [Env.lookup_without, ite_eq_right hn] at hv
          exact ha x v hv
        · cases this
    have hvars : ∀ x, x ∈ Term.varsL (Term.substL (σ.eraseL xs) ū) → x ∈ xs := by
      intro x hx
      obtain ⟨y, hyu, hxy⟩ := (Term.mem_varsL_substL ū).mp hx
      by_cases hyx : y ∈ xs
      · rw [app_eraseL_mem hyx] at hxy
        rw [List.mem_singleton.mp hxy]; exact hyx
      · obtain ⟨v, _, hv, hv'⟩ := hgrp y hyu hyx
        rw [app_eraseL_not hyx, hv, hv'] at hxy
        cases hxy
    refine ⟨fun x hx hn => by obtain ⟨v, _, h₁, h₂⟩ := hgrp x hx hn; rw [h₁, h₂], fun w => ?_⟩
    -- the atom at the tuple, as an instance of `ū`
    have hinst : ∀ {w : List Term} {ρ : Subst}, w.length = xs.length → xs.map ρ.app = w →
        (∀ x v, (e.without xs).lookup x = some v → ρ.app x = v) →
        aggInst (canonAtom xs (Term.substL (σ.eraseL xs) ū)) w = Term.substL ρ ū := by
      intro w ρ hl hw hρ
      rw [aggInst_canon hnd hl hvars, Term.substL_comp]
      refine Term.substL_congr ū (fun x hx => ?_)
      rw [Subst.app_comp]
      by_cases hxs : x ∈ xs
      · rw [app_eraseL_mem hxs]
        obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hxs
        have := Subst.zip_app_get xs w hnd i hi (by omega)
        show (Subst.zip xs w).app _ = _
        rw [this]
        have hw' := congrArg (fun l => l[i]?) hw
        simp only [List.getElem?_map, List.getElem?_eq_getElem hi, Option.map_some] at hw'
        rw [List.getElem?_eq_getElem (by omega)] at hw'
        exact (Option.some.inj hw').symm
      · obtain ⟨v, hv, hv', hv''⟩ := hgrp x hx hxs
        rw [app_eraseL_not hxs, hv', hρ x v hv]
        exact Term.subst_eq_self (fun z hz => by rw [hv''] at hz; cases hz)
    rw [hmem w]
    constructor
    · rintro ⟨e', bs, he', hbs, hw⟩
      obtain ⟨w', hw', rfl⟩ := of_map hbs
      rw [List.mem_singleton.mp hw]
      obtain ⟨hx, hat⟩ := atomsF_sound hB (M := asInterp E) (fun r vs h => (hlow r.sym vs).mp h) hes he'
      have hval := valsOf_eq (Agrees.sub e') hw'
      have hl : w'.length = xs.length := by rw [← hval, List.length_map]
      refine ⟨hl, ?_⟩
      rw [hinst hl hval (fun x v hv => Agrees.sub e' x v (hx x v hv))]
      exact hat _ (Agrees.sub e')
    · rintro ⟨hl, hat⟩
      -- the substitution with the tuple for its variables
      let ρ : Subst := fun x => if x ∈ xs then (Subst.zip xs w) x else σ x
      have hρx : ∀ x, x ∈ xs → ρ.app x = (Subst.zip xs w).app x := fun x hx => by simp [ρ, Subst.app, hx]
      have hρn : ∀ x, x ∉ xs → ρ.app x = σ.app x := fun x hx => by simp [ρ, Subst.app, hx]
      have hw : xs.map ρ.app = w := by
        apply List.ext_getElem (by rw [List.length_map, hl])
        intro i h₁ h₂
        rw [List.length_map] at h₁
        rw [List.getElem_map, hρx _ (List.getElem_mem h₁)]
        exact Subst.zip_app_get xs w hnd i h₁ h₂
      have hag : Agrees (e.without xs) ρ := by
        intro x v hv
        rw [Env.lookup_without] at hv
        split at hv
        · cases hv
        · rename_i hx; rw [hρn x hx]; exact ha x v hv
      rw [hinst hl hw hag] at hat
      obtain ⟨e', he', hag'⟩ := atomsF_complete hB (M := asInterp E) (fun r vs h => (hlow r.sym vs).mpr h) hes hag hat
      obtain ⟨bs, hbs⟩ := hall e' he'
      obtain ⟨w', hw', rfl⟩ := of_map hbs
      refine ⟨e', _, he', hbs, ?_⟩
      rw [← valsOf_eq hag' hw', hw]
      exact List.mem_singleton.mpr rfl
  · cases h

/-- **An aggregate of the tuples found is that of the rules**, since `agg(S)` depends on the set only (§3.4). -/
theorem aggHolds_iff (hB : BuiltinsOk P) (hA : P.AggSet) (hlow : ∀ q vs, vs ∈ low q ↔ E q vs) {k : AggKind} {d : Term}
    {zs : List (Var × Ty)} {q : PredSym} {ū : List Term} {e : Env} {S : List (List Term)} {σ : Subst} (ha : Agrees e σ)
    (h : tuplesF P low (zs.map Prod.fst) q ū e = some S) :
    (P.withModel (asInterp E)).AggHolds σ k d zs q ū ↔ P.aggregate k S = some (d.subst σ) := by
  obtain ⟨hg, hS⟩ := tuplesF_iff hB hlow ha h
  rw [List.length_map] at hS
  have hex : ∃ S' : List (List Term), ∀ w, w ∈ S' ↔ P.TupleIn (asInterp E) q
      (canonAtom (zs.map Prod.fst) (Term.substL (σ.eraseL (zs.map Prod.fst)) ū)) zs.length w := ⟨S, hS⟩
  have hcol : (P.withModel (asInterp E)).collects q
      (canonAtom (zs.map Prod.fst) (Term.substL (σ.eraseL (zs.map Prod.fst)) ū)) zs.length =
        .exhausted (Classical.choose hex) := by
    show P.collectsIn (asInterp E) _ _ _ = _
    unfold Program.collectsIn
    exact dite_eq_left hex
  have hsame : P.aggregate k (Classical.choose hex) = P.aggregate k S :=
    hA k _ _ (fun w => (Classical.choose_spec hex w).trans (hS w).symm)
  unfold Program.AggHolds
  constructor
  · rintro ⟨_, S', hS', hv⟩
    rw [hcol] at hS'
    cases hS'
    rw [← hsame]; exact hv
  · intro hv
    exact ⟨hg, _, hcol, by rw [show (P.withModel (asInterp E)).aggregate = P.aggregate from rfl, hsame]; exact hv⟩

end Tuples

/-! ### The body -/

section Body

variable {P : Program} {rows low : Sym → List (List Term)} {C : RInst → Prop} {E I : AtomSet}

/-- What the rows are to be: `low` those of the levels below, and `rows` with them those of the component. -/
structure RowsOk (P : Program) (rows low : Sym → List (List Term)) (C : RInst → Prop) (E I : AtomSet) : Prop where
  low : ∀ q vs, vs ∈ low q ↔ E q vs
  rows : ∀ q vs, vs ∈ rows q ↔ (C (P.D.instOf q vs) ∧ I q vs) ∨ (¬ C (P.D.instOf q vs) ∧ E q vs)

/-- The atoms that a call reads, as an interpretation. -/
def readIn (P : Program) (C : RInst → Prop) (E I : AtomSet) : Interp := fun r vs =>
  (C (P.D.instOf r.sym vs) ∧ I r.sym vs) ∨ (¬ C (P.D.instOf r.sym vs) ∧ E r.sym vs)

/-- A call in a body, read as an atom. -/
theorem bodyIn_call {q : PredSym} {ū : List Term} {G : Goal} {σ : Subst} {sch : Schema}
    (hl : ∀ b, q = .builtin b → P.D.builtinSig b = some sch ∧ ū.length = sch.length) :
    (Goal.call q ū G).BodyIn P C E I σ ↔ P.AtomIn (readIn P C E I) q (Term.substL σ ū) ∧ G.BodyIn P C E I σ := by
  cases q with
  | user r => exact Iff.rfl
  | builtin b =>
    obtain ⟨hs, hl⟩ := hl b rfl
    refine and_congr_left' ?_
    constructor
    · rintro ⟨sch', hs', hc⟩
      rw [hs] at hs'; cases hs'
      exact (interp_iff_completes (by rw [Term.length_substL]; exact hl)).mp hc
    · exact fun h => ⟨sch, hs, (interp_iff_completes (by rw [Term.length_substL]; exact hl)).mpr h⟩

/-- The schema of a built-in for which `atomsF` finds an answer. -/
theorem atomsF_builtin {q : PredSym} {ū : List Term} {e : Env} {es : List Env} (h : atomsF P rows q ū e = some es) :
    ∃ sch, ∀ b, q = .builtin b → P.D.builtinSig b = some sch ∧ ū.length = sch.length := by
  cases q with
  | user r => exact ⟨[], fun b e => by cases e⟩
  | builtin b =>
    unfold atomsF at h
    dsimp only at h
    split at h
    · rename_i sch hsch
      split at h
      · rename_i hl; exact ⟨sch, fun b' e => by cases e; exact ⟨hsch, hl⟩⟩
      · cases h
    · cases h

/-- A negated call, read as an atom. -/
theorem negHolds_iff {q : PredSym} {ū : List Term} {σ : Subst} (hg : Term.varsL (Term.substL σ ū) = []) :
    (P.withModel (asInterp E)).NegHolds σ q ū ↔ ¬ P.AtomIn (asInterp E) q (Term.substL σ ū) := by
  unfold Program.NegHolds
  exact (and_iff_right hg).trans Program.negatesIn_exhausted

/-- **What `solve` finds holds.** -/
theorem solve_sound {cons : List Sym} (hcons : ∀ g, P.D.conSig g ≠ none → g ∈ cons) (hB : BuiltinsOk P) (hA : P.AggSet) (hR : RowsOk P rows low C E I) :
    ∀ (G : Goal) (av : List Var) (e : Env) (es : List Env), solve P cons rows low G av e = some es →
      ∀ e', e' ∈ es → e.Ext e' ∧ ∀ σ, Agrees e' σ → G.BodyIn P C E I σ
  | .nil, av, e, es, h, e', he => by
    cases h
    rw [List.mem_singleton.mp he]
    exact ⟨.refl e, fun _ _ => trivial⟩
  | .unify t₁ t₂ G, av, e, es, h, e', he => by
    unfold solve at h
    split at h
    · rename_i v hv
      split at h
      · rename_i e₁ hm
        obtain ⟨hx, ht⟩ := matchT_sound _ _ _ _ hm
        obtain ⟨hx', hG⟩ := solve_sound hcons hB hA hR G av e₁ es h e' he
        exact ⟨hx.trans hx', fun σ hσ => ⟨(valT_eq (hσ.of_ext (hx.trans hx')) hv).trans (ht σ (hσ.of_ext hx')).symm, hG σ hσ⟩⟩
      · cases h; cases he
    · split at h
      · rename_i v hv
        split at h
        · rename_i e₁ hm
          obtain ⟨hx, ht⟩ := matchT_sound _ _ _ _ hm
          obtain ⟨hx', hG⟩ := solve_sound hcons hB hA hR G av e₁ es h e' he
          exact ⟨hx.trans hx', fun σ hσ => ⟨(ht σ (hσ.of_ext hx')).trans (valT_eq (hσ.of_ext (hx.trans hx')) hv).symm, hG σ hσ⟩⟩
        · cases h; cases he
      · cases h
  | .ex x τ G, av, e, es, h, e', he => by
    unfold solve at h
    split at h
    · cases h
    · obtain ⟨es', hes, h⟩ := Option.bind_eq_some_iff.mp h
      split at h
      · rename_i hall
        cases h
        obtain ⟨hx, hG⟩ := solve_sound hcons hB hA hR G (x :: av) e es hes e' he
        have hv := List.all_eq_true.mp hall e' he
        split at hv
        · rename_i v hl
          rw [Bool.and_eq_true, decide_eq_true_eq] at hv
          refine ⟨hx, fun σ hσ => ⟨v, ⟨fun z hz => (by rw [hv.2] at hz; cases hz), valueTy_sound hcons v τ hv.1⟩, hG _ (fun y w hy => ?_)⟩⟩
          by_cases hyx : y = x
          · subst hyx; rw [hl] at hy; cases hy; simp [Subst.app, Subst.upd]
          · rw [← hσ y w hy]; simp [Subst.app, Subst.upd, hyx]
        · cases hv
      · cases h
  | .call q ū G, av, e, es, h, e', he => by
    unfold solve at h
    obtain ⟨es₁, h₁, h₂⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨e₁, bs, he₁, hbs, hb⟩ := ((allOf_mem h₂).1 e').mp he
    obtain ⟨hx, hq⟩ := atomsF_sound hB (M := readIn P C E I) (fun r vs h => (hR.rows r.sym vs).mp h) h₁ he₁
    obtain ⟨hx', hG⟩ := solve_sound hcons hB hA hR G av e₁ bs hbs e' hb
    obtain ⟨sch, hsch⟩ := atomsF_builtin h₁
    exact ⟨hx.trans hx', fun σ hσ => (bodyIn_call hsch).mpr ⟨hq σ (hσ.of_ext hx'), hG σ hσ⟩⟩
  | .neg q ū G, av, e, es, h, e', he => by
    unfold solve at h
    split at h
    · rename_i vs hvs
      split at h
      · rename_i hg
        split at h
        · rename_i h₁
          obtain ⟨hx, hG⟩ := solve_sound hcons hB hA hR G av e es h e' he
          refine ⟨hx, fun σ hσ => ⟨?_, hG σ hσ⟩⟩
          have hv := valL_eq (hσ.of_ext hx) hvs
          refine (negHolds_iff (by rw [hv]; exact hg)).mpr (fun hq => ?_)
          obtain ⟨e₂, he₂, _⟩ := atomsF_complete hB (M := asInterp E) (fun r vs h => (hR.low r.sym vs).mpr h) h₁
            (hσ.of_ext hx) hq
          cases he₂
        · cases h; cases he
        · cases h
      · cases h
    · cases h
  | .agg k d zs q ū G, av, e, es, h, e', he => by
    unfold solve at h
    split at h
    · rename_i S hS
      split at h
      · rename_i v hv
        split at h
        · rename_i e₁ hm
          obtain ⟨hx, hd⟩ := matchT_sound _ _ _ _ hm
          obtain ⟨hx', hG⟩ := solve_sound hcons hB hA hR G av e₁ es h e' he
          refine ⟨hx.trans hx', fun σ hσ => ⟨(aggHolds_iff hB hA hR.low (hσ.of_ext (hx.trans hx')) hS).mpr ?_, hG σ hσ⟩⟩
          rw [hv, hd σ (hσ.of_ext hx')]
        · cases h; cases he
      · cases h; cases he
    · cases h

/-- **Nothing that holds is missing**: if the body holds under `σ`, `solve` has found an environment that gives the variables of `av` the same
values. -/
theorem solve_complete {cons : List Sym} (hB : BuiltinsOk P) (hA : P.AggSet) (hR : RowsOk P rows low C E I) :
    ∀ (G : Goal) (av : List Var) (e : Env) (es : List Env) (σ : Subst), solve P cons rows low G av e = some es → Agrees e σ →
      G.BodyIn P C E I σ → ∃ e' σ', e' ∈ es ∧ Agrees e' σ' ∧ ∀ x, x ∈ av → σ'.app x = σ.app x
  | .nil, av, e, es, σ, h, ha, _ => by cases h; exact ⟨e, σ, List.mem_cons_self, ha, fun _ _ => rfl⟩
  | .unify t₁ t₂ G, av, e, es, σ, h, ha, hb => by
    obtain ⟨heq, hG⟩ := hb
    unfold solve at h
    split at h
    · rename_i v hv
      obtain ⟨e₁, hm, ha₁⟩ := matchT_complete t₂ v e ha (heq.symm.trans (valT_eq ha hv))
      rw [hm] at h
      exact solve_complete hB hA hR G av e₁ es σ h ha₁ hG
    · split at h
      · rename_i v hv
        obtain ⟨e₁, hm, ha₁⟩ := matchT_complete t₁ v e ha (heq.trans (valT_eq ha hv))
        rw [hm] at h
        exact solve_complete hB hA hR G av e₁ es σ h ha₁ hG
      · cases h
  | .ex x τ G, av, e, es, σ, h, ha, hb => by
    obtain ⟨v, _, hG⟩ := hb
    unfold solve at h
    split at h
    · cases h
    · rename_i hn
      obtain ⟨es', hes, h⟩ := Option.bind_eq_some_iff.mp h
      split at h
      · cases h
        have hx₁ : x ∉ av := fun hx => hn (.inl hx)
        have ha' : Agrees e (σ.upd x v) := by
          intro y w hy
          have hyx : y ≠ x := fun e' => hn (.inr (by rw [← e', hy]; rfl))
          rw [← ha y w hy]; simp [Subst.app, Subst.upd, hyx]
        obtain ⟨e', σ', he', hag, hsame⟩ := solve_complete hB hA hR G (x :: av) e es _ hes ha' hG
        refine ⟨e', σ', he', hag, fun y hy => ?_⟩
        have hyx : y ≠ x := fun e' => hx₁ (e' ▸ hy)
        rw [hsame y (List.mem_cons_of_mem _ hy)]; simp [Subst.app, Subst.upd, hyx]
      · cases h
  | .call q ū G, av, e, es, σ, h, ha, hb => by
    unfold solve at h
    obtain ⟨es₁, h₁, h₂⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨sch, hsch⟩ := atomsF_builtin h₁
    obtain ⟨hq, hG⟩ := (bodyIn_call hsch).mp hb
    obtain ⟨e₁, he₁, ha₁⟩ := atomsF_complete hB (M := readIn P C E I) (fun r vs h => (hR.rows r.sym vs).mpr h) h₁ ha hq
    obtain ⟨hmem, hall⟩ := allOf_mem h₂
    obtain ⟨bs, hbs⟩ := hall e₁ he₁
    obtain ⟨e', σ', he', hag, hsame⟩ := solve_complete hB hA hR G av e₁ bs σ hbs ha₁ hG
    exact ⟨e', σ', (hmem e').mpr ⟨e₁, bs, he₁, hbs, he'⟩, hag, hsame⟩
  | .neg q ū G, av, e, es, σ, h, ha, hb => by
    obtain ⟨hneg, hG⟩ := hb
    unfold solve at h
    split at h
    · rename_i vs hvs
      split at h
      · rename_i hg
        have hv := valL_eq ha hvs
        have hno := (negHolds_iff (by rw [hv]; exact hg)).mp hneg
        split at h
        · exact solve_complete hB hA hR G av e es σ h ha hG
        · rename_i es₁ hne h₁
          exfalso
          cases es₁ with
          | nil => exact hne rfl
          | cons e₁ es₁ =>
            obtain ⟨hx, hq⟩ := atomsF_sound hB (M := asInterp E) (fun r vs h => (hR.low r.sym vs).mp h) h₁ List.mem_cons_self
            have := hq e₁.sub (Agrees.sub e₁)
            have he : Term.substL e₁.sub ū = Term.substL σ ū := by
              rw [hv]; exact valL_eq ((Agrees.sub e₁).of_ext hx) hvs
            rw [he] at this
            exact hno this
        · cases h
      · cases h
    · cases h
  | .agg k d zs q ū G, av, e, es, σ, h, ha, hb => by
    obtain ⟨hagg, hG⟩ := hb
    unfold solve at h
    split at h
    · rename_i S hS
      have hv := (aggHolds_iff hB hA hR.low ha hS).mp hagg
      rw [hv] at h
      obtain ⟨e₁, hm, ha₁⟩ := matchT_complete d _ e ha rfl
      dsimp only at h
      rw [hm] at h
      exact solve_complete hB hA hR G av e₁ es σ h ha₁ hG
    · cases h

end Body

end StreamLog
