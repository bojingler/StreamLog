/-
StreamLog v0.13.14, §3.4: **the next step of a search, as a function that computes**.

`SStep` is the relation of the S-rules. `next` takes the step of the head of a stack: it unifies, chooses
new variables, takes the variants of the clauses, and asks for the completions of a built-in. What a
negated call and an aggregate need, the outcome of a traversal of a level below, comes from two
functions that may also not know it (`neg`, `col`).

`next_sound`: the step that it takes is one of the rules. `next_progress`: at a well-moded branch it takes
one, unless it does not know an outcome. With Lemma 6, by which the rules leave no choice but that of names,
it is *the* step.
-/
import StreamLog.Mgu
import StreamLog.Variants
import StreamLog.SearchProgress
import StreamLog.Outcomes

namespace StreamLog

/-! ### New variables and variants -/

/-- A number above all of the list. -/
def above : List Nat → Nat
  | [] => 0
  | x :: xs => max (x + 1) (above xs)

theorem lt_above {x : Nat} : ∀ {l : List Nat}, x ∈ l → x < above l
  | y :: ys, h => by
    unfold above
    rcases List.mem_cons.mp h with rfl | h
    · omega
    · have := lt_above h
      omega

theorem above_not_mem (l : List Nat) : above l ∉ l := fun h => Nat.lt_irrefl _ (lt_above h)

/-- The renaming that exchanges the first `n` numbers with the `n` from `k` on. -/
def Ren.shift (n k : Nat) (h : n ≤ k) : Ren where
  f x := if x < n then x + k else if k ≤ x ∧ x < k + n then x - k else x
  g x := if x < n then x + k else if k ≤ x ∧ x < k + n then x - k else x
  gf x := by
    repeat' split
    all_goals omega
  fg x := by
    repeat' split
    all_goals omega

/-- A variant of the clause `c₀` at the instance `σ`, apart from the variables `avoid`. -/
def variantOf (σ : Inst) (avoid : List Var) (c₀ : List Var × Goal) : List Var × Goal :=
  let n := above (c₀.1 ++ c₀.2.vars)
  let ρ := Ren.shift n (max n (above avoid)) (Nat.le_max_left _ _)
  (c₀.1.map ρ.f, (c₀.2.ren ρ Ren.id).tsubst σ)

theorem variantList_of (σ : Inst) (avoid : List Var) : ∀ cs₀ : List (List Var × Goal),
    VariantList σ (cs₀.map (variantOf σ avoid)) cs₀
  | [] => trivial
  | _ :: cs₀ => ⟨⟨_, rfl⟩, variantList_of σ avoid cs₀⟩

theorem variantOf_apart (σ : Inst) (avoid : List Var) (c₀ : List Var × Goal) (z : Var)
    (hz : z ∈ (variantOf σ avoid c₀).1 ++ (variantOf σ avoid c₀).2.vars) : z ∉ avoid := by
  have key : ∀ x, x ∈ c₀.1 ++ c₀.2.vars →
      (Ren.shift (above (c₀.1 ++ c₀.2.vars)) (max (above (c₀.1 ++ c₀.2.vars)) (above avoid))
        (Nat.le_max_left _ _)).f x ∉ avoid := by
    intro x hx hm
    have h₁ := lt_above hx
    have h₂ := lt_above hm
    simp only [Ren.shift, h₁, ite_true] at h₂
    omega
  unfold variantOf at hz
  simp only [Goal.vars_tsubst, List.mem_append] at hz
  rcases hz with hz | hz
  · obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hz
    exact key x (List.mem_append_left _ hx)
  · rw [Goal.vars_ren] at hz
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hz
    exact key x (List.mem_append_right _ hx)

/-! ### The step -/

/-- What `next` finds at a stack. -/
inductive Next where
  /-- the step -/
  | step (Ξ : Stack)
  /-- no branch is left -/
  | empty
  /-- the head is an answer -/
  | answer (r : List Term) (Ξ : Stack)
  /-- the outcome of a traversal below is not known -/
  | unknown
  /-- no rule applies: a well-moded branch is never there -/
  | stuck

/-- **The step of the head of a stack** (§3.4). -/
def next (P : Program) (cls : Sym → List (List Var × Goal))
    (neg : PredSym → List Term → Option NegOutcome)
    (col : PredSym → List Term → Nat → Option AggOutcome) : Stack → Next
  | [] => .empty
  | (r, .nil) :: Ξ => .answer r Ξ
  | (r, .unify t₁ t₂ G) :: Ξ =>
    match unify [t₁] [t₂] with
    | some η => .step ((Term.substL η r, G.subst η) :: Ξ)
    | none => .step Ξ
  | (r, .ex x _ G) :: Ξ =>
    .step ((r, G.subst (Subst.single x (.var (above (x :: (Term.varsL r ++ G.vars)))))) :: Ξ)
  | (r, .call (.user p) ū G) :: Ξ =>
    .step (((cls p.sym).map (variantOf p.inst (Term.varsL r ++ Term.varsL ū ++ G.vars))).map
      (fun c => (r, (c.2 ▹ₚ G).subst (Subst.zip c.1 ū))) ++ Ξ)
  | (r, .call (.builtin b) ū G) :: Ξ =>
    match P.D.builtinSig b with
    | some sch =>
      if Term.varsL (pick .inp sch.modes ū) = [] then
        .step ((P.completions b (pick .inp sch.modes ū)).map
          (fun wout => (r, Goal.eqs (pick .out sch.modes ū) wout G)) ++ Ξ)
      else .stuck
    | none => .stuck
  | (r, .neg q ū G) :: Ξ =>
    if Term.varsL ū = [] then
      match neg q ū with
      | some .answer => .step Ξ
      | some .exhausted => .step ((r, G) :: Ξ)
      | some .infinite => .step ((r, .neg q ū G) :: Ξ)
      | none => .unknown
    else .stuck
  | (r, .agg k d zs p ū G) :: Ξ =>
    if (Term.varsL ū).all (· ∈ zs.map Prod.fst) then
      match col p (canonAtom (zs.map Prod.fst) ū) zs.length with
      | some (.exhausted S) =>
        match P.aggregate k S with
        | some v => if v.vars = [] then .step ((r, .unify d v G) :: Ξ) else .stuck
        | none => .step Ξ
      | some .infinite => .step ((r, .agg k d zs p ū G) :: Ξ)
      | none => .unknown
    else .stuck

/-- The root of the search for `q(vs)` is well-moded. -/
def RootOk (P : Program) (Δ : NCtx) (q : PredSym) (vs : List Term) : Prop :=
  ∃ τs, WellModed P.D Δ vs τs (rootBranch q vs)

/-- `neg` and `col` say nothing wrong about the traversals below. -/
structure Knows (P : Program) (Δ : NCtx) (neg : PredSym → List Term → Option NegOutcome)
    (col : PredSym → List Term → Nat → Option AggOutcome) : Prop where
  neg : ∀ q vs o, RootOk P Δ q vs → neg q vs = some o → P.negates q vs = o
  col : ∀ p ū n o, RootOk P Δ p ū → col p ū n = some o → P.collects p ū n = o

/-- The head of the stack is well-moded. -/
def HeadOk (P : Program) (Δ : NCtx) (Ξ : Stack) : Prop :=
  ∀ b Ξ', Ξ = b :: Ξ' → ∃ ū τs, WellModed P.D Δ ū τs b

section Heads

variable {P : Program} {Δ : NCtx} {ū : List Term} {τs : List Ty} {r : List Term} {G : Goal}

/-- A well-moded branch calls a declared predicate at an instance. -/
theorem WellModed.userCall {p : Ref} {vs : List Term}
    (hb : WellModed P.D Δ ū τs (r, .call (.user p) vs G)) :
    (∃ sig, P.D.predSig p.sym = some sig) ∧ InstSubst P.D p.inst := by
  obtain ⟨_, _, _, hG, _, _⟩ := hb.1
  cases hG with
  | call hq _ =>
    obtain ⟨_, ⟨sig₀, h₁, h₂, _⟩, _, _⟩ := hq
    exact ⟨⟨sig₀, h₁⟩, h₂⟩

/-- The sub-search of a negated call has a well-moded root. -/
theorem WellModed.negRoot {q : PredSym} {vs : List Term}
    (hb : WellModed P.D Δ ū τs (r, .neg q vs G)) (hv : Term.varsL vs = []) : RootOk P Δ q vs := by
  obtain ⟨_, _, _, hG, _, _⟩ := hb.1
  cases hG with
  | neg hq _ _ =>
    obtain ⟨sig, _, _, _, h⟩ := StreamLog.negRoot hq hv
    exact ⟨_, h⟩

/-- Well-moded roots stay so under renaming. -/
theorem RootOk.ren {q : PredSym} {vs : List Term} (h : RootOk P Δ q vs) (ρ : Ren) :
    RootOk P Δ q (vs.map (Term.ren ρ Ren.id)) := by
  obtain ⟨τs, ⟨O, Γ, hU, hG, hT, hO⟩, hσ⟩ := h
  clear hσ
  have hΔ : Δ.ren Ren.id = Δ := rfl
  have hG' := hG.ren ρ Ren.id
  rw [hΔ] at hG'
  refine ⟨τs, ⟨O.ren ρ, Γ.ren ρ, ?_, by simpa [rootBranch, Goal.ren] using hG', ?_, ?_⟩,
    Subst.empty, (Term.substL_empty _).symm⟩
  · intro x τ m hx
    exact hU (ρ.g x) τ m hx
  · show TyL P.D Δ (Γ.ren ρ) (vs.map (Term.ren ρ Ren.id)) τs
    have hT' : TyL P.D Δ Γ vs τs := hT
    clear hT hG hG' hO
    induction hT' with
    | nil => exact .nil
    | cons h _ ih =>
      have := h.ren ρ Ren.id
      rw [hΔ] at this
      exact .cons this ih
  · intro x hx
    have hx' : x ∈ Term.varsL (vs.map (Term.ren ρ Ren.id)) := hx
    rw [← Term.renL_eq_map, Term.varsL_renL] at hx'
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx'
    show O (ρ.g (ρ.f y))
    rw [ρ.gf]
    exact hO y hy

/-- The sub-search of an aggregate, at its canonical atom, has a well-moded root. -/
theorem WellModed.aggRoot {k : AggKind} {d : Term} {zs : List (Var × Ty)} {p : PredSym}
    {vs : List Term} (hb : WellModed P.D Δ ū τs (r, .agg k d zs p vs G))
    (hz : ∀ x, x ∈ Term.varsL vs → x ∈ zs.map Prod.fst) :
    RootOk P Δ p (canonAtom (zs.map Prod.fst) vs) := by
  obtain ⟨_, _, _, hG, _, _⟩ := hb.1
  cases hG with
  | agg hfr hnd hq _ htg _ _ _ =>
    obtain ⟨sig, _, _, _, h, _⟩ := StreamLog.aggRoot hq hnd hfr htg hz
    obtain ⟨π, hπ⟩ := canon_ren hnd
    rw [canonAtom_eq_ren hz hπ]
    exact RootOk.ren ⟨_, h⟩ π.inv

end Heads

section

variable {P : Program} {cls : Sym → List (List Var × Goal)}
  {neg : PredSym → List Term → Option NegOutcome}
  {col : PredSym → List Term → Nat → Option AggOutcome} {Δ : NCtx}

/-- **The step that `next` takes is one of the rules.** -/
theorem next_sound (hv : ∀ p cs, P.predVariants p cs ↔ clauseVariants P.D cls p cs)
    (hk : Knows P Δ neg col) {Ξ Ξ' : Stack} (hh : HeadOk P Δ Ξ) (h : next P cls neg col Ξ = .step Ξ') :
    SStep P Ξ Ξ' := by
  cases Ξ with
  | nil => simp [next] at h
  | cons b Ξ =>
    obtain ⟨ū₀, τs₀, hb⟩ := hh b Ξ rfl
    obtain ⟨r, G⟩ := b
    cases G with
    | nil => simp [next] at h
    | unify t₁ t₂ G =>
      simp only [next] at h
      split at h
      · rename_i η hη
        cases h
        exact .unify (unify_some hη)
      · rename_i hη
        cases h
        exact .fail (unify_none hη)
    | ex x τ G =>
      simp only [next] at h
      cases h
      have ha := above_not_mem (x :: (Term.varsL r ++ G.vars))
      exact .ex (fun e => ha (List.mem_cons_of_mem _ (List.mem_append_left _ e)))
        (fun e => ha (by rw [e]; exact List.mem_cons_self))
        (fun e => ha (List.mem_cons_of_mem _ (List.mem_append_right _ e)))
    | call p ū G =>
      cases p with
      | user p =>
        simp only [next] at h
        cases h
        obtain ⟨hs, hi⟩ := hb.userCall
        refine .call ((hv p _).mpr ⟨hs, hi, variantList_of _ _ _⟩) ?_
        intro c hc z hz
        obtain ⟨c₀, _, rfl⟩ := List.mem_map.mp hc
        exact variantOf_apart _ _ _ z hz
      | builtin b =>
        simp only [next] at h
        split at h
        · rename_i sch hsch
          split at h
          · rename_i hg
            cases h
            exact .builtin hsch hg
          · cases h
        · cases h
    | neg q ū G =>
      simp only [next] at h
      split at h
      · rename_i hg
        split at h
        · rename_i ho; cases h; exact .notYes hg (hk.neg _ _ _ (hb.negRoot hg) ho)
        · rename_i ho; cases h; exact .notNo hg (hk.neg _ _ _ (hb.negRoot hg) ho)
        · rename_i ho; cases h; exact .notDiv hg (hk.neg _ _ _ (hb.negRoot hg) ho)
        · cases h
      · cases h
    | agg k d zs p ū G =>
      simp only [next] at h
      split at h
      · rename_i hg
        have hg' : ∀ x, x ∈ Term.varsL ū → x ∈ zs.map Prod.fst := by
          simpa [List.all_eq_true] using hg
        split at h
        · rename_i S ho
          split at h
          · rename_i v hw
            split at h
            · rename_i hv₀
              cases h
              exact .aggVal hg' (hk.col _ _ _ _ (hb.aggRoot hg') ho) hw hv₀
            · cases h
          · rename_i hw
            cases h
            exact .aggNone hg' (hk.col _ _ _ _ (hb.aggRoot hg') ho) hw
        · rename_i ho; cases h; exact .aggDiv hg' (hk.col _ _ _ _ (hb.aggRoot hg') ho)
        · cases h
      · cases h

/-- **Where `next` is stuck, no rule applies.** -/
theorem next_stuck (hk : Knows P Δ neg col) {Ξ : Stack} (hh : HeadOk P Δ Ξ) (h : next P cls neg col Ξ = .stuck) :
    ¬ ∃ Ξ', SStep P Ξ Ξ' := by
  rintro ⟨Ξ', hs⟩
  cases hs with
  | unify _ => simp only [next] at h; split at h <;> cases h
  | fail _ => simp only [next] at h; split at h <;> cases h
  | ex _ _ _ => simp [next] at h
  | call _ _ => simp [next] at h
  | builtin hsch hg => simp [next, hsch, hg] at h
  | notYes hg _ | notNo hg _ | notDiv hg _ =>
    simp only [next, hg, ite_true] at h
    split at h <;> cases h
  | aggVal hg ho ha hv₀ =>
    rename_i zs _ _ _ _ _ _ _
    simp only [next] at h
    split at h
    · split at h
      · rename_i S' ho'
        obtain ⟨_, _, hb⟩ := hh _ _ rfl
        rw [hk.col _ _ _ _ (hb.aggRoot hg) ho'] at ho
        cases ho
        rw [ha] at h
        simp [hv₀] at h
      · cases h
      · cases h
    · rename_i hn
      exact hn (by simpa [List.all_eq_true] using hg)
  | aggNone hg ho ha =>
    simp only [next] at h
    split at h
    · split at h
      · rename_i S' ho'
        obtain ⟨_, _, hb⟩ := hh _ _ rfl
        rw [hk.col _ _ _ _ (hb.aggRoot hg) ho'] at ho
        cases ho
        rw [ha] at h
        cases h
      · cases h
      · cases h
    · rename_i hn
      exact hn (by simpa [List.all_eq_true] using hg)
  | aggDiv hg ho =>
    simp only [next] at h
    split at h
    · split at h
      · rename_i S' ho'
        obtain ⟨_, _, hb⟩ := hh _ _ rfl
        rw [hk.col _ _ _ _ (hb.aggRoot hg) ho'] at ho
        cases ho
      · cases h
      · cases h
    · rename_i hn
      exact hn (by simpa [List.all_eq_true] using hg)

/-- **At a well-moded branch that is no answer, `next` takes a step**, unless it does not know the outcome of a
traversal of a level below. -/
theorem next_progress (hv : ∀ p cs, P.predVariants p cs ↔ clauseVariants P.D cls p cs)
    (hA : P.AggTyped) (hk : Knows P Δ neg col) {ū : List Term} {τs : List Ty} {b : Branch}
    (Ξ : Stack) (hb : WellModed P.D Δ ū τs b) (hna : b.2 ≠ .nil) :
    (∃ Ξ', next P cls neg col (b :: Ξ) = .step Ξ' ∧ SStep P (b :: Ξ) Ξ') ∨
      next P cls neg col (b :: Ξ) = .unknown := by
  have hh : HeadOk P Δ (b :: Ξ) := fun _ _ e => by cases e; exact ⟨_, _, hb⟩
  cases h : next P cls neg col (b :: Ξ) with
  | step Ξ' => exact .inl ⟨Ξ', rfl, next_sound hv hk hh h⟩
  | unknown => exact .inr rfl
  | stuck =>
    exact absurd (lemma5_b_progress mguExists (variantsExist_of_clauses hv) hA Ξ hb hna)
      (next_stuck hk hh h)
  | empty =>
    obtain ⟨r, G⟩ := b
    cases G with
    | call p ū G => cases p <;> simp only [next] at h <;> repeat' split at h
                    all_goals cases h
    | nil => exact absurd rfl hna
    | _ => simp only [next] at h <;> repeat' split at h
           all_goals cases h
  | answer r Ξ' =>
    obtain ⟨r, G⟩ := b
    cases G with
    | call p ū G => cases p <;> simp only [next] at h <;> repeat' split at h
                    all_goals cases h
    | nil => exact absurd rfl hna
    | _ => simp only [next] at h <;> repeat' split at h
           all_goals cases h

end

end StreamLog
