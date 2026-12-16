/-
StreamLog v0.12.1, §3.4: **the outcomes of the sub-searches exist, level by level.** S-NOT and
S-AGG read the outcome of the traversal of a sub-search; in the mechanization the outcomes are
parameters of the program (`negates`, `collects`), and Theorem 5 of v0.12 assumes that they are
those of the traversals (`Program.SubSearchOk`). §3.4 says that the rules are well-defined,
level by level: a sub-search of a stratified program asks only for outcomes of lower levels.

This module builds such outcomes for every program and proves `Program.SubSearchOk` of the
result (`Program.leveled`):

* the outcome of a traversal as a function of it (`negOfTrav`, `collOfTrav`);
* the traversal of a query of level `L` reads outcomes only of predicates below `L`
  (`Trav.outcomes`), and that of a built-in none (`Trav.basic`);
* the programs of the levels (`Program.outLev`): level `n + 1` keeps the outcomes below `n`
  and takes the others from the traversals of level `n`; `Program.leveled` takes each from the
  level just above it;
* each level is `Program.OkC`, so the traversals of its typed queries have typed answers, and
  the values of aggregates are typed (`Program.AggValues`);
* an aggregate's outcome is read at its canonical atom and must serve every atom with that
  form: the traversals of two such atoms are renamings of one another (`Ren.extend`,
  `Trav.ren`), and their tuples, ground, are the same.
-/
import StreamLog.Theorem4v12

namespace StreamLog

/-! ### The outcome of a traversal -/

open Classical in
/-- The outcome of a negated call whose traversal is `T` (S-NOT): an answer, exhausted with
none, or neither. -/
noncomputable def negOfTrav (T : IterCfg → Prop) : NegOutcome :=
  if ∃ Ξ Y, T (Ξ, Y) ∧ Y ≠ [] then .answer else if T ([], []) then .exhausted else .infinite

open Classical in
/-- The outcome of an aggregate whose atom, its `n` tuple variables numbered `0, …, n - 1`,
has the traversal `T` (S-AGG): the tuples of the answers of an exhausted traversal, or none. -/
noncomputable def collOfTrav (T : IterCfg → Prop) (n : Nat) : AggOutcome :=
  if h : ∃ Y, T ([], Y) then
    .exhausted ((Classical.choose h).map (fun η => (List.range n).map η.app))
  else .infinite

theorem negOfTrav_answer {T : IterCfg → Prop} (h : negOfTrav T = .answer) :
    ∃ Ξ Y, T (Ξ, Y) ∧ Y ≠ [] := by
  unfold negOfTrav at h
  split at h
  · assumption
  · split at h <;> cases h

theorem negOfTrav_exhausted {T : IterCfg → Prop} (h : negOfTrav T = .exhausted) : T ([], []) := by
  unfold negOfTrav at h
  split at h
  · cases h
  · split at h
    · assumption
    · cases h

theorem negOfTrav_infinite {T : IterCfg → Prop} (h : negOfTrav T = .infinite) :
    ∀ c, T c → c.1 ≠ [] ∧ c.2 = [] := by
  unfold negOfTrav at h
  split at h
  · cases h
  · rename_i hn
    split at h
    · cases h
    · rename_i he
      intro c hc
      obtain ⟨Ξ, Y⟩ := c
      have h2 : Y = [] := Classical.byContradiction fun hne => hn ⟨Ξ, Y, hc, hne⟩
      refine ⟨fun h1 => he ?_, h2⟩
      simp only at h1
      subst h1
      subst h2
      exact hc

theorem collOfTrav_exhausted {T : IterCfg → Prop} {n : Nat} {S : List (List Term)}
    (h : collOfTrav T n = .exhausted S) :
    ∃ Y, T ([], Y) ∧ S = Y.map (fun η => (List.range n).map η.app) := by
  unfold collOfTrav at h
  split at h
  · rename_i hY
    injection h with h
    exact ⟨_, Classical.choose_spec hY, h.symm⟩
  · cases h

theorem collOfTrav_infinite {T : IterCfg → Prop} {n : Nat} (h : collOfTrav T n = .infinite) :
    ∀ Y, ¬ T ([], Y) := by
  unfold collOfTrav at h
  split at h
  · cases h
  · rename_i hY
    exact fun Y hT => hY ⟨Y, hT⟩

/-! ### The search reads outcomes only below its level -/

/-- The program `P` with the outcomes `N` of negated calls and `C` of aggregates. -/
def Program.withOutcomes (P : Program) (N : PredSym → List Term → NegOutcome)
    (C : PredSym → List Term → Nat → AggOutcome) : Program :=
  { P with negates := N, collects := C }

theorem Program.withOutcomes_self (P : Program) : P.withOutcomes P.negates P.collects = P := by
  cases P; rfl

theorem Program.VariantsOf.withOutcomes {P : Program} {cls : Sym → List (List Var × Goal)}
    (h : P.VariantsOf cls) (N : PredSym → List Term → NegOutcome)
    (C : PredSym → List Term → Nat → AggOutcome) : (P.withOutcomes N C).VariantsOf cls :=
  ⟨h.pred, h.proc⟩

/-- Two families of outcomes agree on the built-ins and the predicates below `L`. -/
def OutAgree (ℓ : Sym → Nat) (L : Nat) (N₁ N₂ : PredSym → List Term → NegOutcome)
    (C₁ C₂ : PredSym → List Term → Nat → AggOutcome) : Prop :=
  ∀ q, q.Below ℓ L → N₁ q = N₂ q ∧ C₁ q = C₂ q

theorem OutAgree.symm {ℓ : Sym → Nat} {L : Nat} {N₁ N₂ : PredSym → List Term → NegOutcome}
    {C₁ C₂ : PredSym → List Term → Nat → AggOutcome} (h : OutAgree ℓ L N₁ N₂ C₁ C₂) :
    OutAgree ℓ L N₂ N₁ C₂ C₁ := fun q hq => ⟨(h q hq).1.symm, (h q hq).2.symm⟩

/-- Every branch of the stack is at level `L`. -/
def Stack.Strat (ℓ : Sym → Nat) (L : Nat) (Ξ : Stack) : Prop := ∀ b, b ∈ Ξ → b.2.Strat ℓ L

/-- Every branch of the stack has a basic goal (no call of a predicate, no negated call, no
aggregate). -/
def Stack.Basic (Ξ : Stack) : Prop := ∀ b, b ∈ Ξ → b.2.Basic

section Congr

variable {P : Program} {cls : Sym → List (List Var × Goal)} {ℓ : Sym → Nat} {L : Nat}

/-- **The search stays within the level of its query**, on stacks (as `HChild.strat`). -/
theorem SStep.strat (hv : P.VariantsOf cls) (hs : Stratified cls ℓ) {Ξ Ξ' : Stack}
    (h : SStep P Ξ Ξ') (hΞ : Stack.Strat ℓ L Ξ) : Stack.Strat ℓ L Ξ' := by
  have tail : ∀ {b : Branch} {Ξ₀ : Stack}, Stack.Strat ℓ L (b :: Ξ₀) → Stack.Strat ℓ L Ξ₀ :=
    fun h b hb => h b (List.mem_cons_of_mem _ hb)
  have head : ∀ {b : Branch} {Ξ₀ : Stack}, Stack.Strat ℓ L (b :: Ξ₀) → b.2.Strat ℓ L :=
    fun h => h _ List.mem_cons_self
  have cons : ∀ {b : Branch} {Ξ₀ : Stack}, b.2.Strat ℓ L → Stack.Strat ℓ L Ξ₀ →
      Stack.Strat ℓ L (b :: Ξ₀) := by
    intro b Ξ₀ hb hΞ₀ b' hb'
    rcases List.mem_cons.1 hb' with rfl | hb'
    · exact hb
    · exact hΞ₀ b' hb'
  cases h with
  | unify _ => exact cons (Goal.Strat.subst _ (head hΞ)) (tail hΞ)
  | fail _ => exact tail hΞ
  | ex _ _ _ => exact cons (Goal.Strat.subst _ (head hΞ)) (tail hΞ)
  | call hpv _ =>
    intro b hb
    rcases List.mem_append.1 hb with hb | hb
    · obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hb
      have h0 := head hΞ
      obtain ⟨_, _, hcs⟩ := hv.pred _ _ hpv
      obtain ⟨c₀, hc₀, ρ, ν, rfl⟩ := hcs _ hc
      exact Goal.Strat.subst _ (Goal.Strat.thread
        ((((hs _ _ hc₀).ren ρ ν).tsubst _).mono h0.1) h0.2)
    · exact tail hΞ b hb
  | @builtin r _ _ G _ _ _ _ =>
    intro b hb
    rcases List.mem_append.1 hb with hb | hb
    · obtain ⟨w, _, rfl⟩ := List.mem_map.1 hb
      exact Goal.Strat.eqs (G := G) (head hΞ) _ _
    · exact tail hΞ b hb
  | notYes _ _ => exact tail hΞ
  | notNo _ _ => exact cons (head hΞ).2 (tail hΞ)
  | notDiv _ _ => exact hΞ
  | aggVal _ _ _ _ => exact cons (head hΞ).2 (tail hΞ)
  | aggNone _ _ _ => exact tail hΞ
  | aggDiv _ _ => exact hΞ

/-- **A step reads outcomes only below the level of the stack.** -/
theorem SStep.outcomes {N₁ N₂ : PredSym → List Term → NegOutcome}
    {C₁ C₂ : PredSym → List Term → Nat → AggOutcome} (hag : OutAgree ℓ L N₁ N₂ C₁ C₂)
    {Ξ Ξ' : Stack} (hΞ : Stack.Strat ℓ L Ξ) (h : SStep (P.withOutcomes N₁ C₁) Ξ Ξ') :
    SStep (P.withOutcomes N₂ C₂) Ξ Ξ' := by
  have head : ∀ {b : Branch} {Ξ₀ : Stack}, Stack.Strat ℓ L (b :: Ξ₀) → b.2.Strat ℓ L :=
    fun h => h _ List.mem_cons_self
  cases h with
  | unify hη => exact .unify hη
  | fail hn => exact .fail hn
  | ex h₁ h₂ h₃ => exact .ex h₁ h₂ h₃
  | call hpv hfr => exact .call hpv hfr
  | builtin hb hin => exact .builtin hb hin
  | @notYes r q ū G _ hv hn =>
    have hq := (head hΞ).1
    exact .notYes hv (by show N₂ q ū = .answer; rw [← (hag q hq).1]; exact hn)
  | @notNo r q ū G _ hv hn =>
    have hq := (head hΞ).1
    exact .notNo hv (by show N₂ q ū = .exhausted; rw [← (hag q hq).1]; exact hn)
  | @notDiv r q ū G _ hv hn =>
    have hq := (head hΞ).1
    exact .notDiv hv (by show N₂ q ū = .infinite; rw [← (hag q hq).1]; exact hn)
  | @aggVal r k d zs p ū G _ S v hz hc ha hv =>
    have hq := (head hΞ).1
    exact .aggVal hz (by
      show C₂ p (canonAtom (zs.map Prod.fst) ū) zs.length = .exhausted S
      rw [← (hag p hq).2]; exact hc) ha hv
  | @aggNone r k d zs p ū G _ S hz hc ha =>
    have hq := (head hΞ).1
    exact .aggNone hz (by
      show C₂ p (canonAtom (zs.map Prod.fst) ū) zs.length = .exhausted S
      rw [← (hag p hq).2]; exact hc) ha
  | @aggDiv r k d zs p ū G _ hz hc =>
    have hq := (head hΞ).1
    exact .aggDiv hz (by
      show C₂ p (canonAtom (zs.map Prod.fst) ū) zs.length = .infinite
      rw [← (hag p hq).2]; exact hc)

theorem DStep.strat (hv : P.VariantsOf cls) (hs : Stratified cls ℓ) {ū : List Term}
    {c c' : IterCfg} (h : DStep P ū c c') (hc : Stack.Strat ℓ L c.1) : Stack.Strat ℓ L c'.1 := by
  cases h with
  | step hs' => exact SStep.strat hv hs hs' hc
  | yield _ => exact fun b hb => hc b (List.mem_cons_of_mem _ hb)

/-- **The traversal of a query of level `L` reads outcomes only below `L`.** -/
theorem Trav.outcomes (hv : P.VariantsOf cls) (hs : Stratified cls ℓ)
    {N₁ N₂ : PredSym → List Term → NegOutcome} {C₁ C₂ : PredSym → List Term → Nat → AggOutcome}
    (hag : OutAgree ℓ L N₁ N₂ C₁ C₂) {q : PredSym} {ū : List Term}
    (hroot : (Goal.call q ū .nil).Strat ℓ L) {c : IterCfg}
    (h : Trav (P.withOutcomes N₁ C₁) q ū c) :
    Trav (P.withOutcomes N₂ C₂) q ū c ∧ Stack.Strat ℓ L c.1 := by
  unfold Trav at h ⊢
  induction h with
  | refl =>
    refine ⟨.refl, fun b hb => ?_⟩
    rw [List.mem_singleton.1 hb]
    exact hroot
  | tail _ hd ih =>
    refine ⟨ih.1.tail ?_, DStep.strat (hv.withOutcomes N₁ C₁) hs hd ih.2⟩
    cases hd with
    | step hs' => exact .step (hs'.outcomes hag ih.2)
    | yield hη => exact .yield hη

theorem Trav.outcomes_iff (hv : P.VariantsOf cls) (hs : Stratified cls ℓ)
    {N₁ N₂ : PredSym → List Term → NegOutcome} {C₁ C₂ : PredSym → List Term → Nat → AggOutcome}
    (hag : OutAgree ℓ L N₁ N₂ C₁ C₂) {q : PredSym} {ū : List Term}
    (hroot : (Goal.call q ū .nil).Strat ℓ L) :
    Trav (P.withOutcomes N₁ C₁) q ū = Trav (P.withOutcomes N₂ C₂) q ū :=
  funext fun _ => propext ⟨fun h => (Trav.outcomes hv hs hag hroot h).1,
    fun h => (Trav.outcomes hv hs hag.symm hroot h).1⟩

/-- A step from a stack of basic goals reads no outcome. -/
theorem SStep.basic {N₁ N₂ : PredSym → List Term → NegOutcome}
    {C₁ C₂ : PredSym → List Term → Nat → AggOutcome} {Ξ Ξ' : Stack} (hΞ : Stack.Basic Ξ)
    (h : SStep (P.withOutcomes N₁ C₁) Ξ Ξ') :
    SStep (P.withOutcomes N₂ C₂) Ξ Ξ' ∧ Stack.Basic Ξ' := by
  have tail : ∀ {b : Branch} {Ξ₀ : Stack}, Stack.Basic (b :: Ξ₀) → Stack.Basic Ξ₀ :=
    fun h b hb => h b (List.mem_cons_of_mem _ hb)
  have head : ∀ {b : Branch} {Ξ₀ : Stack}, Stack.Basic (b :: Ξ₀) → b.2.Basic :=
    fun h => h _ List.mem_cons_self
  have cons : ∀ {b : Branch} {Ξ₀ : Stack}, b.2.Basic → Stack.Basic Ξ₀ →
      Stack.Basic (b :: Ξ₀) := by
    intro b Ξ₀ hb hΞ₀ b' hb'
    rcases List.mem_cons.1 hb' with rfl | hb'
    · exact hb
    · exact hΞ₀ b' hb'
  cases h with
  | unify hη => exact ⟨.unify hη, cons (Goal.Basic.subst _ (head hΞ)) (tail hΞ)⟩
  | fail hn => exact ⟨.fail hn, tail hΞ⟩
  | ex h₁ h₂ h₃ => exact ⟨.ex h₁ h₂ h₃, cons (Goal.Basic.subst _ (head hΞ)) (tail hΞ)⟩
  | call _ _ => exact (head hΞ).elim
  | @builtin r _ _ G _ _ hb hin =>
    refine ⟨.builtin hb hin, fun b hb' => ?_⟩
    rcases List.mem_append.1 hb' with hb' | hb'
    · obtain ⟨w, _, rfl⟩ := List.mem_map.1 hb'
      exact Goal.Basic.eqs (G := G) (head hΞ) _ _
    · exact tail hΞ b hb'
  | notYes _ _ => exact (head hΞ).elim
  | notNo _ _ => exact (head hΞ).elim
  | notDiv _ _ => exact (head hΞ).elim
  | aggVal _ _ _ _ => exact (head hΞ).elim
  | aggNone _ _ _ => exact (head hΞ).elim
  | aggDiv _ _ => exact (head hΞ).elim

/-- **The traversal of a built-in query reads no outcome.** -/
theorem Trav.basic {N₁ N₂ : PredSym → List Term → NegOutcome}
    {C₁ C₂ : PredSym → List Term → Nat → AggOutcome} {b : Sym} {ū : List Term} :
    Trav (P.withOutcomes N₁ C₁) (.builtin b) ū = Trav (P.withOutcomes N₂ C₂) (.builtin b) ū := by
  have one : ∀ {N₁ N₂ : PredSym → List Term → NegOutcome}
      {C₁ C₂ : PredSym → List Term → Nat → AggOutcome} {c : IterCfg},
      Trav (P.withOutcomes N₁ C₁) (.builtin b) ū c →
      Trav (P.withOutcomes N₂ C₂) (.builtin b) ū c ∧ Stack.Basic c.1 := by
    intro N₁ N₂ C₁ C₂ c h
    unfold Trav at h ⊢
    induction h with
    | refl =>
      refine ⟨.refl, fun b' hb => ?_⟩
      rw [List.mem_singleton.1 hb]
      exact trivial
    | tail _ hd ih =>
      cases hd with
      | step hs' =>
        obtain ⟨h₂, hb⟩ := hs'.basic ih.2
        exact ⟨ih.1.tail (.step h₂), hb⟩
      | yield hη =>
        exact ⟨ih.1.tail (.yield hη), fun b' hb => ih.2 b' (List.mem_cons_of_mem _ hb)⟩
  exact funext fun _ => propext ⟨fun h => (one h).1, fun h => (one h).1⟩

end Congr

/-! ### The programs of the levels -/

/-- The level of a predicate: that of a user predicate, `0` for a built-in. -/
def PredSym.level (ℓ : Sym → Nat) : PredSym → Nat
  | .builtin _ => 0
  | .user r => ℓ r.sym

theorem PredSym.below_level (ℓ : Sym → Nat) : ∀ q : PredSym, q.Below ℓ (q.level ℓ + 1)
  | .builtin _ => trivial
  | .user _ => Nat.lt_succ_self _

theorem PredSym.root_strat (ℓ : Sym → Nat) (ū : List Term) :
    ∀ q : PredSym, (Goal.call q ū .nil).Strat ℓ (q.level ℓ)
  | .builtin _ => trivial
  | .user _ => ⟨Nat.le_refl _, trivial⟩

theorem PredSym.not_below_level (ℓ : Sym → Nat) {r : Ref} :
    ¬ (PredSym.user r).Below ℓ ((PredSym.user r).level ℓ) := Nat.lt_irrefl _

open Classical in
/-- **The programs of the levels.** Level `0` takes the outcomes of the built-ins from their
traversals (which read no outcome); level `n + 1` keeps the outcomes of level `n` below `n`
and takes the others from the traversals of level `n`. -/
noncomputable def Program.outLev (P : Program) (ℓ : Sym → Nat) : Nat → Program
  | 0 => P.withOutcomes
      (fun q vs => match q with
        | .builtin _ => negOfTrav (Trav P q vs)
        | .user _ => P.negates q vs)
      (fun q a k => match q with
        | .builtin _ => collOfTrav (Trav P q a) k
        | .user _ => P.collects q a k)
  | n + 1 => P.withOutcomes
      (fun q vs => if q.Below ℓ n then (P.outLev ℓ n).negates q vs
        else negOfTrav (Trav (P.outLev ℓ n) q vs))
      (fun q a k => if q.Below ℓ n then (P.outLev ℓ n).collects q a k
        else collOfTrav (Trav (P.outLev ℓ n) q a) k)

/-- **The program with the outcomes of the sub-searches** (§3.4): the outcome of a sub-search
of a predicate is taken at the level just above it. -/
noncomputable def Program.leveled (P : Program) (ℓ : Sym → Nat) : Program :=
  P.withOutcomes (fun q vs => (P.outLev ℓ (q.level ℓ + 1)).negates q vs)
    (fun q a k => (P.outLev ℓ (q.level ℓ + 1)).collects q a k)

section Levels

variable {P : Program} {ℓ : Sym → Nat}

theorem Program.outLev_eq (P : Program) (ℓ : Sym → Nat) (n : Nat) :
    P.outLev ℓ n = P.withOutcomes (P.outLev ℓ n).negates (P.outLev ℓ n).collects := by
  cases n <;> rfl

open Classical in
theorem Program.outLev_succ_below {n : Nat} {q : PredSym} (hq : q.Below ℓ n) :
    (P.outLev ℓ (n + 1)).negates q = (P.outLev ℓ n).negates q ∧
      (P.outLev ℓ (n + 1)).collects q = (P.outLev ℓ n).collects q := by
  constructor
  · funext vs
    show (if q.Below ℓ n then _ else _) = _
    split
    · rfl
    · contradiction
  · funext a k
    show (if q.Below ℓ n then _ else _) = _
    split
    · rfl
    · contradiction

open Classical in
theorem Program.outLev_succ_not_below {n : Nat} {q : PredSym} (hq : ¬ q.Below ℓ n) :
    (P.outLev ℓ (n + 1)).negates q = (fun vs => negOfTrav (Trav (P.outLev ℓ n) q vs)) ∧
      (P.outLev ℓ (n + 1)).collects q =
        (fun a k => collOfTrav (Trav (P.outLev ℓ n) q a) k) := by
  constructor
  · funext vs
    show (if q.Below ℓ n then _ else _) = _
    split
    · contradiction
    · rfl
  · funext a k
    show (if q.Below ℓ n then _ else _) = _
    split
    · contradiction
    · rfl

/-- The outcomes below a level do not change at the levels above it. -/
theorem Program.outLev_stable {n : Nat} {q : PredSym} (hq : q.Below ℓ n) :
    ∀ m, n ≤ m → (P.outLev ℓ m).negates q = (P.outLev ℓ n).negates q ∧
      (P.outLev ℓ m).collects q = (P.outLev ℓ n).collects q := by
  intro m hm
  induction m with
  | zero =>
    obtain rfl : n = 0 := Nat.le_zero.1 hm
    exact ⟨rfl, rfl⟩
  | succ m ih =>
    by_cases e : n = m + 1
    · subst e; exact ⟨rfl, rfl⟩
    · have hnm : n ≤ m := by omega
      obtain ⟨h₁, h₂⟩ := Program.outLev_succ_below (P := P) (hq.mono hnm)
      obtain ⟨i₁, i₂⟩ := ih hnm
      exact ⟨h₁.trans i₁, h₂.trans i₂⟩

/-- The program with the outcomes of the sub-searches agrees with level `L` below `L`. -/
theorem Program.leveled_agree (L : Nat) :
    OutAgree ℓ L (P.leveled ℓ).negates (P.outLev ℓ L).negates (P.leveled ℓ).collects
      (P.outLev ℓ L).collects := by
  intro q hq
  have hq₁ := PredSym.below_level ℓ q
  have hle : q.level ℓ + 1 ≤ L ∨ q.level ℓ = 0 := by
    cases q with
    | builtin => exact Or.inr rfl
    | user r => exact Or.inl hq
  have e₁ : (P.leveled ℓ).negates q = (P.outLev ℓ (q.level ℓ + 1)).negates q := rfl
  have e₂ : (P.leveled ℓ).collects q = (P.outLev ℓ (q.level ℓ + 1)).collects q := rfl
  rcases hle with hle | h0
  · obtain ⟨s₁, s₂⟩ := Program.outLev_stable (P := P) hq₁ L hle
    exact ⟨e₁.trans s₁.symm, e₂.trans s₂.symm⟩
  · -- a built-in: its outcomes are those of level `0` at every level
    cases q with
    | user r =>
      have : ℓ r.sym < L := hq
      obtain ⟨s₁, s₂⟩ := Program.outLev_stable (P := P) hq₁ L (by simp [PredSym.level] at h0 ⊢; omega)
      exact ⟨e₁.trans s₁.symm, e₂.trans s₂.symm⟩
    | builtin b =>
      have hb : (PredSym.builtin b).Below ℓ 0 := trivial
      obtain ⟨a₁, a₂⟩ := Program.outLev_stable (P := P) hb (0 + 1) (Nat.zero_le _)
      obtain ⟨b₁, b₂⟩ := Program.outLev_stable (P := P) hb L (Nat.zero_le _)
      exact ⟨e₁.trans (a₁.trans b₁.symm), e₂.trans (a₂.trans b₂.symm)⟩

/-- **The traversal of a query reads the outcomes of the levels below it**: in the program with
the outcomes of the sub-searches, it is the traversal at the level of the query. -/
theorem Program.trav_leveled {cls : Sym → List (List Var × Goal)} (hv : P.VariantsOf cls)
    (hs : Stratified cls ℓ) (q : PredSym) (ū : List Term) :
    Trav (P.leveled ℓ) q ū = Trav (P.outLev ℓ (q.level ℓ)) q ū := by
  rw [Program.outLev_eq P ℓ (q.level ℓ)]
  exact Trav.outcomes_iff hv hs (Program.leveled_agree (q.level ℓ)) (PredSym.root_strat ℓ ū q)

/-- **The outcomes are those of the traversals**: in the program with the outcomes of the
sub-searches, the outcome of every negated call is that of its traversal. -/
theorem Program.leveled_negates {cls : Sym → List (List Var × Goal)} (hv : P.VariantsOf cls)
    (hs : Stratified cls ℓ) (q : PredSym) (vs : List Term) :
    (P.leveled ℓ).negates q vs = negOfTrav (Trav (P.leveled ℓ) q vs) := by
  cases q with
  | builtin b =>
    have hb : (PredSym.builtin b).Below ℓ 0 := trivial
    obtain ⟨a₁, _⟩ := Program.outLev_stable (P := P) hb (0 + 1) (Nat.zero_le _)
    show (P.outLev ℓ (0 + 1)).negates (.builtin b) vs = _
    rw [a₁]
    show negOfTrav (Trav P (.builtin b) vs) = _
    have e : Trav P (.builtin b) vs = Trav (P.leveled ℓ) (.builtin b) vs := by
      conv => lhs; rw [← Program.withOutcomes_self P]
      exact Trav.basic
    rw [e]
  | user r =>
    show (P.outLev ℓ (ℓ r.sym + 1)).negates (.user r) vs = _
    have hnb : ¬ (PredSym.user r).Below ℓ (ℓ r.sym) := Nat.lt_irrefl _
    rw [(Program.outLev_succ_not_below (P := P) hnb).1, Program.trav_leveled hv hs]
    rfl

/-- **The outcomes are those of the traversals**, for aggregates: the outcome at an atom is that
of its traversal. -/
theorem Program.leveled_collects {cls : Sym → List (List Var × Goal)} (hv : P.VariantsOf cls)
    (hs : Stratified cls ℓ) (q : PredSym) (a : List Term) (k : Nat) :
    (P.leveled ℓ).collects q a k = collOfTrav (Trav (P.leveled ℓ) q a) k := by
  cases q with
  | builtin b =>
    have hb : (PredSym.builtin b).Below ℓ 0 := trivial
    obtain ⟨_, a₂⟩ := Program.outLev_stable (P := P) hb (0 + 1) (Nat.zero_le _)
    show (P.outLev ℓ (0 + 1)).collects (.builtin b) a k = _
    rw [a₂]
    show collOfTrav (Trav P (.builtin b) a) k = _
    have e : Trav P (.builtin b) a = Trav (P.leveled ℓ) (.builtin b) a := by
      conv => lhs; rw [← Program.withOutcomes_self P]
      exact Trav.basic
    rw [e]
  | user r =>
    show (P.outLev ℓ (ℓ r.sym + 1)).collects (.user r) a k = _
    have hnb : ¬ (PredSym.user r).Below ℓ (ℓ r.sym) := Nat.lt_irrefl _
    rw [(Program.outLev_succ_not_below (P := P) hnb).2, Program.trav_leveled hv hs]
    rfl

end Levels

/-! ### The canonical atom of an aggregate is a renaming of the atom -/

theorem Term.ren_inv (ρ : Ren) (t : Term) : (t.ren ρ.inv Ren.id).ren ρ Ren.id = t := by
  rw [Term.ren_ren, Ren.id_comp_id]
  have := Term.map_ren_fixed (ρ.inv.comp ρ) (ts := [t]) (fun y _ => ρ.fg y)
  simpa using this

/-- Some renaming sends the positions `0, …, n - 1` to the tuple variables. -/
theorem canon_ren {xs : List Var} (hnd : xs.Nodup) :
    ∃ π : Ren, (List.range xs.length).map π.f = xs := by
  obtain ⟨π, hπ, _⟩ := Ren.extend (fun i => xs.getD i 0) (List.range xs.length ++ xs)
    (List.range xs.length)
    (fun a ha b hb e => by
      simp only [List.mem_range] at ha hb
      simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem ha,
        List.getElem?_eq_getElem hb, Option.getD_some] at e
      exact (List.Nodup.getElem_inj hnd).mp e)
    (fun a ha => by
      refine ⟨List.mem_append_left _ ha, List.mem_append_right _ ?_⟩
      simp only [List.mem_range] at ha
      simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem ha, Option.getD_some]
      exact List.getElem_mem ha)
  refine ⟨π, List.ext_getElem (by simp) (fun i h₁ h₂ => ?_)⟩
  simp only [List.getElem_map, List.getElem_range]
  rw [hπ i (List.mem_range.2 h₂)]
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h₂]

/-- **The canonical atom is the atom renamed**: by the inverse of a renaming that sends the
positions to the tuple variables. -/
theorem canonAtom_eq_ren {xs : List Var} {ū : List Term}
    (hz : ∀ x, x ∈ Term.varsL ū → x ∈ xs) {π : Ren} (hπ : (List.range xs.length).map π.f = xs) :
    canonAtom xs ū = ū.map (Term.ren π.inv Ren.id) := by
  have hback : (ū.map (Term.ren π.inv Ren.id)).map (Term.ren π Ren.id) = ū := by
    rw [List.map_map]
    conv => rhs; rw [← List.map_id ū]
    exact List.map_congr_left (fun t _ => Term.ren_inv π t)
  have hvars : ∀ x, x ∈ Term.varsL (ū.map (Term.ren π.inv Ren.id)) →
      x ∈ List.range xs.length := by
    intro x hx
    rw [← Term.renL_eq_map, Term.varsL_renL] at hx
    obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
    have hy' := hz y hy
    rw [← hπ] at hy'
    obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hy'
    show π.g (π.f i) ∈ _
    rw [π.gf]
    exact hi
  have h := canonAtom_ren π hvars
  rw [hπ, hback] at h
  rw [h]
  unfold canonAtom tuplePositions
  rw [List.length_range]
  conv => rhs; rw [← Term.substL_empty (ū.map (Term.ren π.inv Ren.id))]
  apply Term.substL_congr
  intro x hx
  have hx' := List.mem_range.1 (hvars x hx)
  have e : (List.range xs.length).map Term.var = (List.range xs.length).map Subst.empty.app := by
    apply List.map_congr_left
    intro y _
    rfl
  rw [e]
  simp only [Subst.app, Subst.zip_map_app Subst.empty (List.mem_range.2 hx'), Option.getD_some]

/-! ### The tuples of a typed aggregate -/

theorem Program.IsValue.ofWithOutcomes {P : Program} {N : PredSym → List Term → NegOutcome}
    {C : PredSym → List Term → Nat → AggOutcome} {t : Term}
    (h : (P.withOutcomes N C).IsValue t) : P.IsValue t := by
  induction h with
  | const => exact .const
  | name => exact .name
  | con _ ih => exact .con ih
  | setv hc _ ih => exact .setv hc ih

theorem BuiltinsOk.withOutcomes {P : Program} (h : BuiltinsOk P)
    (N : PredSym → List Term → NegOutcome) (C : PredSym → List Term → Nat → AggOutcome) :
    BuiltinsOk (P.withOutcomes N C) := fun b sch hb =>
  let h' := h b sch hb
  ⟨h'.nameFree, h'.complete,
    fun vin hv => h'.sorted vin (fun v hv' => (hv v hv').ofWithOutcomes), h'.typed⟩

theorem Program.OkC.withOutcomes {P : Program} {cls : Sym → List (List Var × Goal)}
    (h : P.OkC cls) {N : PredSym → List Term → NegOutcome}
    {C : PredSym → List Term → Nat → AggOutcome} (hA : (P.withOutcomes N C).AggTyped) :
    (P.withOutcomes N C).OkC cls :=
  ⟨h.extCh, h.extFin, h.dataWF, h.extClosed, ⟨h.clauses.pred, h.clauses.proc⟩,
    h.variants.withOutcomes N C, h.bulkTyped, h.builtins.withOutcomes N C, hA⟩

/-- **Inversion over the arguments of a query**: where the instance of the arguments has values
of `Δ` in every column, each variable of the arguments has a value of `Δ` of its type. -/
theorem QArgs.vw_vars {D : Decls} {Δ' Δ : NCtx} {Γ : Ctx} {sig : List (IO × Ty)}
    {ū : List Term} {σ : Subst} (h : QArgs D Δ' Γ sig ū)
    (hw : AllVW D Δ sig (Term.substL σ ū)) :
    ∀ x, x ∈ Term.varsL ū → ∀ τ m, Γ x = some (τ, m) → VW D Δ τ (σ.app x) := by
  induction h with
  | nil => intro x hx; simp [Term.varsL] at hx
  | @cons m₀ τ sig u ū hu _ _ ih =>
    intro x hx τ' m hΓ
    rcases Term.mem_varsL_cons.mp hx with hx | hx
    · exact hu.vw_inv (hw (m₀, τ) (u.subst σ) (by simp [Term.substL])) x hx τ' m hΓ
    · refine ih (fun e v hev => hw e v ?_) x hx τ' m hΓ
      simp only [Term.substL, List.zip_cons_cons]
      exact List.mem_cons_of_mem _ hev

section Agg

variable {Q : Program} {cls : Sym → List (List Var × Goal)}

/-- **The answers of the atom of a typed aggregate have typed tuples**: the traversal of the
atom (§3.4, (p-agg)) is that of a well-moded query, whose answers are ground and typed
(Lemma 5(d)), and each tuple variable of the atom gets a value of its type. -/
theorem agg_tuples (hQ : Q.OkC cls) (hI : Q.InterpGround)
    (hvar : ∀ p cs, Q.predVariants p cs ↔ clauseVariants Q.D cls p cs)
    {Δ : NCtx} {Γ Γ₁ : Ctx} {zs : List (Var × Ty)} {q : PredSym} {ū : List Term}
    (hq : Query Q.D Δ (Γ.extL zs) q ū Γ₁) (hnd : (zs.map Prod.fst).Nodup)
    (hfr : ∀ z, z ∈ zs → Γ z.1 = none) (htg : ∀ z, z ∈ zs → Γ₁.isG z.1 = true)
    (hz : ∀ x, x ∈ Term.varsL ū → x ∈ zs.map Prod.fst) {Y : List Subst}
    (hY : Trav Q q ū ([], Y)) :
    ∀ η, η ∈ Y → ∀ z, z ∈ zs → VW Q.D Δ z.2 (η.app z.1) := by
  obtain ⟨sig, _, hqa, _, hwm, hocc⟩ := aggRoot hq hnd hfr htg hz
  have htree : TreeOk Q cls Δ ū (sig.map Prod.snd) (rootBranch q ū) := ⟨hQ.ok, hvar, hI, hwm⟩
  obtain ⟨_, A, _, hAY, hans, _, _⟩ := lemma8_exhausted htree hY
  intro η hη z hz'
  rw [← hAY] at hη
  obtain ⟨e, he, rfl⟩ := List.mem_map.1 hη
  obtain ⟨r, hn, hηr⟩ := hans e he
  obtain ⟨hg, hty⟩ := lemma5_d_answer (lemma5_c' hQ.ok hwm hn)
  have hr : Term.substL e.2 ū = r := hηr.ground_row hg
  have hall := (TyL.allVW (sig := sig) hty).2
  rw [← hr] at hall
  exact hqa.vw_vars hall z.1 (hocc z.1 (List.mem_map_of_mem hz')) z.2 .u
    (Ctx.extL_mem Ctx.empty zs hnd hz')

/-- **An aggregate's outcome, read at its canonical atom, serves the atom as it stands**: the
traversal of the atom is that of the canonical atom renamed, and its tuples, ground, are the
same. -/
theorem collOfTrav_canon (hQ : Q.OkC cls) (hI : Q.InterpGround)
    (hvar : ∀ p cs, Q.predVariants p cs ↔ clauseVariants Q.D cls p cs)
    {Δ : NCtx} {Γ Γ₁ : Ctx} {zs : List (Var × Ty)} {q : PredSym} {ū : List Term}
    (hq : Query Q.D Δ (Γ.extL zs) q ū Γ₁) (hnd : (zs.map Prod.fst).Nodup)
    (hfr : ∀ z, z ∈ zs → Γ z.1 = none) (htg : ∀ z, z ∈ zs → Γ₁.isG z.1 = true)
    (hz : ∀ x, x ∈ Term.varsL ū → x ∈ zs.map Prod.fst) {S : List (List Term)}
    (hc : collOfTrav (Trav Q q (canonAtom (zs.map Prod.fst) ū)) zs.length = .exhausted S) :
    ∃ Y, Trav Q q ū ([], Y) ∧ S = Y.map (fun η => (zs.map Prod.fst).map η.app) := by
  obtain ⟨π, hπ⟩ := canon_ren hnd
  rw [canonAtom_eq_ren hz hπ] at hc
  obtain ⟨Y₀, hT, rfl⟩ := collOfTrav_exhausted hc
  have hT' := Trav.ren π (clauseVariants_ren hvar) hQ.builtins hI hT
  have hback : (ū.map (Term.ren π.inv Ren.id)).map (Term.ren π Ren.id) = ū := by
    rw [List.map_map]
    conv => rhs; rw [← List.map_id ū]
    exact List.map_congr_left (fun t _ => Term.ren_inv π t)
  rw [hback] at hT'
  have hT'' : Trav Q q ū ([], Y₀.map (Subst.ren π)) := hT'
  refine ⟨_, hT'', ?_⟩
  have hgr := agg_tuples hQ hI hvar hq hnd hfr htg hz hT''
  rw [List.length_map] at hπ
  rw [List.map_map]
  apply List.map_congr_left
  intro η hη
  show (List.range zs.length).map η.app = (zs.map Prod.fst).map (Subst.ren π η).app
  conv => rhs; rw [← hπ]
  rw [List.map_map]
  apply List.map_congr_left
  intro i hi
  have hi' := List.mem_range.1 hi
  show η.app i = (Subst.ren π η).app (π.f i)
  rw [Subst.app_ren]
  have hzi : π.f i = zs[i].1 := by
    have := congrArg (fun l => l[i]?) hπ
    simpa [List.getElem?_map, hi'] using this
  have hvw := hgr _ (List.mem_map_of_mem hη) zs[i] (List.getElem_mem hi')
  rw [← hzi, Subst.app_ren] at hvw
  have hnil : (η.app i).vars = [] := by
    have h₁ : ((η.app i).ren π Ren.id).vars = [] := List.eq_nil_iff_forall_not_mem.2 hvw.1
    rw [Term.vars_ren] at h₁
    exact List.map_eq_nil_iff.1 h₁
  exact (Term.ren_ground π (η.app i) hnil).symm

/-- An aggregate without an exhausted traversal at its canonical atom has none at the atom. -/
theorem collOfTrav_canon_infinite (hB : BuiltinsOk Q) (hI : Q.InterpGround)
    (hVR : Q.VariantsRen) {zs : List (Var × Ty)} {q : PredSym} {ū : List Term}
    (hnd : (zs.map Prod.fst).Nodup) (hz : ∀ x, x ∈ Term.varsL ū → x ∈ zs.map Prod.fst)
    (hc : collOfTrav (Trav Q q (canonAtom (zs.map Prod.fst) ū)) zs.length = .infinite) :
    ∀ c, Trav Q q ū c → c.1 ≠ [] := by
  obtain ⟨π, hπ⟩ := canon_ren hnd
  rw [canonAtom_eq_ren hz hπ] at hc
  intro c hT hnil
  obtain ⟨Ξ, Y⟩ := c
  simp only at hnil
  subst hnil
  exact collOfTrav_infinite hc (Y.map (Subst.ren π.inv)) (Trav.ren π.inv hVR hB hI hT)

/-- **The value of an aggregate read off a traversal is typed** (`Program.AggTyped`), for a
program whose traversals have typed answers. -/
theorem aggTyped_of_trav (hQ : Q.OkC cls) (hI : Q.InterpGround)
    (hvar : ∀ p cs, Q.predVariants p cs ↔ clauseVariants Q.D cls p cs) (hAV : Q.AggValues)
    {Δ : NCtx} {Γ Γ₁ : Ctx} {k : AggKind} {zs : List (Var × Ty)} {q : PredSym}
    {ū : List Term} {S : List (List Term)} {v : Term} {τ : Ty}
    (hq : Query Q.D Δ (Γ.extL zs) q ū Γ₁) (hnd : (zs.map Prod.fst).Nodup)
    (hfr : ∀ z, z ∈ zs → Γ z.1 = none) (htg : ∀ z, z ∈ zs → Γ₁.isG z.1 = true)
    (hz : ∀ x, x ∈ Term.varsL ū → x ∈ zs.map Prod.fst) (hres : AggRes Q.D k (zs.map Prod.snd) τ)
    (hc : collOfTrav (Trav Q q (canonAtom (zs.map Prod.fst) ū)) zs.length = .exhausted S)
    (hv : Q.aggregate k S = some v) : v.vars = [] ∧ HasTy Q.D Δ Γ v τ := by
  obtain ⟨Y, hY, rfl⟩ := collOfTrav_canon hQ hI hvar hq hnd hfr htg hz hc
  have hgr := agg_tuples hQ hI hvar hq hnd hfr htg hz hY
  have hvw := hAV Δ k (zs.map Prod.snd) τ _ v hres (fun w hw => by
    obtain ⟨η, hη, rfl⟩ := List.mem_map.1 hw
    refine ⟨by simp, fun p hp => ?_⟩
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hp
    have hiz : i < zs.length := by simp at hi; omega
    simp only [List.getElem_zip, List.getElem_map]
    exact hgr η hη zs[i] (List.getElem_mem hiz)) hv
  exact ⟨List.eq_nil_iff_forall_not_mem.2 hvw.1,
    hvw.2.weaken (fun x σ m h => by simp [Ctx.empty] at h)⟩

end Agg

/-! ### Every level is well-typed, and the outcomes are those of the traversals -/

section Exist

variable {P : Program} {cls : Sym → List (List Var × Goal)} {ℓ : Sym → Nat}

/-- **Every level satisfies the standing hypotheses**: the outcomes it takes from traversals
give typed values to aggregates, because the traversals of the level below have typed answers. -/
theorem Program.outLev_okC (hP : P.OkC cls) (hI : P.InterpGround)
    (hvar : ∀ p cs, P.predVariants p cs ↔ clauseVariants P.D cls p cs) (hAV : P.AggValues) :
    ∀ n, (P.withOutcomes (P.outLev ℓ n).negates (P.outLev ℓ n).collects).OkC cls := by
  intro n
  induction n with
  | zero =>
    refine hP.withOutcomes ?_
    intro Δ Γ Γ₁ k zs q ū S v τ hq hnd hfr htg hz hres hc hv
    cases q with
    | builtin b => exact aggTyped_of_trav (Q := P) hP hI hvar hAV hq hnd hfr htg hz hres hc hv
    | user r => exact hP.aggTyped hq hnd hfr htg hz hres hc hv
  | succ n ih =>
    refine hP.withOutcomes ?_
    intro Δ Γ Γ₁ k zs q ū S v τ hq hnd hfr htg hz hres hc hv
    by_cases hb : q.Below ℓ n
    · have e := (Program.outLev_succ_below (P := P) hb).2
      have hc' : (P.outLev ℓ n).collects q (canonAtom (zs.map Prod.fst) ū) zs.length =
          .exhausted S := by
        rw [← e]; exact hc
      exact ih.aggTyped hq hnd hfr htg hz hres hc' hv
    · have e := (Program.outLev_succ_not_below (P := P) hb).2
      have hc₁ : (P.outLev ℓ (n + 1)).collects q (canonAtom (zs.map Prod.fst) ū) zs.length =
          .exhausted S := hc
      rw [e] at hc₁
      have hc' : collOfTrav (Trav (P.withOutcomes (P.outLev ℓ n).negates
          (P.outLev ℓ n).collects) q (canonAtom (zs.map Prod.fst) ū)) zs.length =
          .exhausted S := by
        rw [← Program.outLev_eq]; exact hc₁
      exact aggTyped_of_trav ih hI hvar hAV hq hnd hfr htg hz hres hc' hv

/-- The traversal of a query in the program with the outcomes of the sub-searches, as that of
the program of its level written with its outcomes. -/
theorem Program.trav_leveled' (hv : P.VariantsOf cls) (hs : Stratified cls ℓ) (q : PredSym)
    (ū : List Term) :
    Trav (P.leveled ℓ) q ū = Trav (P.withOutcomes (P.outLev ℓ (q.level ℓ)).negates
      (P.outLev ℓ (q.level ℓ)).collects) q ū := by
  rw [Program.trav_leveled hv hs, ← Program.outLev_eq]

/-- **The program with the outcomes of the sub-searches satisfies the standing hypotheses.** -/
theorem Program.leveled_okC (hP : P.OkC cls) (hI : P.InterpGround)
    (hvar : ∀ p cs, P.predVariants p cs ↔ clauseVariants P.D cls p cs) (hAV : P.AggValues)
    (hs : Stratified cls ℓ) : (P.leveled ℓ).OkC cls := by
  refine hP.withOutcomes ?_
  intro Δ Γ Γ₁ k zs q ū S v τ hq hnd hfr htg hz hres hc hv
  have hc₁ : (P.leveled ℓ).collects q (canonAtom (zs.map Prod.fst) ū) zs.length = .exhausted S := hc
  rw [Program.leveled_collects hP.variants hs, Program.trav_leveled' hP.variants hs] at hc₁
  exact aggTyped_of_trav (Program.outLev_okC hP hI hvar hAV _) hI hvar hAV hq hnd hfr htg hz
    hres hc₁ hv

/-- **The outcomes of the sub-searches exist** (§3.4: the rules are well-defined, level by
level). For every program that satisfies the standing hypotheses, with stratified clauses,
the program whose outcomes are taken level by level from the traversals has the outcomes of
its traversals, in every world. -/
theorem Program.leveled_subSearchOk (hP : P.OkC cls) (hI : P.InterpGround)
    (hvar : ∀ p cs, P.predVariants p cs ↔ clauseVariants P.D cls p cs) (hAV : P.AggValues)
    (hs : Stratified cls ℓ) (Δ : NCtx) : (P.leveled ℓ).SubSearchOk Δ where
  answer := fun {_ _ q vs} _ _ h => negOfTrav_answer (T := Trav (P.leveled ℓ) q vs)
    (by rw [← Program.leveled_negates hP.variants hs]; exact h)
  exhausted := fun {_ _ q vs} _ _ h => negOfTrav_exhausted (T := Trav (P.leveled ℓ) q vs)
    (by rw [← Program.leveled_negates hP.variants hs]; exact h)
  infinite := fun {_ _ q vs} _ _ h => negOfTrav_infinite (T := Trav (P.leveled ℓ) q vs)
    (by rw [← Program.leveled_negates hP.variants hs]; exact h)
  collects := by
    intro Γ Γ₁ zs q ū S hq hnd hfr htg hz hc
    have hc₁ : (P.leveled ℓ).collects q (canonAtom (zs.map Prod.fst) ū) zs.length =
        .exhausted S := hc
    rw [Program.leveled_collects hP.variants hs, Program.trav_leveled' hP.variants hs] at hc₁
    obtain ⟨Y, hY, rfl⟩ := collOfTrav_canon (Program.outLev_okC hP hI hvar hAV _) hI hvar hq hnd
      hfr htg hz hc₁
    refine ⟨Y, ?_, rfl⟩
    rw [Program.trav_leveled' hP.variants hs]
    exact hY
  collectsInfinite := by
    intro Γ Γ₁ zs q ū _ hnd _ _ hz hc
    have hc₁ : (P.leveled ℓ).collects q (canonAtom (zs.map Prod.fst) ū) zs.length =
        .infinite := hc
    rw [Program.leveled_collects hP.variants hs, Program.trav_leveled' hP.variants hs] at hc₁
    intro c hT
    rw [Program.trav_leveled' hP.variants hs] at hT
    exact collOfTrav_canon_infinite (Program.outLev_okC hP hI hvar hAV (q.level ℓ)).builtins hI
      (clauseVariants_ren hvar) hnd hz hc₁ c hT

end Exist

/-! ### Theorem 5 of v0.12 without the hypothesis on the outcomes -/

section Corollaries

variable {P : Program} {cls : Sym → List (List Var × Goal)} {ℓ : Sym → Nat}

/-- The perfect model does not depend on the outcomes of the program: it reads negated calls
and aggregates in itself. -/
theorem Perf.withOutcomes (N : PredSym → List Term → NegOutcome)
    (C : PredSym → List Term → Nat → AggOutcome) (Δ : NCtx) :
    ∀ n, Perf (P.withOutcomes N C) cls Δ n = Perf P cls Δ n
  | 0 => rfl
  | n + 1 => by
    show ModelAt ((P.withOutcomes N C).withModel (Perf (P.withOutcomes N C) cls Δ n)) cls Δ =
      ModelAt (P.withModel (Perf P cls Δ n)) cls Δ
    rw [Perf.withOutcomes N C Δ n]
    rfl

theorem PerfectModel.withOutcomes (N : PredSym → List Term → NegOutcome)
    (C : PredSym → List Term → Nat → AggOutcome) (Δ : NCtx) :
    PerfectModel (P.withOutcomes N C) cls Δ ℓ = PerfectModel P cls Δ ℓ := by
  funext q vs
  show Perf (P.withOutcomes N C) cls Δ _ q vs = Perf P cls Δ _ q vs
  rw [Perf.withOutcomes]

/-- **Theorem 5(a) of v0.12, unconditionally**: with the outcomes of the sub-searches, every
answer of a well-moded query is in the perfect model. -/
theorem theorem5_a_leveled (hP : P.OkC cls) (hI : P.InterpGround)
    (hvar : ∀ p cs, P.predVariants p cs ↔ clauseVariants P.D cls p cs) (hS : P.AggSet)
    (hAV : P.AggValues) (hs : Stratified cls ℓ) {Δ : NCtx} {τs : List Ty} {p : Ref}
    {ū : List Term} {h₀ : List (Term × Ty)}
    (hroot : WellModedH P.D Δ τs (ū, h₀, .call (.user p) ū .nil)) {us : List Subst}
    {b' : HBranch} (hp : HPath (P.leveled ℓ) (ū, h₀, .call (.user p) ū .nil) us b')
    (hleaf : b'.2.2 = .nil) : PerfectModel P cls Δ ℓ p b'.1 :=
  PerfectModel.withOutcomes (P := P) _ _ Δ ▸ theorem5_a_v12 (Program.leveled_okC hP hI hvar hAV hs) hI hvar hS hs
    (Program.leveled_subSearchOk hP hI hvar hAV hs Δ) hroot hp hleaf

/-- **Theorem 5(b) of v0.12, unconditionally**: with the outcomes of the sub-searches, an atom
of the perfect model is the answer of a success leaf of the tree of its query, or the tree has
a divergent node. -/
theorem theorem5_b_leveled (hP : P.OkC cls) (hI : P.InterpGround)
    (hvar : ∀ p cs, P.predVariants p cs ↔ clauseVariants P.D cls p cs) (hS : P.AggSet)
    (hAV : P.AggValues) (hs : Stratified cls ℓ) {Δ : NCtx} {τs : List Ty} {p : Ref}
    {ū : List Term} {h₀ : List (Term × Ty)}
    (hroot : WellModedH P.D Δ τs (ū, h₀, .call (.user p) ū .nil)) {γ : Subst}
    (hγ : PerfectModel P cls Δ ℓ p (Term.substL γ ū)) :
    (∃ b', Star (HChild (P.leveled ℓ)) (ū, h₀, .call (.user p) ū .nil) b' ∧ b'.2.2 = .nil ∧
      b'.1 = Term.substL γ ū) ∨
    (∃ b', Star (HChild (P.leveled ℓ)) (ū, h₀, .call (.user p) ū .nil) b' ∧
      (P.leveled ℓ).Divergent b') :=
  theorem5_b_v12 (Program.leveled_okC hP hI hvar hAV hs) hI hvar hS hs
    (Program.leveled_subSearchOk hP hI hvar hAV hs Δ) hroot
    (by unfold Program.leveled; rw [PerfectModel.withOutcomes]; exact hγ)

end Corollaries

end StreamLog
