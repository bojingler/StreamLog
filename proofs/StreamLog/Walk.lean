/-
StreamLog v0.13.14, §3.4: **the traversal of a query, as a function that computes**.

`walk` takes the steps of the reference traversal, as many as it is allowed, until nothing is left or the
answers are enough. `outs` reads off such traversals how negated calls and aggregates of the levels below end:
`outs fuel d` follows sub-searches of sub-searches `d` deep and gives each `fuel` steps. What it cannot finish
it does not know, and says so; what it says is right (`outs_knows`), in a program whose outcomes are those of
its traversals, as §3.4 defines them (`Program.leveled_negates`, `Program.leveled_collects`).

`search_sound`: the answers that the function finds are those of the specification, all of them if it ends with
an empty stack, and in the same order.
-/
import StreamLog.Step
import StreamLog.Determinism

namespace StreamLog

/-! ### The traversal -/

/-- Steps of the traversal of `p(ū)` from a configuration, at most `n`, until the stack is empty or the
answers are `enough`. Nothing if it was not enough, or if an outcome below was not known. -/
def walk (P : Program) (cls : Sym → List (List Var × Goal))
    (neg : PredSym → List Term → Option NegOutcome)
    (col : PredSym → List Term → Nat → Option AggOutcome) (ū : List Term)
    (enough : List Subst → Bool) : Nat → IterCfg → Option IterCfg
  | n, (Ξ, Y) =>
    if enough Y then some (Ξ, Y)
    else match n, next P cls neg col Ξ with
      | _, .empty => some (Ξ, Y)
      | n + 1, .step Ξ' => walk P cls neg col ū enough n (Ξ', Y)
      | n + 1, .answer r Ξ' =>
        match unify ū r with
        | some η => walk P cls neg col ū enough n (Ξ', Y ++ [η])
        | none => none
      | _, _ => none

section Sound

variable {P : Program} {cls : Sym → List (List Var × Goal)}
  {neg : PredSym → List Term → Option NegOutcome}
  {col : PredSym → List Term → Nat → Option AggOutcome} {Δ : NCtx} {ū : List Term} {τs : List Ty}
  {enough : List Subst → Bool}

theorem next_answer {Ξ : Stack} {r : List Term} {Ξ' : Stack}
    (h : next P cls neg col Ξ = .answer r Ξ') : Ξ = (r, .nil) :: Ξ' := by
  cases Ξ with
  | nil => simp [next] at h
  | cons b Ξ =>
    obtain ⟨r', G⟩ := b
    cases G with
    | nil => simp only [next, Next.answer.injEq] at h; rw [h.1, h.2]
    | call p ū G => cases p <;> simp only [next] at h <;> repeat' split at h
                    all_goals cases h
    | _ => simp only [next] at h <;> repeat' split at h
           all_goals cases h

theorem next_empty {Ξ : Stack} (h : next P cls neg col Ξ = .empty) : Ξ = [] := by
  cases Ξ with
  | nil => rfl
  | cons b Ξ =>
    obtain ⟨r', G⟩ := b
    cases G with
    | nil => simp [next] at h
    | call p ū G => cases p <;> simp only [next] at h <;> repeat' split at h
                    all_goals cases h
    | _ => simp only [next] at h <;> repeat' split at h
           all_goals cases h

/-- **The function takes steps of the reference traversal**, and stops with nothing left or with enough. -/
theorem walk_sound (hP : P.Ok) (hv : ∀ p cs, P.predVariants p cs ↔ clauseVariants P.D cls p cs)
    (hk : Knows P Δ neg col) : ∀ (n : Nat) (c c' : IterCfg),
      (∀ b, b ∈ c.1 → WellModed P.D Δ ū τs b) → walk P cls neg col ū enough n c = some c' →
      Star (DStep P ū) c c' ∧ (c'.1 = [] ∨ enough c'.2 = true) := by
  intro n
  induction n with
  | zero =>
    rintro ⟨Ξ, Y⟩ c' _ h
    unfold walk at h
    split at h
    · rename_i he
      cases h
      exact ⟨.refl, .inr he⟩
    · split at h
      · rename_i hn
        cases h
        exact ⟨.refl, .inl (next_empty hn)⟩
      · rename_i hz _; cases hz
      · rename_i hz _; cases hz
      · cases h
  | succ n ih =>
    rintro ⟨Ξ, Y⟩ c' hw h
    unfold walk at h
    split at h
    · rename_i he
      cases h
      exact ⟨.refl, .inr he⟩
    · split at h
      · rename_i hn
        cases h
        exact ⟨.refl, .inl (next_empty hn)⟩
      · rename_i m Ξ' hm hn
        cases hm
        have hh : HeadOk P Δ Ξ := fun b _ e => ⟨_, _, hw b (by rw [e]; exact List.mem_cons_self)⟩
        have hs := next_sound hv hk hh hn
        obtain ⟨h₁, h₂⟩ := ih (Ξ', Y) c' (lemma5_b_stack' hP hw hs) h
        exact ⟨Star.head (.step hs) h₁, h₂⟩
      · rename_i m r Ξ' hm hn
        cases hm
        have e := next_answer hn
        subst e
        split at h
        · rename_i η hη
          obtain ⟨h₁, h₂⟩ := ih (Ξ', Y ++ [η]) c'
            (fun b hb => hw b (List.mem_cons_of_mem _ hb)) h
          exact ⟨Star.head (.yield (unify_some hη)) h₁, h₂⟩
        · cases h
      · cases h

/-! ### A traversal is one -/

theorem StarN.split {α : Type} {R : α → α → Prop} {a c : α} {n : Nat} (h : StarN R a n c) :
    ∀ m, m ≤ n → ∃ b, StarN R a m b ∧ Star R b c ∧ (m = n → b = c) := by
  induction h with
  | refl => intro m hm; obtain rfl : m = 0 := by omega
            exact ⟨a, .refl, .refl, fun _ => rfl⟩
  | @tail n b c hab hbc ih =>
    intro m hm
    by_cases e : m = n + 1
    · subst e
      exact ⟨c, .tail hab hbc, .refl, fun _ => rfl⟩
    · obtain ⟨d, h₁, h₂, _⟩ := ih m (by omega)
      exact ⟨d, h₁, .tail h₂ hbc, fun e' => absurd e' e⟩

theorem Star.toN {α : Type} {R : α → α → Prop} {a b : α} (h : Star R a b) : ∃ n, StarN R a n b := by
  induction h with
  | refl => exact ⟨0, .refl⟩
  | tail _ hs ih => obtain ⟨n, h⟩ := ih; exact ⟨n + 1, .tail h hs⟩

/-- Nothing follows an empty stack. -/
theorem trav_end {Y : List Subst} {c : IterCfg} (h : Star (DStep P ū) ([], Y) c) : c = ([], Y) := by
  induction h with
  | refl => rfl
  | tail _ hs ih => subst ih; cases hs with | step h => cases h

/-- Answers are only added. -/
theorem trav_prefix {c c' : IterCfg} (h : Star (DStep P ū) c c') : ∃ Z, c'.2 = c.2 ++ Z := by
  induction h with
  | refl => exact ⟨[], by simp⟩
  | tail _ hs ih =>
    obtain ⟨Z, hZ⟩ := ih
    cases hs with
    | step _ => exact ⟨Z, hZ⟩
    | @yield r Ξ Y η _ =>
      have hZ' : Y = _ ++ Z := hZ
      exact ⟨Z ++ [η], by show Y ++ [η] = _; rw [hZ', List.append_assoc]⟩

theorem variant_nil {Ξ : Stack} (h : Stack.Variant [] Ξ ∨ Stack.Variant Ξ []) : Ξ = [] := by
  cases Ξ with
  | nil => rfl
  | cons _ _ => rcases h with h | h <;> exact h.elim

/-- **Where one traversal of a query has ended, every other has found a part of its answers, and the same if it
has ended, too.** -/
theorem trav_unique (hP : P.Ok) (hv : ∀ p cs, P.predVariants p cs ↔ clauseVariants P.D cls p cs)
    (hI : P.InterpGround) {p : PredSym} (hroot : WellModed P.D Δ ū τs (rootBranch p ū))
    {Y : List Subst} {c : IterCfg} (h : Trav P p ū ([], Y)) (h' : Trav P p ū c) :
    (∃ Z, Y = c.2 ++ Z) ∧ (c.1 = [] → c.2 = Y) := by
  obtain ⟨n, hn⟩ := Star.toN h
  obtain ⟨m, hm⟩ := Star.toN h'
  have after : n ≤ m → c = ([], Y) := by
    intro hle
    obtain ⟨b, h₁, h₂, _⟩ := hm.split n hle
    obtain ⟨hV, hY⟩ := lemma6_b hP hv hI hroot hn h₁
    obtain ⟨Ξ, Y'⟩ := b
    have e₁ : Ξ = [] := variant_nil (.inl hV)
    have e₂ : Y = Y' := hY
    subst e₁; subst e₂
    exact trav_end h₂
  by_cases hle : n ≤ m
  · rw [after hle]
    exact ⟨⟨[], by simp⟩, fun _ => rfl⟩
  · obtain ⟨b, h₁, h₂, _⟩ := hn.split m (by omega)
    obtain ⟨hV, hY⟩ := lemma6_b hP hv hI hroot h₁ hm
    have hY' : b.2 = c.2 := hY
    refine ⟨?_, fun hc => ?_⟩
    · obtain ⟨Z, hZ⟩ := trav_prefix h₂
      exact ⟨Z, by rw [← hY']; exact hZ⟩
    · obtain ⟨Ξ, Y'⟩ := b
      have e₁ : Ξ = [] := variant_nil (.inr (by rw [← hc]; exact hV))
      subst e₁
      have := trav_end h₂
      cases this
      exact hY'.symm

end Sound

/-! ### The outcomes of the levels below -/

/-- The outcomes of negated calls and of aggregates, as far as sub-searches `d` deep with `fuel` steps each
find them. -/
def outs (P : Program) (cls : Sym → List (List Var × Goal)) (fuel : Nat) :
    Nat → (PredSym → List Term → Option NegOutcome) × (PredSym → List Term → Nat → Option AggOutcome)
  | 0 => (fun _ _ => none, fun _ _ _ => none)
  | d + 1 =>
    (fun q vs =>
      match walk P cls (outs P cls fuel d).1 (outs P cls fuel d).2 vs (fun Y => !Y.isEmpty) fuel
        ([rootBranch q vs], []) with
      | some (_, []) => some .exhausted
      | some (_, _ :: _) => some .answer
      | none => none,
    fun p ū k =>
      match walk P cls (outs P cls fuel d).1 (outs P cls fuel d).2 ū (fun _ => false) fuel
        ([rootBranch p ū], []) with
      | some (_, Y) => some (.exhausted (Y.map (fun η => (List.range k).map η.app)))
      | none => none)

/-- **What `outs` says of the levels below is right.** -/
theorem outs_knows {P : Program} {cls : Sym → List (List Var × Goal)} {Δ : NCtx} (hP : P.Ok)
    (hv : ∀ p cs, P.predVariants p cs ↔ clauseVariants P.D cls p cs) (hI : P.InterpGround)
    (hN : ∀ q vs, P.negates q vs = negOfTrav (Trav P q vs))
    (hC : ∀ q a k, P.collects q a k = collOfTrav (Trav P q a) k) (fuel : Nat) :
    ∀ d, Knows P Δ (outs P cls fuel d).1 (outs P cls fuel d).2 := by
  intro d
  induction d with
  | zero => exact ⟨fun _ _ _ _ h => (by cases h), fun _ _ _ _ _ h => (by cases h)⟩
  | succ d ih =>
    constructor
    · rintro q vs o ⟨τs, hr⟩ h
      have hw : ∀ b, b ∈ [rootBranch q vs] → WellModed P.D Δ vs τs b := fun b hb => by
        rw [List.mem_singleton.mp hb]; exact hr
      simp only [outs] at h
      rw [hN]
      split at h
      · rename_i Ξ hw'
        cases h
        obtain ⟨h₁, h₂⟩ := walk_sound hP hv ih _ _ _ hw hw'
        have e : Ξ = [] := by simpa using h₂
        subst e
        have hno : ¬ ∃ Ξ Y, Trav P q vs (Ξ, Y) ∧ Y ≠ [] := by
          rintro ⟨Ξ, Y, hT, hne⟩
          obtain ⟨⟨Z, hZ⟩, _⟩ := trav_unique hP hv hI hr h₁ hT
          exact hne (List.append_eq_nil_iff.mp hZ.symm).1
        unfold negOfTrav
        have h₁ : Trav P q vs ([], []) := h₁
        rw [ite_eq_right hno, ite_eq_left h₁]
      · rename_i Ξ η Y hw'
        cases h
        obtain ⟨h₁, _⟩ := walk_sound hP hv ih _ _ _ hw hw'
        have hyes : ∃ Ξ Y, Trav P q vs (Ξ, Y) ∧ Y ≠ [] := ⟨Ξ, η :: Y, h₁, by simp⟩
        unfold negOfTrav
        rw [ite_eq_left hyes]
      · cases h
    · rintro p ū k o ⟨τs, hr⟩ h
      have hw : ∀ b, b ∈ [rootBranch p ū] → WellModed P.D Δ ū τs b := fun b hb => by
        rw [List.mem_singleton.mp hb]; exact hr
      simp only [outs] at h
      rw [hC]
      split at h
      · rename_i Ξ Y hw'
        cases h
        obtain ⟨h₁, h₂⟩ := walk_sound hP hv ih _ _ _ hw hw'
        have e : Ξ = [] := by simpa using h₂
        subst e
        cases hc : collOfTrav (Trav P p ū) k with
        | infinite => exact absurd h₁ (collOfTrav_infinite hc Y)
        | exhausted S =>
          obtain ⟨Y', hY', rfl⟩ := collOfTrav_exhausted hc
          have e : Y' = Y := (trav_unique hP hv hI hr h₁ hY').2 rfl
          rw [e]
      · cases h

/-! ### Searches -/

/-- The traversal of `p(ū)` with at most `fuel` steps, and sub-searches `depth` deep with as many. -/
def search (P : Program) (cls : Sym → List (List Var × Goal)) (fuel depth : Nat)
    (enough : List Subst → Bool) (p : PredSym) (ū : List Term) : Option IterCfg :=
  walk P cls (outs P cls fuel depth).1 (outs P cls fuel depth).2 ū enough fuel ([rootBranch p ū], [])

/-- **What `search` finds is what the specification defines.** It has taken steps of the reference traversal; and if
the stack is empty, its answers are those of every traversal that has ended, in the same order. -/
theorem search_sound {P : Program} {cls : Sym → List (List Var × Goal)} {Δ : NCtx} (hP : P.Ok)
    (hv : ∀ p cs, P.predVariants p cs ↔ clauseVariants P.D cls p cs) (hI : P.InterpGround)
    (hN : ∀ q vs, P.negates q vs = negOfTrav (Trav P q vs))
    (hC : ∀ q a k, P.collects q a k = collOfTrav (Trav P q a) k) {fuel depth : Nat}
    {enough : List Subst → Bool} {p : PredSym} {ū : List Term} {τs : List Ty} {c : IterCfg}
    (hr : WellModed P.D Δ ū τs (rootBranch p ū)) (h : search P cls fuel depth enough p ū = some c) :
    Trav P p ū c ∧ (c.1 = [] ∨ enough c.2 = true) ∧
      ∀ Y, Trav P p ū ([], Y) → (∃ Z, Y = c.2 ++ Z) ∧ (c.1 = [] → c.2 = Y) := by
  obtain ⟨h₁, h₂⟩ := walk_sound hP hv (outs_knows (Δ := Δ) hP hv hI hN hC fuel depth) _ _ _
    (fun b hb => by rw [List.mem_singleton.mp hb]; exact hr) h
  exact ⟨h₁, h₂, fun Y hY => trav_unique hP hv hI hr hY h₁⟩

/-! ### For a program as it is written

The outcomes of negated calls and aggregates are parameters of `Program`, and the theorems above ask that they are those
of the traversals. `Program.leveled` is the program for which this holds, level by level (§3.4). The function never looks at
the parameters, so what it computes for `P` holds for `P.leveled`. -/

theorem next_leveled (P : Program) (ℓ : Sym → Nat) (cls : Sym → List (List Var × Goal))
    (neg : PredSym → List Term → Option NegOutcome)
    (col : PredSym → List Term → Nat → Option AggOutcome) (Ξ : Stack) :
    next (P.leveled ℓ) cls neg col Ξ = next P cls neg col Ξ := by
  cases Ξ with
  | nil => rfl
  | cons b Ξ =>
    obtain ⟨r, G⟩ := b
    cases G with
    | call p ū G => cases p <;> rfl
    | _ => rfl

theorem walk_leveled (P : Program) (ℓ : Sym → Nat) (cls : Sym → List (List Var × Goal))
    (neg : PredSym → List Term → Option NegOutcome)
    (col : PredSym → List Term → Nat → Option AggOutcome) (ū : List Term)
    (enough : List Subst → Bool) : ∀ (n : Nat) (c : IterCfg),
      walk (P.leveled ℓ) cls neg col ū enough n c = walk P cls neg col ū enough n c := by
  intro n
  induction n with
  | zero =>
    intro c
    unfold walk
    rw [next_leveled]
    cases next P cls neg col c.1 <;> rfl
  | succ n ih =>
    intro c
    unfold walk
    rw [next_leveled]
    cases next P cls neg col c.1 <;> simp [ih]

theorem outs_leveled (P : Program) (ℓ : Sym → Nat) (cls : Sym → List (List Var × Goal)) (fuel : Nat) :
    ∀ d, outs (P.leveled ℓ) cls fuel d = outs P cls fuel d := by
  intro d
  induction d with
  | zero => rfl
  | succ d ih => simp only [outs, ih, walk_leveled]

/-- **The answers that `search` computes for a well-typed, stratified program are those of the specification** (§3.4, §3.5):
it has taken steps of the reference traversal, in which negated calls and aggregates end as their own traversals do; and if nothing is
left, no traversal finds other answers or another order. -/
theorem search_correct {P : Program} {cls : Sym → List (List Var × Goal)} {ℓ : Sym → Nat} {Δ : NCtx}
    (hP : P.OkC cls) (hv : ∀ p cs, P.predVariants p cs ↔ clauseVariants P.D cls p cs)
    (hI : P.InterpGround) (hA : P.AggValues) (hs : Stratified cls ℓ) {fuel depth : Nat}
    {enough : List Subst → Bool} {p : PredSym} {ū : List Term} {c : IterCfg}
    (hr : Realized P.D Δ p ū) (h : search P cls fuel depth enough p ū = some c) :
    Trav (P.leveled ℓ) p ū c ∧ (c.1 = [] ∨ enough c.2 = true) ∧
      ∀ Y, Trav (P.leveled ℓ) p ū ([], Y) → (∃ Z, Y = c.2 ++ Z) ∧ (c.1 = [] → c.2 = Y) := by
  have hL : (P.leveled ℓ).OkC cls := Program.leveled_okC hP hI hv hA hs
  obtain ⟨sig, _, hroot⟩ := lemma5_a hr
  have h' : search (P.leveled ℓ) cls fuel depth enough p ū = some c := by
    unfold search at h ⊢
    rw [outs_leveled, walk_leveled]
    exact h
  exact search_sound (P := P.leveled ℓ) (Δ := Δ) hL.ok hv hI
    (Program.leveled_negates hP.variants hs) (Program.leveled_collects hP.variants hs) hroot h'

end StreamLog
