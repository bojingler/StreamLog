/-
StreamLog v0.13.14, §3.5, §3.6, Theorem 4(b): **the answers of a bulk query, if its search has an end**.

`tabled all` and `@gpu all` ask for the instances of a template over the rows of `ext(p)`. Theorem 4(b) says that a depth-first search for the
query that comes to its end has collected exactly these. `gather` is that search, as a function with a limit on its steps (`gather_sound`); `bulkF` gives
the set of what it has collected, and `bulkF_sound` says that this is the set that R-TAB-ALL and R-GPU-ALL speak of. Where the search does
not end, as in a recursion over a cycle, `bulkF` gives nothing.
-/
import StreamLog.ValueType
import StreamLog.Theorems45v13

namespace StreamLog

/-- Collects the instances of `t` at the answers, as R-SEARCH and R-ALL-ANS do, until the stack is empty. -/
def gather (P : Program) (cls : Sym → List (List Var × Goal)) (neg : PredSym → List Term → Option NegOutcome)
    (col : PredSym → List Term → Nat → Option AggOutcome) (ū : List Term) (t : Term) :
    Nat → Stack → List Term → Option (List Term)
  | n, Ξ, A =>
    match n, next P cls neg col Ξ with
    | _, .empty => some A
    | n + 1, .step Ξ' => gather P cls neg col ū t n Ξ' A
    | n + 1, .answer r Ξ' =>
      match unify ū r with
      | some η => gather P cls neg col ū t n Ξ' (A ++ [t.subst η])
      | none => none
    | _, _ => none

section Sound

variable {P : Program} {cls : Sym → List (List Var × Goal)} {neg : PredSym → List Term → Option NegOutcome}
  {col : PredSym → List Term → Nat → Option AggOutcome} {Δ : NCtx} {ū : List Term} {τs : List Ty} {d t : Term}
  {p : PredSym} {Q : Proc}

/-- **`gather` takes the steps of `all`** to the empty stack. -/
theorem gather_sound (hP : P.Ok) (hv : ∀ p cs, P.predVariants p cs ↔ clauseVariants P.D cls p cs)
    (hk : Knows P Δ neg col) : ∀ (n : Nat) (Ξ : Stack) (A A' : List Term),
      (∀ b, b ∈ Ξ → WellModed P.D Δ ū τs b) → gather P cls neg col ū t n Ξ A = some A' →
      Star (SearchStep P (.act (.all .dfs d t p ū) Q)) (Ξ, A) ([], A') := by
  intro n
  induction n with
  | zero =>
    intro Ξ A A' _ h
    unfold gather at h
    split at h
    · rename_i hn
      cases h
      rw [next_empty hn]
      exact .refl
    · rename_i hz _; cases hz
    · rename_i hz _; cases hz
    · cases h
  | succ n ih =>
    intro Ξ A A' hw h
    unfold gather at h
    split at h
    · rename_i hn
      cases h
      rw [next_empty hn]
      exact .refl
    · rename_i m Ξ' hm hn
      cases hm
      have hh : HeadOk P Δ Ξ := fun b _ e => ⟨_, _, hw b (by rw [e]; exact List.mem_cons_self)⟩
      have hs := next_sound hv hk hh hn
      have h₁ : SearchStep P (.act (.all .dfs d t p ū) Q) (Ξ, A) (Ξ', A) :=
        ⟨fun _ => False, fun _ => none, fun _ => none, .search .all hs⟩
      exact Star.head h₁ (ih Ξ' A A' (lemma5_b_stack' hP hw hs) h)
    · rename_i m r Ξ' hm hn
      cases hm
      have e := next_answer hn
      subst e
      split at h
      · rename_i η hη
        have h₁ : SearchStep P (.act (.all .dfs d t p ū) Q) ((r, .nil) :: Ξ', A) (Ξ', A ++ [t.subst η]) :=
          ⟨fun _ => False, fun _ => none, fun _ => none, .allAns (unify_some hη)⟩
        exact Star.head h₁ (ih Ξ' _ A' (fun b hb => hw b (List.mem_cons_of_mem _ hb)) h)
      · cases h
    · cases h

end Sound

/-- The set that a bulk query gives, if its search ends within `fuel` steps. -/
def bulkF (P : Program) (rank : Sym → Nat) (cls : Sym → List (List Var × Goal))
    (neg : PredSym → List Term → Option NegOutcome) (col : PredSym → List Term → Nat → Option AggOutcome) (fuel : Nat)
    (t : Term) (p : Ref) (ū : List Term) : Option (List Term) :=
  (gather P cls neg col ū t fuel [rootBranch (.user p) ū] []).bind (setOf rank)

/-- **What `bulkF` gives is the set of the bulk answers** (§3.6), at a query for which Theorem 4(b) holds. -/
theorem bulkF_sound {P : Program} {rank : Sym → Nat} {cls : Sym → List (List Var × Goal)}
    {neg : PredSym → List Term → Option NegOutcome} {col : PredSym → List Term → Nat → Option AggOutcome} {Δ : NCtx}
    {fuel : Nat} {d t : Term} {p : Ref} {ū ws : List Term} {Q : Proc} (hP : P.Ok)
    (hlt : ∀ v w, P.lt v w ↔ Term.Prec rank v w) (hv : ∀ p cs, P.predVariants p cs ↔ clauseVariants P.D cls p cs)
    (hk : Knows P Δ neg col) (hr : RootOk P Δ (.user p) ū) (hc : CollectsBulk P d t p ū Q)
    (h : bulkF P rank cls neg col fuel t p ū = some ws) : SetOf P (BulkAns P t p.sym ū) (.setv ws) := by
  obtain ⟨A, hA, hws⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨τs, hroot⟩ := hr
  have hs := gather_sound (d := d) (p := .user p) (Q := Q) hP hv hk fuel _ _ _
    (fun b hb => by rw [List.mem_singleton.mp hb]; exact hroot) hA
  obtain ⟨h₁, h₂⟩ := setOf_iff.mp hws
  exact ⟨ws, rfl, h₁.imp (hlt _ _).mpr, fun v => (h₂ v).trans (hc hs v)⟩

/-- Searches read the same of a program as `next` does. -/
theorem next_congr {P Q : Program} (hD : Q.D = P.D) (hc : Q.completions = P.completions) (ha : Q.aggregate = P.aggregate)
    (cls : Sym → List (List Var × Goal)) (neg : PredSym → List Term → Option NegOutcome)
    (col : PredSym → List Term → Nat → Option AggOutcome) (Ξ : Stack) : next Q cls neg col Ξ = next P cls neg col Ξ := by
  cases Ξ with
  | nil => rfl
  | cons b Ξ =>
    obtain ⟨r, G⟩ := b
    cases G with
    | call p ū G => cases p <;> simp only [next, hD, hc]
    | agg _ _ _ _ _ _ => simp only [next, ha]
    | _ => rfl

theorem gather_congr {P Q : Program} (hD : Q.D = P.D) (hc : Q.completions = P.completions) (ha : Q.aggregate = P.aggregate)
    (cls : Sym → List (List Var × Goal)) (neg : PredSym → List Term → Option NegOutcome)
    (col : PredSym → List Term → Nat → Option AggOutcome) (ū : List Term) (t : Term) :
    ∀ (n : Nat) (Ξ : Stack) (A : List Term), gather Q cls neg col ū t n Ξ A = gather P cls neg col ū t n Ξ A := by
  intro n
  induction n with
  | zero =>
    intro Ξ A
    unfold gather
    rw [next_congr hD hc ha]
    cases next P cls neg col Ξ <;> rfl
  | succ n ih =>
    intro Ξ A
    unfold gather
    rw [next_congr hD hc ha]
    cases next P cls neg col Ξ <;> simp [ih]

theorem bulkF_congr {P Q : Program} (hD : Q.D = P.D) (hc : Q.completions = P.completions) (ha : Q.aggregate = P.aggregate)
    (rank : Sym → Nat) (cls : Sym → List (List Var × Goal)) (neg : PredSym → List Term → Option NegOutcome)
    (col : PredSym → List Term → Nat → Option AggOutcome) (fuel : Nat) (t : Term) (p : Ref) (ū : List Term) :
    bulkF Q rank cls neg col fuel t p ū = bulkF P rank cls neg col fuel t p ū := by
  unfold bulkF
  rw [gather_congr hD hc ha]

end StreamLog
