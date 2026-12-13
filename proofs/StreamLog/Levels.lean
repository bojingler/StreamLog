/-
StreamLog v0.11, §4.4: Lemma 6(c), the collection and the action levels.

`lemma6_c` (`Tree`) is the traversal level: the answer sequence `Y` of an
exhausted traversal, the first answer and exhaustion are functions of the
realized query. Here the two levels above it, for `all` (§3.5):

* *Collection.* A task in status `srch([], A)` under `d = all(t : p(ū))` in a
  well-typed state has collected `A = { tη | η ∈ Y }` as a set, `Y` the answer
  sequence of the exhausted traversal (`lemma6_c_collection`); so two such
  tasks with the same query and template have collected the same set
  (`lemma6_c_collection₂`).
* *Action.* R-ALL-DONE and R-ALL-FAIL compare `d` with the set value `s` of
  `A`. That value is the set value of `{ tη | η ∈ Y }`, one term for the query
  and the template (`lemma6_c_action`), so whether `d` and `s` unify, which
  decides between the two rules, is a function of the query, the template and
  the destination. That two canonical listings of one set are equal needs the
  canonical order `≺` to be a strict total order on the values listed
  (`Program.StrictTotalOn`), which §1.2 says it is on the name-free values of
  each type; the development does not assume properties of `Program.lt`, so the
  statement takes it as a hypothesis about the collected values.

For `once` and `if` the levels coincide with the traversal level: R-ONCE-YES
and R-IF-YES continue with an mgu of `ū` and the first answer, which is unique
(`lemma6_c`), and mgus are unique up to renaming (`IsMgu.variant`); R-ONCE-NO
and R-IF-NO fire on exhaustion, which `lemma6_c` decides.
-/
import StreamLog.Tree
import StreamLog.ConfigTyping

namespace StreamLog

/-- `≺` is a strict total order on the values `X`: asymmetric, and any two
distinct values are comparable. (§1.2: it is, on the name-free values of each
type.) -/
def Program.StrictTotalOn (P : Program) (X : Term → Prop) : Prop :=
  (∀ v w, X v → X w → P.lt v w → ¬ P.lt w v) ∧
    (∀ v w, X v → X w → v ≠ w → P.lt v w ∨ P.lt w v)

section Levels

variable {P : Program}

/-- Two canonical listings of the same values are equal, where `≺` is a strict
total order on them. -/
theorem canonical_unique {X : Term → Prop} (hord : P.StrictTotalOn X) :
    ∀ {l₁ l₂ : List Term}, (∀ v, v ∈ l₁ → X v) → P.canonical l₁ → P.canonical l₂ →
      (∀ v, v ∈ l₁ ↔ v ∈ l₂) → l₁ = l₂ := by
  intro l₁
  induction l₁ with
  | nil =>
    intro l₂ _ _ _ h
    cases l₂ with
    | nil => rfl
    | cons b bs => exact absurd ((h b).2 (List.mem_cons_self ..)) List.not_mem_nil
  | cons a as ih =>
    intro l₂ hX c₁ c₂ h
    cases l₂ with
    | nil => exact absurd ((h a).1 (List.mem_cons_self ..)) List.not_mem_nil
    | cons b bs =>
      unfold Program.canonical at c₁ c₂
      rw [List.pairwise_cons] at c₁ c₂
      have ha : X a := hX a (List.mem_cons_self ..)
      have hbl : b ∈ a :: as := (h b).2 (List.mem_cons_self ..)
      have hb : X b := hX b hbl
      have hab : a = b := by
        refine Classical.byContradiction fun hne => ?_
        have ha2 : a ∈ bs := by
          rcases List.mem_cons.1 ((h a).1 (List.mem_cons_self ..)) with e | m
          · exact absurd e hne
          · exact m
        have hb1 : b ∈ as := by
          rcases List.mem_cons.1 hbl with e | m
          · exact absurd e.symm hne
          · exact m
        exact hord.1 a b ha hb (c₁.1 b hb1) (c₂.1 a ha2)
      have hirr : ¬ P.lt a a := fun hl => hord.1 a a ha ha hl hl
      rw [← hab] at c₂ h ⊢
      have htail : as = bs := by
        refine ih (fun v hv => hX v (List.mem_cons_of_mem _ hv)) c₁.2 c₂.2 fun v => ⟨fun hv => ?_, fun hv => ?_⟩
        · rcases List.mem_cons.1 ((h v).1 (List.mem_cons_of_mem _ hv)) with e | m
          · rw [e] at hv; exact absurd (c₁.1 _ hv) hirr
          · exact m
        · rcases List.mem_cons.1 ((h v).2 (List.mem_cons_of_mem _ hv)) with e | m
          · rw [e] at hv; exact absurd (c₂.1 _ hv) hirr
          · exact m
      rw [htail]

/-- The set value of a set of values is unique, where `≺` is a strict total
order on them. -/
theorem SetOf.unique {X : Term → Prop} (hord : P.StrictTotalOn X) {s₁ s₂ : Term}
    (h₁ : SetOf P X s₁) (h₂ : SetOf P X s₂) : s₁ = s₂ := by
  obtain ⟨ws₁, rfl, c₁, m₁⟩ := h₁
  obtain ⟨ws₂, rfl, c₂, m₂⟩ := h₂
  rw [canonical_unique hord (fun v hv => (m₁ v).1 hv) c₁ c₂ (fun v => (m₁ v).trans (m₂ v).symm)]

/-- `SetOf` depends on its set only through membership. -/
theorem SetOf.congr {X X' : Term → Prop} (hX : ∀ v, X v ↔ X' v) {s : Term}
    (h : SetOf P X s) : SetOf P X' s := by
  obtain ⟨ws, rfl, c, m⟩ := h
  exact ⟨ws, rfl, c, fun v => (m v).trans (hX v)⟩

/-- `QForm` of an `all` names its query and its template. -/
theorem QForm.all_inv {d t : Term} {p : PredSym} {ū : List Term} {Q : Proc}
    {p' : PredSym} {ū' : List Term} {ot : Option Term}
    (h : QForm (.act (.all .dfs d t p ū) Q) p' ū' ot) : p' = p ∧ ū' = ū ∧ ot = some t := by
  cases h
  exact ⟨rfl, rfl, rfl⟩

variable {cls : Sym → List (List Var × Goal)} {Δ : NCtx} {ū : List Term} {τs : List Ty}

/-- Lemma 6(c), collection: at exhaustion an `all` has collected the template
under the answer substitutions of the traversal, `A = { tη | η ∈ Y }`. -/
theorem lemma6_c_collection {p : PredSym} (h : TreeOk P cls Δ ū τs (rootBranch p ū))
    {Y : List Subst} (hY : Trav P p ū ([], Y)) {d t : Term} {Q : Proc} {A : List Term}
    (hinv : SearchInv P (.act (.all .dfs d t p ū) Q) [] A) :
    ∀ v, v ∈ A ↔ ∃ η, η ∈ Y ∧ v = t.subst η := by
  obtain ⟨p', ū', ot, Y', hq, ht, hA⟩ := hinv
  obtain ⟨rfl, rfl, rfl⟩ := QForm.all_inv hq
  rw [(lemma6_c h).1 ht hY] at hA
  exact hA

/-- Lemma 6(c), collection: two `all`s with the same query and template have
collected the same set when their traversal is exhausted, whatever their
destinations and continuations. -/
theorem lemma6_c_collection₂ {p : PredSym} (h : TreeOk P cls Δ ū τs (rootBranch p ū))
    {d₁ d₂ t : Term} {Q₁ Q₂ : Proc} {A₁ A₂ : List Term}
    (h₁ : SearchInv P (.act (.all .dfs d₁ t p ū) Q₁) [] A₁)
    (h₂ : SearchInv P (.act (.all .dfs d₂ t p ū) Q₂) [] A₂) :
    ∀ v, v ∈ A₁ ↔ v ∈ A₂ := by
  obtain ⟨p', ū', ot, Y, hq, hY, -⟩ := id h₁
  obtain ⟨rfl, rfl, rfl⟩ := QForm.all_inv hq
  exact fun v => (lemma6_c_collection h hY h₁ v).trans (lemma6_c_collection h hY h₂ v).symm

/-- Lemma 6(c), action: the set value that R-ALL-DONE and R-ALL-FAIL compare
with the destination is the set value of `{ tη | η ∈ Y }`, and it is unique
where `≺` is a strict total order on those values. So which of the two rules
applies, with an mgu of `d` and that value or with `fail`, is a function of the
query, the template and the destination. -/
theorem lemma6_c_action {p : PredSym} (h : TreeOk P cls Δ ū τs (rootBranch p ū))
    {Y : List Subst} (hY : Trav P p ū ([], Y)) {t : Term}
    (hord : P.StrictTotalOn (fun v => ∃ η, η ∈ Y ∧ v = t.subst η))
    {d : Term} {Q : Proc} {A : List Term} {s : Term}
    (hinv : SearchInv P (.act (.all .dfs d t p ū) Q) [] A) (hs : SetOf P (fun v => v ∈ A) s) :
    SetOf P (fun v => ∃ η, η ∈ Y ∧ v = t.subst η) s ∧
      ∀ s', SetOf P (fun v => ∃ η, η ∈ Y ∧ v = t.subst η) s' → s' = s := by
  have hs' := SetOf.congr (lemma6_c_collection h hY hinv) hs
  exact ⟨hs', fun s' h' => SetOf.unique hord h' hs'⟩

/-- Lemma 6(c), action, for two tasks: two `all`s with the same query, template
and destination at exhaustion meet the same set value, so both continue
(R-ALL-DONE) or both raise `fail` (R-ALL-FAIL). -/
theorem lemma6_c_action₂ {p : PredSym} (h : TreeOk P cls Δ ū τs (rootBranch p ū))
    {Y : List Subst} (hY : Trav P p ū ([], Y)) {t : Term}
    (hord : P.StrictTotalOn (fun v => ∃ η, η ∈ Y ∧ v = t.subst η))
    {d : Term} {Q₁ Q₂ : Proc} {A₁ A₂ : List Term} {s₁ s₂ : Term}
    (h₁ : SearchInv P (.act (.all .dfs d t p ū) Q₁) [] A₁) (hs₁ : SetOf P (fun v => v ∈ A₁) s₁)
    (h₂ : SearchInv P (.act (.all .dfs d t p ū) Q₂) [] A₂) (hs₂ : SetOf P (fun v => v ∈ A₂) s₂) :
    s₁ = s₂ ∧ (Unifiable [d] [s₁] ↔ Unifiable [d] [s₂]) := by
  have e := (lemma6_c_action h hY hord h₂ hs₂).2 s₁ (lemma6_c_action h hY hord h₁ hs₁).1
  exact ⟨e, by rw [e]⟩

end Levels

end StreamLog
