/-
StreamLog v0.10.1, §3.4 and §4.4: Lemma 8 (I2) and (I3), the configurations of
the reference traversal as prefixes of the ordered search tree.

The nodes of `𝒯(p(ū))` are identified by their paths (`Node`, in `Dynamic`). A
path is to the left of another (`PathLeft`) if at the first index where they
differ both have an entry and its entry is the smaller; then neither is a
prefix of the other. A node is to the left of a stack (`LeftOf`) if it is to
the left of the stack's first entry, and every node is when the stack is
empty. The specification says "smaller than the first entry in the
lexicographic order and not an ancestor of an entry"; for a stack whose paths
are pairwise to the left of one another that is the same thing.

`Prefix` collects what holds of every configuration `(Ξ, Y)` of the traversal,
with witnesses: the paths of the entries of `Ξ` (`L`), the success leaves
to the left of `Ξ` with their answer substitutions (`A`), and a finite list
holding every node to the left of `Ξ` (`V`). Besides (I2) and (I3) it keeps
one invariant that the induction needs: every node is to the left of the
stack, a proper ancestor of an entry, or an entry or a descendant of one
(`Frontier`). D-STEP replaces the first entry by its children, D-YIELD and a
step without children remove it, and each keeps `Prefix` (`Prefix.push`,
`Prefix.fail`, `Prefix.yield`).

The tree is not built by choices: a node at a path is any branch that some
sequence of S-steps puts there, so two nodes at one path are variants
(`Node.variant`, from Lemma 6(a)), have the same number of children
(`Node.child_lt`), and are answers together. The answer substitution of a
success leaf does not depend on the choice either (Lemma 6(b)). So the
hypotheses are those of Lemma 6 (`TreeOk`).

"Completely visited" in (I3) is rendered by what the traversal has of it: the
nodes to the left of the stack are finitely many and closed under descendants,
and `Y` lists the answer substitutions of exactly the success leaves among
them, in left-to-right order, one per leaf. That each of those nodes once
stood on a stack of the traversal is not stated: it would need the history of
the stacks.
-/
import StreamLog.Determinism

namespace StreamLog

/-! ### Paths and their left-to-right order -/

/-- `π` is to the left of `π'`: at the first index where they differ both have
an entry, and the entry of `π` is the smaller. -/
def PathLeft : List Nat → List Nat → Prop
  | i :: π, j :: π' => i < j ∨ (i = j ∧ PathLeft π π')
  | _, _ => False

namespace PathLeft

theorem nil_left (π : List Nat) : ¬ PathLeft [] π := by simp [PathLeft]

theorem nil_right (π : List Nat) : ¬ PathLeft π [] := by
  cases π <;> simp [PathLeft]

theorem irrefl : ∀ π : List Nat, ¬ PathLeft π π := by
  intro π
  induction π with
  | nil => exact nil_left []
  | cons i π ih =>
    intro h
    rcases h with h | ⟨_, h⟩
    · exact Nat.lt_irrefl i h
    · exact ih h

theorem asymm : ∀ {π π' : List Nat}, PathLeft π π' → ¬ PathLeft π' π := by
  intro π
  induction π with
  | nil => intro π' h; exact absurd h (nil_left _)
  | cons i π ih =>
    intro π' h h'
    cases π' with
    | nil => exact nil_right _ h
    | cons j π' =>
      rcases h with h | ⟨rfl, h⟩ <;> rcases h' with h' | ⟨e, h'⟩
      all_goals first | omega | exact ih h h'

theorem trans : ∀ {π₁ π₂ π₃ : List Nat}, PathLeft π₁ π₂ → PathLeft π₂ π₃ → PathLeft π₁ π₃ := by
  intro π₁
  induction π₁ with
  | nil => intro _ _ h; exact absurd h (nil_left _)
  | cons i π₁ ih =>
    intro π₂ π₃ h₁ h₂
    cases π₂ with
    | nil => exact absurd h₁ (nil_right _)
    | cons j π₂ =>
      cases π₃ with
      | nil => exact absurd h₂ (nil_right _)
      | cons k π₃ =>
        rcases h₁ with h₁ | ⟨rfl, h₁⟩ <;> rcases h₂ with h₂ | ⟨rfl, h₂⟩
        · exact Or.inl (by omega)
        · exact Or.inl h₁
        · exact Or.inl h₂
        · exact Or.inr ⟨rfl, ih h₁ h₂⟩

/-- A descendant of a node to the left of `π'` is to the left of it too. -/
theorem append_right : ∀ {π π' : List Nat} (τ : List Nat), PathLeft π π' → PathLeft (π ++ τ) π' := by
  intro π
  induction π with
  | nil => intro _ _ h; exact absurd h (nil_left _)
  | cons i π ih =>
    intro π' τ h
    cases π' with
    | nil => exact absurd h (nil_right _)
    | cons j π' =>
      rcases h with h | ⟨rfl, h⟩
      · exact Or.inl h
      · exact Or.inr ⟨rfl, ih τ h⟩

/-- A node to the left of `π'` is to the left of its descendants. -/
theorem append_left : ∀ {π π' : List Nat} (τ : List Nat), PathLeft π π' → PathLeft π (π' ++ τ) := by
  intro π
  induction π with
  | nil => intro _ _ h; exact absurd h (nil_left _)
  | cons i π ih =>
    intro π' τ h
    cases π' with
    | nil => exact absurd h (nil_right _)
    | cons j π' =>
      rcases h with h | ⟨rfl, h⟩
      · exact Or.inl h
      · exact Or.inr ⟨rfl, ih τ h⟩

/-- A descendant is not to the left of its ancestor. -/
theorem not_ext_left (π τ : List Nat) : ¬ PathLeft (π ++ τ) π := by
  induction π with
  | nil => exact nil_right _
  | cons i π ih =>
    intro h
    rcases h with h | ⟨_, h⟩
    · exact Nat.lt_irrefl i h
    · exact ih h

/-- An ancestor is not to the left of its descendant. -/
theorem not_ext_right (π τ : List Nat) : ¬ PathLeft π (π ++ τ) := by
  induction π with
  | nil => exact nil_left _
  | cons i π ih =>
    intro h
    rcases h with h | ⟨_, h⟩
    · exact Nat.lt_irrefl i h
    · exact ih h

/-- Two paths in left-to-right order are distinct, and neither is a prefix of the
other: no node is an ancestor of another. -/
theorem not_prefix {π π' : List Nat} (h : PathLeft π π') :
    (∀ τ, π' ≠ π ++ τ) ∧ ∀ τ, π ≠ π' ++ τ := by
  refine ⟨fun τ e => not_ext_right π τ (e ▸ h), fun τ e => not_ext_left π' τ (e ▸ h)⟩

/-- Children in the order of their indices. -/
theorem snoc (π : List Nat) {i j : Nat} (h : i < j) : PathLeft (π ++ [i]) (π ++ [j]) := by
  induction π with
  | nil => exact Or.inl h
  | cons a π ih => exact Or.inr ⟨rfl, ih⟩

/-- Left of the first child is left of the parent. -/
theorem of_snoc_zero : ∀ {x : List Nat} (π : List Nat), PathLeft x (π ++ [0]) → PathLeft x π := by
  intro x π
  induction π generalizing x with
  | nil =>
    intro h
    cases x with
    | nil => exact absurd h (nil_left _)
    | cons a x =>
      rcases h with h | ⟨_, h⟩
      · exact absurd h (Nat.not_lt_zero a)
      · exact absurd h (nil_right _)
  | cons c π ih =>
    intro h
    cases x with
    | nil => exact absurd h (nil_left _)
    | cons a x =>
      rcases h with h | ⟨rfl, h⟩
      · exact Or.inl h
      · exact Or.inr ⟨rfl, ih h⟩

/-- If a proper descendant of `x` is to the left of `e`, then `x` is to the left
of `e` or a proper ancestor of it. -/
theorem prefix_cases : ∀ {x : List Nat} {i : Nat} {τ e : List Nat},
    PathLeft (x ++ i :: τ) e → PathLeft x e ∨ ∃ j τ', e = x ++ j :: τ' := by
  intro x
  induction x with
  | nil =>
    intro i τ e h
    cases e with
    | nil => exact absurd h (nil_right _)
    | cons j τ' => exact Or.inr ⟨j, τ', rfl⟩
  | cons a x ih =>
    intro i τ e h
    cases e with
    | nil => exact absurd h (nil_right _)
    | cons c e =>
      rcases h with h | ⟨rfl, h⟩
      · exact Or.inl (Or.inl h)
      · rcases ih h with h | ⟨j, τ', rfl⟩
        · exact Or.inl (Or.inr ⟨rfl, h⟩)
        · exact Or.inr ⟨j, τ', rfl⟩

end PathLeft

/-- A node is to the left of a stack, given by the paths of its entries, if it is
to the left of the first entry; every node is to the left of the empty stack. -/
def LeftOf : List (List Nat) → List Nat → Prop
  | [], _ => True
  | e :: _, x => PathLeft x e

/-- The prefixes of a path: the node and its ancestors. -/
def prefixes : List Nat → List (List Nat)
  | [] => [[]]
  | a :: π => [] :: (prefixes π).map (a :: ·)

theorem mem_prefixes : ∀ (x τ : List Nat), x ∈ prefixes (x ++ τ) := by
  intro x
  induction x with
  | nil =>
    intro τ
    cases τ with
    | nil => exact List.mem_cons.mpr (Or.inl rfl)
    | cons a τ => exact List.mem_cons.mpr (Or.inl rfl)
  | cons a x ih =>
    intro τ
    exact List.mem_cons.mpr (Or.inr (List.mem_map.mpr ⟨x, ih τ, rfl⟩))

/-- The children of the node at `π`, numbered from `n`, with their paths. -/
def kidsAt (π : List Nat) : Nat → List Branch → List (List Nat × Branch)
  | _, [] => []
  | n, k :: ks => (π ++ [n], k) :: kidsAt π (n + 1) ks

theorem kidsAt_snd (π : List Nat) (ks : List Branch) :
    ∀ n, (kidsAt π n ks).map Prod.snd = ks := by
  induction ks with
  | nil => intro n; rfl
  | cons k ks ih =>
    intro n
    show k :: (kidsAt π (n + 1) ks).map Prod.snd = k :: ks
    rw [ih]

theorem kidsAt_mem (π : List Nat) (ks : List Branch) :
    ∀ n e, e ∈ kidsAt π n ks → ∃ i, e.1 = π ++ [n + i] ∧ ks[i]? = some e.2 := by
  induction ks with
  | nil => intro n e h; cases h
  | cons k ks ih =>
    intro n e h
    rcases List.mem_cons.mp h with rfl | h
    · exact ⟨0, by simp, rfl⟩
    · obtain ⟨i, h₁, h₂⟩ := ih (n + 1) e h
      exact ⟨i + 1, by rw [h₁, show n + 1 + i = n + (i + 1) by omega], by simpa using h₂⟩

theorem kidsAt_fst_mem (π : List Nat) (ks : List Branch) :
    ∀ n i, i < ks.length → π ++ [n + i] ∈ (kidsAt π n ks).map Prod.fst := by
  induction ks with
  | nil => intro n i h; exact absurd h (Nat.not_lt_zero i)
  | cons k ks ih =>
    intro n i h
    show π ++ [n + i] ∈ (π ++ [n]) :: (kidsAt π (n + 1) ks).map Prod.fst
    cases i with
    | zero => exact List.mem_cons.mpr (Or.inl rfl)
    | succ i =>
      have := ih (n + 1) i (by simp at h; omega)
      rw [show n + (i + 1) = n + 1 + i by omega]
      exact List.mem_cons.mpr (Or.inr this)

theorem kidsAt_pairwise (π : List Nat) (ks : List Branch) :
    ∀ n, ((kidsAt π n ks).map Prod.fst).Pairwise PathLeft := by
  induction ks with
  | nil => intro n; exact List.Pairwise.nil
  | cons k ks ih =>
    intro n
    show ((π ++ [n]) :: (kidsAt π (n + 1) ks).map Prod.fst).Pairwise PathLeft
    refine List.pairwise_cons.mpr ⟨?_, ih (n + 1)⟩
    intro a ha
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp ha
    obtain ⟨i, h₁, _⟩ := kidsAt_mem π ks (n + 1) e he
    rw [h₁]
    exact PathLeft.snoc π (by omega)

/-! ### Variant stacks, element by element -/

theorem Stack.Variant.length {Ξ Ξ' : Stack} (hv : Stack.Variant Ξ Ξ') : Ξ.length = Ξ'.length := by
  induction Ξ generalizing Ξ' with
  | nil =>
    cases Ξ' with
    | nil => rfl
    | cons _ _ => exact hv.elim
  | cons c Ξ ih =>
    cases Ξ' with
    | nil => exact hv.elim
    | cons c' Ξ' =>
      simp only [List.length_cons]
      rw [ih hv.2]

theorem Stack.Variant.getElem {Ξ Ξ' : Stack} {i : Nat} {b b' : Branch} (hv : Stack.Variant Ξ Ξ')
    (h : Ξ[i]? = some b) (h' : Ξ'[i]? = some b') : Branch.Variant b b' := by
  induction Ξ generalizing Ξ' i with
  | nil => simp at h
  | cons c Ξ ih =>
    cases Ξ' with
    | nil => exact hv.elim
    | cons c' Ξ' =>
      obtain ⟨hc, hv⟩ := hv
      cases i with
      | zero =>
        simp only [List.getElem?_cons_zero, Option.some.injEq] at h h'
        subst h
        subst h'
        exact hc
      | succ i =>
        simp only [List.getElem?_cons_succ] at h h'
        exact ih hv h h'

/-! ### Nodes -/

section Nodes

variable {P : Program} {b₀ : Branch}

theorem Node.nil_inv {b : Branch} (h : Node P b₀ [] b) : b = b₀ := by
  generalize e : ([] : List Nat) = π at h
  cases h with
  | root => rfl
  | child _ _ => simp at e

theorem Node.snoc_inv {π : List Nat} {i : Nat} {b : Branch} (h : Node P b₀ (π ++ [i]) b) :
    ∃ b₁, Node P b₀ π b₁ ∧ Child P b₁ i b := by
  generalize e : π ++ [i] = π' at h
  cases h with
  | root => simp at e
  | child hn hc =>
    obtain ⟨rfl, h⟩ := List.append_inj' e rfl
    cases h
    exact ⟨_, hn, hc⟩

/-- An ancestor of a node, with the child on the way to it. -/
theorem Node.prefix {π' : List Nat} {b : Branch} (hn : Node P b₀ π' b) :
    ∀ π i τ, π' = π ++ i :: τ → ∃ b₁ b₂, Node P b₀ π b₁ ∧ Child P b₁ i b₂ := by
  induction hn with
  | root => intro π i τ e; simp at e
  | @child π'' b₁ k b₂ hn hc ih =>
    intro π i τ e
    rcases List.eq_nil_or_concat τ with rfl | ⟨τ', k', rfl⟩
    · obtain ⟨rfl, h⟩ := List.append_inj' e rfl
      cases h
      exact ⟨b₁, b₂, hn, hc⟩
    · have e' : π'' ++ [k] = (π ++ i :: τ') ++ [k'] := by rw [e]; simp
      obtain ⟨h, _⟩ := List.append_inj' e' rfl
      exact ih π i τ' h

end Nodes

/-- The hypotheses of Lemmas 6 and 8, for the search tree of a well-moded root
`b₀`: the program is well-typed, its S-CALL takes the variants of §1.7, the
interpretations of its built-ins consist of values. -/
structure TreeOk (P : Program) (cls : Sym → List (List Var × Goal)) (Δ : NCtx) (ū : List Term)
    (τs : List Ty) (b₀ : Branch) : Prop where
  ok : P.Ok
  variants : ∀ p cs, P.predVariants p cs ↔ clauseVariants P.D cls p cs
  ground : P.InterpGround
  root : WellModed P.D Δ ū τs b₀

section Tree

variable {P : Program} {cls : Sym → List (List Var × Goal)} {Δ : NCtx} {ū : List Term}
  {τs : List Ty} {b₀ : Branch}

/-- Two nodes at one path are variants (Lemma 6(a), along the path). -/
theorem Node.variant (h : TreeOk P cls Δ ū τs b₀) {π : List Nat} {b b' : Branch}
    (hn : Node P b₀ π b) (hn' : Node P b₀ π b') : Branch.Variant b b' := by
  induction hn generalizing b' with
  | root => rw [Node.nil_inv hn']; exact Branch.Variant.refl _
  | @child π b₁ i b₂ _ hc ih =>
    obtain ⟨b₁', hn₁', hc'⟩ := Node.snoc_inv hn'
    obtain ⟨N, hs, hi⟩ := hc
    obtain ⟨N', hs', hi'⟩ := hc'
    have hu : ∀ c, [b₁'].head? = some c → c.UnifyApart := by
      intro c hc
      simp only [List.head?_cons, Option.some.injEq] at hc
      subst hc
      exact (lemma5_c' h.ok h.root hn₁').unifyApart
    have hN := (lemma6_a h.variants h.ok.builtins h.ground (Ξ₁ := [b₁]) (Ξ₂ := [b₁'])
      ⟨ih hn₁', trivial⟩ hu hs hs').1
    exact Stack.Variant.getElem hN hi hi'

/-- Every node at a path has as many children as the one on the stack. -/
theorem Node.child_lt (h : TreeOk P cls Δ ū τs b₀) {π : List Nat} {b b₁ b₂ : Branch} {N : Stack}
    {i : Nat} (hn : Node P b₀ π b) (hs : SStep P [b] N) (hn₁ : Node P b₀ π b₁)
    (hc : Child P b₁ i b₂) : i < N.length := by
  obtain ⟨N₁, hs₁, hi⟩ := hc
  have hu : ∀ c, [b].head? = some c → c.UnifyApart := by
    intro c hc
    simp only [List.head?_cons, Option.some.injEq] at hc
    subst hc
    exact (lemma5_c' h.ok h.root hn).unifyApart
  have hN := (lemma6_a h.variants h.ok.builtins h.ground (Ξ₁ := [b₁]) (Ξ₂ := [b])
    ⟨Node.variant h hn₁ hn, trivial⟩ hu hs₁ hs).1
  obtain ⟨hlt, _⟩ := List.getElem?_eq_some_iff.mp hi
  rw [← Stack.Variant.length hN]
  exact hlt

/-- No S-rule applies to a node at the path of an answer. -/
theorem Node.answer_no_step (h : TreeOk P cls Δ ū τs b₀) {π : List Nat} {r : List Term}
    {b : Branch} {N : Stack} (hn : Node P b₀ π (r, .nil)) (hn₁ : Node P b₀ π b)
    (hs : SStep P [b] N) : False := by
  obtain ⟨ρ, rfl⟩ := Node.variant h hn hn₁
  simp only [Branch.ren, Goal.ren] at hs
  cases hs

/-- The node at a path, and the nodes along the way to it. -/
def IsNode (P : Program) (b₀ : Branch) (π : List Nat) : Prop := ∃ b, Node P b₀ π b

/-- A success leaf: an answer `⟨r, 0⟩` at the path. -/
def IsLeaf (P : Program) (b₀ : Branch) (π : List Nat) : Prop := ∃ r, Node P b₀ π (r, .nil)

/-- The answer substitution `η = mgu(tup(ū), r)` of the success leaf at a path. -/
def AnswerAt (P : Program) (b₀ : Branch) (ū : List Term) (π : List Nat) (η : Subst) : Prop :=
  ∃ r, Node P b₀ π (r, .nil) ∧ IsMgu η ū r

/-- A proper ancestor of a node is no success leaf. -/
theorem not_leaf_of_ancestor (h : TreeOk P cls Δ ū τs b₀) {x : List Nat} {i : Nat} {τ : List Nat}
    {b : Branch} (hn : Node P b₀ (x ++ i :: τ) b) : ¬ IsLeaf P b₀ x := by
  rintro ⟨r, hl⟩
  obtain ⟨b₁, _, hn₁, ⟨N, hs, _⟩⟩ := Node.prefix hn x i τ rfl
  exact Node.answer_no_step h hl hn₁ hs

/-- Every node is to the left of the stack, a proper ancestor of an entry, or an
entry or a descendant of one. -/
def Frontier (P : Program) (b₀ : Branch) (πs : List (List Nat)) : Prop :=
  ∀ x, IsNode P b₀ x → LeftOf πs x ∨ (∃ e, e ∈ πs ∧ ∃ i τ, e = x ++ i :: τ) ∨
    ∃ e, e ∈ πs ∧ ∃ τ, x = e ++ τ

/-- A configuration `(Ξ, Y)` of the traversal as a prefix of the search tree:
the entries of `Ξ` with their paths (`L`), the success leaves to the left of
`Ξ` with their answers (`A`), and a finite list holding the nodes to the left
of `Ξ` (`V`). -/
structure Prefix (P : Program) (b₀ : Branch) (ū : List Term) (Ξ : Stack) (Y : List Subst)
    (L : List (List Nat × Branch)) (A : List (List Nat × Subst)) (V : List (List Nat)) : Prop where
  stack : L.map Prod.snd = Ξ
  nodes : ∀ e, e ∈ L → Node P b₀ e.1 e.2
  order : (L.map Prod.fst).Pairwise PathLeft
  frontier : Frontier P b₀ (L.map Prod.fst)
  finite : ∀ x, IsNode P b₀ x → LeftOf (L.map Prod.fst) x → x ∈ V
  answers : A.map Prod.snd = Y
  answerAt : ∀ e, e ∈ A → AnswerAt P b₀ ū e.1 e.2
  answerOrder : (A.map Prod.fst).Pairwise PathLeft
  leaves : ∀ l, l ∈ A.map Prod.fst ↔ IsLeaf P b₀ l ∧ LeftOf (L.map Prod.fst) l

theorem Prefix.init : Prefix P b₀ ū [b₀] [] [([], b₀)] [] [] where
  stack := rfl
  nodes := by
    intro e he
    rcases List.mem_singleton.mp he with rfl
    exact Node.root
  order := List.pairwise_singleton _ _
  frontier := fun x _ => Or.inr (Or.inr ⟨[], List.mem_singleton.mpr rfl, x, (List.nil_append x).symm⟩)
  finite := fun x _ h => absurd h (PathLeft.nil_right x)
  answers := rfl
  answerAt := fun _ h => absurd h List.not_mem_nil
  answerOrder := List.Pairwise.nil
  leaves := fun l => ⟨fun h => absurd h List.not_mem_nil, fun ⟨_, h⟩ => absurd h (PathLeft.nil_right l)⟩

/-- Removing the first entry `π`, which has no descendants: a node to the left of
what remains is to the left of `π`, or `π`, or an ancestor of `π`. -/
theorem pop_left {π : List Nat} {rest : List (List Nat)}
    (hf : Frontier P b₀ (π :: rest)) (ho : (π :: rest).Pairwise PathLeft)
    (hd : ∀ i τ, ¬ IsNode P b₀ (π ++ i :: τ)) {x : List Nat} (hx : IsNode P b₀ x)
    (hl : LeftOf rest x) : PathLeft x π ∨ ∃ τ, π = x ++ τ := by
  rcases hf x hx with h | ⟨e, he, i, τ, rfl⟩ | ⟨e, he, τ, rfl⟩
  · exact Or.inl h
  · rcases List.mem_cons.mp he with he | he
    · exact Or.inr ⟨i :: τ, he.symm⟩
    · exfalso
      cases rest with
      | nil => cases he
      | cons e₂ rest =>
        have hl : PathLeft x e₂ := hl
        have ho' := (List.pairwise_cons.mp ho).2
        rcases List.mem_cons.mp he with he | he
        · rw [← he] at hl
          exact PathLeft.not_ext_right x (i :: τ) hl
        · have h₂ : PathLeft e₂ (x ++ i :: τ) := (List.pairwise_cons.mp ho').1 _ he
          exact PathLeft.asymm h₂ (PathLeft.append_right (i :: τ) hl)
  · rcases List.mem_cons.mp he with he | he
    · subst he
      cases τ with
      | nil => exact Or.inr ⟨[], by simp⟩
      | cons i τ => exact absurd hx (hd i τ)
    · exfalso
      cases rest with
      | nil => cases he
      | cons e₂ rest =>
        have hl : PathLeft (e ++ τ) e₂ := hl
        have ho' := (List.pairwise_cons.mp ho).2
        rcases List.mem_cons.mp he with he | he
        · rw [he] at hl
          exact PathLeft.not_ext_left _ τ hl
        · have h₂ : PathLeft e₂ e := (List.pairwise_cons.mp ho').1 _ he
          exact PathLeft.asymm (PathLeft.append_left τ h₂) hl

/-- Removing the first entry keeps the frontier. -/
theorem pop_frontier {π : List Nat} {rest : List (List Nat)}
    (hf : Frontier P b₀ (π :: rest)) (ho : (π :: rest).Pairwise PathLeft)
    (hd : ∀ i τ, ¬ IsNode P b₀ (π ++ i :: τ)) : Frontier P b₀ rest := by
  have key : ∀ y, (PathLeft y π ∨ ∃ τ, π = y ++ τ) →
      LeftOf rest y ∨ ∃ e, e ∈ rest ∧ ∃ i τ, e = y ++ i :: τ := by
    intro y hy
    cases rest with
    | nil => exact Or.inl trivial
    | cons e₂ rest =>
      have h₂ : PathLeft π e₂ := (List.pairwise_cons.mp ho).1 _ (List.mem_cons.mpr (Or.inl rfl))
      rcases hy with hy | ⟨τ, hτ⟩
      · exact Or.inl (PathLeft.trans hy h₂)
      · rw [hτ] at h₂
        cases τ with
        | nil => exact Or.inl (show PathLeft y e₂ by simpa using h₂)
        | cons i τ =>
          rcases PathLeft.prefix_cases h₂ with h | ⟨j, τ', he⟩
          · exact Or.inl h
          · exact Or.inr ⟨e₂, List.mem_cons.mpr (Or.inl rfl), j, τ', he⟩
  intro x hx
  rcases hf x hx with h | ⟨e, he, i, τ, rfl⟩ | ⟨e, he, τ, rfl⟩
  · rcases key x (Or.inl h) with h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
  · rcases List.mem_cons.mp he with he | he
    · rcases key x (Or.inr ⟨i :: τ, he.symm⟩) with h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inl ⟨_, he, i, τ, rfl⟩)
  · rcases List.mem_cons.mp he with he | he
    · subst he
      cases τ with
      | nil =>
        rw [List.append_nil]
        rcases key e (Or.inr ⟨[], by simp⟩) with h | h
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
      | cons i τ => exact absurd hx (hd i τ)
    · exact Or.inr (Or.inr ⟨e, he, τ, rfl⟩)

/-- What is to the left of the first entry is to the left of what remains. -/
theorem leftOf_rest {π x : List Nat} {rest : List (List Nat)} (ho : (π :: rest).Pairwise PathLeft)
    (h : PathLeft x π) : LeftOf rest x := by
  cases rest with
  | nil => trivial
  | cons e₂ rest =>
    exact PathLeft.trans h ((List.pairwise_cons.mp ho).1 _ (List.mem_cons.mpr (Or.inl rfl)))

/-- D-STEP with children: the first entry is replaced by its children. -/
theorem Prefix.push (h : TreeOk P cls Δ ū τs b₀) {π : List Nat} {b k : Branch} {ks R : Stack}
    {Y : List Subst} {L' : List (List Nat × Branch)} {A : List (List Nat × Subst)}
    {V : List (List Nat)} (hp : Prefix P b₀ ū (b :: R) Y ((π, b) :: L') A V)
    (hs : SStep P [b] (k :: ks)) :
    Prefix P b₀ ū ((k :: ks) ++ R) Y (kidsAt π 0 (k :: ks) ++ L') A V := by
  have hR : L'.map Prod.snd = R := (List.cons.inj hp.stack).2
  have hnπ : Node P b₀ π b := hp.nodes _ (List.mem_cons.mpr (Or.inl rfl))
  have hf : Frontier P b₀ (π :: L'.map Prod.fst) := hp.frontier
  have ho := List.pairwise_cons.mp (show (π :: L'.map Prod.fst).Pairwise PathLeft from hp.order)
  have hleaves : ∀ l, l ∈ A.map Prod.fst ↔ IsLeaf P b₀ l ∧ PathLeft l π := hp.leaves
  have hfin : ∀ x, IsNode P b₀ x → PathLeft x π → x ∈ V := hp.finite
  -- To the left of the first child is to the left of the parent.
  have hL : ∀ x, LeftOf ((kidsAt π 0 (k :: ks) ++ L').map Prod.fst) x ↔ PathLeft x π :=
    fun x => ⟨fun hx => PathLeft.of_snoc_zero π hx, fun hx => PathLeft.append_left [0] hx⟩
  have hfst : (kidsAt π 0 (k :: ks) ++ L').map Prod.fst =
      (kidsAt π 0 (k :: ks)).map Prod.fst ++ L'.map Prod.fst := List.map_append
  have hfirst : π ++ [0] ∈ (kidsAt π 0 (k :: ks) ++ L').map Prod.fst := by
    rw [hfst]
    exact List.mem_append.mpr (Or.inl (List.mem_cons.mpr (Or.inl rfl)))
  have hlater : ∀ e, e ∈ L'.map Prod.fst → e ∈ (kidsAt π 0 (k :: ks) ++ L').map Prod.fst := by
    intro e he
    rw [hfst]
    exact List.mem_append.mpr (Or.inr he)
  refine ⟨?_, ?_, ?_, ?_, ?_, hp.answers, hp.answerAt, hp.answerOrder, ?_⟩
  · rw [List.map_append, kidsAt_snd, hR]
  · intro e he
    rcases List.mem_append.mp he with he | he
    · obtain ⟨i, h₁, h₂⟩ := kidsAt_mem π (k :: ks) 0 e he
      rw [h₁, Nat.zero_add]
      exact Node.child hnπ ⟨k :: ks, hs, h₂⟩
    · exact hp.nodes e (List.mem_cons.mpr (Or.inr he))
  · rw [hfst]
    refine List.pairwise_append.mpr ⟨kidsAt_pairwise π (k :: ks) 0, ho.2, ?_⟩
    intro a ha c hc
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp ha
    obtain ⟨i, h₁, _⟩ := kidsAt_mem π (k :: ks) 0 e he
    rw [h₁]
    exact PathLeft.append_right _ (ho.1 c hc)
  · intro x hx
    rcases hf x hx with hl | ⟨e, he, i, τ, hxe⟩ | ⟨e, he, τ, hxe⟩
    · exact Or.inl ((hL x).mpr hl)
    · rcases List.mem_cons.mp he with he | he
      · refine Or.inr (Or.inl ⟨π ++ [0], hfirst, i, τ ++ [0], ?_⟩)
        rw [← he, hxe]
        simp
      · exact Or.inr (Or.inl ⟨e, hlater e he, i, τ, hxe⟩)
    · rcases List.mem_cons.mp he with he | he
      · rw [he] at hxe
        subst hxe
        cases τ with
        | nil => exact Or.inr (Or.inl ⟨π ++ [0], hfirst, 0, [], by simp⟩)
        | cons i τ =>
          obtain ⟨_, hnx⟩ := hx
          obtain ⟨b₁, b₂, hn₁, hc⟩ := Node.prefix hnx π i τ rfl
          have hi := Node.child_lt h hnπ hs hn₁ hc
          refine Or.inr (Or.inr ⟨π ++ [i], ?_, τ, by simp⟩)
          rw [hfst]
          exact List.mem_append.mpr (Or.inl (by simpa using kidsAt_fst_mem π (k :: ks) 0 i hi))
      · exact Or.inr (Or.inr ⟨e, hlater e he, τ, hxe⟩)
  · exact fun x hx hl => hfin x hx ((hL x).mp hl)
  · intro l
    rw [hleaves l, hL l]

/-- D-STEP without children (S-FAIL, a call without clauses, a built-in without
completions): the first entry, a failure leaf, is removed. -/
theorem Prefix.fail (h : TreeOk P cls Δ ū τs b₀) {π : List Nat} {b : Branch} {R : Stack}
    {Y : List Subst} {L' : List (List Nat × Branch)} {A : List (List Nat × Subst)}
    {V : List (List Nat)} (hp : Prefix P b₀ ū (b :: R) Y ((π, b) :: L') A V)
    (hs : SStep P [b] []) :
    Prefix P b₀ ū R Y L' A (V ++ prefixes π) := by
  have hR : L'.map Prod.snd = R := (List.cons.inj hp.stack).2
  have hnπ : Node P b₀ π b := hp.nodes _ (List.mem_cons.mpr (Or.inl rfl))
  have hf : Frontier P b₀ (π :: L'.map Prod.fst) := hp.frontier
  have ho : (π :: L'.map Prod.fst).Pairwise PathLeft := hp.order
  have hleaves : ∀ l, l ∈ A.map Prod.fst ↔ IsLeaf P b₀ l ∧ PathLeft l π := hp.leaves
  have hfin : ∀ x, IsNode P b₀ x → PathLeft x π → x ∈ V := hp.finite
  have hd : ∀ i τ, ¬ IsNode P b₀ (π ++ i :: τ) := by
    rintro i τ ⟨_, hn⟩
    obtain ⟨b₁, b₂, hn₁, hc⟩ := Node.prefix hn π i τ rfl
    exact absurd (Node.child_lt h hnπ hs hn₁ hc) (Nat.not_lt_zero i)
  have hleaf : ¬ IsLeaf P b₀ π := fun ⟨_, hl⟩ => Node.answer_no_step h hl hnπ hs
  refine ⟨hR, fun e he => hp.nodes e (List.mem_cons.mpr (Or.inr he)),
    (List.pairwise_cons.mp ho).2, pop_frontier hf ho hd, ?_, hp.answers, hp.answerAt,
    hp.answerOrder, ?_⟩
  · intro x hx hl
    rcases pop_left hf ho hd hx hl with hl | ⟨τ, hτ⟩
    · exact List.mem_append.mpr (Or.inl (hfin x hx hl))
    · rw [hτ]
      exact List.mem_append.mpr (Or.inr (mem_prefixes x τ))
  · intro l
    constructor
    · intro hl
      obtain ⟨hlf, hleft⟩ := (hleaves l).mp hl
      exact ⟨hlf, leftOf_rest ho hleft⟩
    · rintro ⟨hlf, hleft⟩
      rcases pop_left hf ho hd (let ⟨_, hn⟩ := hlf; ⟨_, hn⟩) hleft with hl | ⟨τ, hτ⟩
      · exact (hleaves l).mpr ⟨hlf, hl⟩
      · exfalso
        cases τ with
        | nil => rw [List.append_nil] at hτ; rw [hτ] at hleaf; exact hleaf hlf
        | cons i τ => rw [hτ] at hnπ; exact not_leaf_of_ancestor h hnπ hlf

/-- D-YIELD: the first entry, a success leaf, is removed and its answer appended. -/
theorem Prefix.yield (h : TreeOk P cls Δ ū τs b₀) {π : List Nat} {r : List Term} {R : Stack}
    {Y : List Subst} {η : Subst} {L' : List (List Nat × Branch)} {A : List (List Nat × Subst)}
    {V : List (List Nat)} (hp : Prefix P b₀ ū ((r, .nil) :: R) Y ((π, (r, .nil)) :: L') A V)
    (hη : IsMgu η ū r) :
    Prefix P b₀ ū R (Y ++ [η]) L' (A ++ [(π, η)]) (V ++ prefixes π) := by
  have hR : L'.map Prod.snd = R := (List.cons.inj hp.stack).2
  have hnπ : Node P b₀ π (r, .nil) := hp.nodes _ (List.mem_cons.mpr (Or.inl rfl))
  have hf : Frontier P b₀ (π :: L'.map Prod.fst) := hp.frontier
  have ho : (π :: L'.map Prod.fst).Pairwise PathLeft := hp.order
  have hleaves : ∀ l, l ∈ A.map Prod.fst ↔ IsLeaf P b₀ l ∧ PathLeft l π := hp.leaves
  have hfin : ∀ x, IsNode P b₀ x → PathLeft x π → x ∈ V := hp.finite
  have hd : ∀ i τ, ¬ IsNode P b₀ (π ++ i :: τ) := by
    rintro i τ ⟨_, hn⟩
    obtain ⟨b₁, b₂, hn₁, ⟨N, hs, _⟩⟩ := Node.prefix hn π i τ rfl
    exact Node.answer_no_step h hnπ hn₁ hs
  have hfstA : (A ++ [(π, η)]).map Prod.fst = A.map Prod.fst ++ [π] := by simp
  refine ⟨hR, fun e he => hp.nodes e (List.mem_cons.mpr (Or.inr he)),
    (List.pairwise_cons.mp ho).2, pop_frontier hf ho hd, ?_, ?_, ?_, ?_, ?_⟩
  · intro x hx hl
    rcases pop_left hf ho hd hx hl with hl | ⟨τ, hτ⟩
    · exact List.mem_append.mpr (Or.inl (hfin x hx hl))
    · rw [hτ]
      exact List.mem_append.mpr (Or.inr (mem_prefixes x τ))
  · rw [List.map_append, hp.answers]
    rfl
  · intro e he
    rcases List.mem_append.mp he with he | he
    · exact hp.answerAt e he
    · rcases List.mem_singleton.mp he with rfl
      exact ⟨r, hnπ, hη⟩
  · rw [hfstA]
    refine List.pairwise_append.mpr ⟨hp.answerOrder, List.pairwise_singleton _ _, ?_⟩
    intro a ha c hc
    rcases List.mem_singleton.mp hc with rfl
    exact ((hleaves a).mp ha).2
  · intro l
    rw [hfstA]
    constructor
    · intro hl
      rcases List.mem_append.mp hl with hl | hl
      · obtain ⟨hlf, hleft⟩ := (hleaves l).mp hl
        exact ⟨hlf, leftOf_rest ho hleft⟩
      · rcases List.mem_singleton.mp hl with rfl
        refine ⟨⟨r, hnπ⟩, ?_⟩
        cases L' with
        | nil => trivial
        | cons e₂ L' => exact (List.pairwise_cons.mp ho).1 _ (List.mem_cons.mpr (Or.inl rfl))
    · rintro ⟨hlf, hleft⟩
      rcases pop_left hf ho hd (let ⟨_, hn⟩ := hlf; ⟨_, hn⟩) hleft with hl | ⟨τ, hτ⟩
      · exact List.mem_append.mpr (Or.inl ((hleaves l).mpr ⟨hlf, hl⟩))
      · cases τ with
        | nil =>
          rw [List.append_nil] at hτ
          exact List.mem_append.mpr (Or.inr (List.mem_singleton.mpr hτ.symm))
        | cons i τ => rw [hτ] at hnπ; exact absurd hlf (not_leaf_of_ancestor h hnπ)

/-- Every configuration of the reference traversal of a realized query is a
prefix of its search tree. -/
theorem Trav.prefix {p : PredSym} (h : TreeOk P cls Δ ū τs (rootBranch p ū)) {c : IterCfg}
    (ht : Trav P p ū c) : ∃ L A V, Prefix P (rootBranch p ū) ū c.1 c.2 L A V := by
  induction ht with
  | refl => exact ⟨_, _, _, Prefix.init⟩
  | @tail c' c _ hd ih =>
    obtain ⟨L, A, V, hp⟩ := ih
    cases hd with
    | @step Ξ Ξ' Y hs =>
      cases Ξ with
      | nil => cases hs
      | cons b R =>
        obtain ⟨N, rfl, hs'⟩ := SStep.head hs
        cases L with
        | nil => exact absurd hp.stack (by simp)
        | cons e L' =>
          obtain ⟨π, b'⟩ := e
          obtain ⟨rfl, _⟩ := List.cons.inj hp.stack
          cases N with
          | nil => exact ⟨_, _, _, hp.fail h hs'⟩
          | cons k ks => exact ⟨_, _, _, hp.push h hs'⟩
    | @yield r R Y η hη =>
      cases L with
      | nil => exact absurd hp.stack (by simp)
      | cons e L' =>
        obtain ⟨π, b'⟩ := e
        obtain ⟨rfl, _⟩ := List.cons.inj hp.stack
        exact ⟨_, _, _, hp.yield h hη⟩

/-- **Lemma 8 (I2).** The entries of every configuration of the traversal are
nodes of `𝒯(p(ū))`, at paths that are pairwise in left-to-right order; so they
are distinct occurrences, and none is an ancestor of another
(`PathLeft.not_prefix`). -/
theorem lemma8_I2 {p : PredSym} (h : TreeOk P cls Δ ū τs (rootBranch p ū)) {c : IterCfg}
    (ht : Trav P p ū c) :
    ∃ L : List (List Nat × Branch), L.map Prod.snd = c.1 ∧
      (∀ e, e ∈ L → Node P (rootBranch p ū) e.1 e.2) ∧ (L.map Prod.fst).Pairwise PathLeft := by
  obtain ⟨L, _, _, hp⟩ := Trav.prefix h ht
  exact ⟨L, hp.stack, hp.nodes, hp.order⟩

/-- **Lemma 8 (I3).** For every configuration `(Ξ, Y)` of the traversal: the
nodes to the left of `Ξ` are finitely many, and the subtree of each lies to the
left of `Ξ` too; `Y` lists the answer substitutions of the success leaves to the
left of `Ξ`, in left-to-right order, one per leaf; and every other success leaf
is an entry of `Ξ` or a descendant of one. -/
theorem lemma8_I3 {p : PredSym} (h : TreeOk P cls Δ ū τs (rootBranch p ū)) {c : IterCfg}
    (ht : Trav P p ū c) :
    ∃ (L : List (List Nat × Branch)) (A : List (List Nat × Subst)) (V : List (List Nat)),
      L.map Prod.snd = c.1 ∧ (∀ e, e ∈ L → Node P (rootBranch p ū) e.1 e.2) ∧
      (∀ x, IsNode P (rootBranch p ū) x → LeftOf (L.map Prod.fst) x →
        x ∈ V ∧ ∀ τ, LeftOf (L.map Prod.fst) (x ++ τ)) ∧
      A.map Prod.snd = c.2 ∧ (∀ e, e ∈ A → AnswerAt P (rootBranch p ū) ū e.1 e.2) ∧
      (A.map Prod.fst).Pairwise PathLeft ∧
      (∀ l, l ∈ A.map Prod.fst ↔ IsLeaf P (rootBranch p ū) l ∧ LeftOf (L.map Prod.fst) l) ∧
      ∀ l, IsLeaf P (rootBranch p ū) l → ¬ LeftOf (L.map Prod.fst) l →
        ∃ e, e ∈ L.map Prod.fst ∧ ∃ τ, l = e ++ τ := by
  obtain ⟨L, A, V, hp⟩ := Trav.prefix h ht
  refine ⟨L, A, V, hp.stack, hp.nodes, ?_, hp.answers, hp.answerAt, hp.answerOrder, hp.leaves, ?_⟩
  · intro x hx hl
    refine ⟨hp.finite x hx hl, fun τ => ?_⟩
    cases e : L.map Prod.fst with
    | nil => trivial
    | cons e₁ _ =>
      rw [e] at hl
      exact PathLeft.append_right τ hl
  · intro l hlf hleft
    rcases hp.frontier l (let ⟨_, hn⟩ := hlf; ⟨_, hn⟩) with hl | ⟨e, he, i, τ, rfl⟩ | hd
    · exact absurd hl hleft
    · exfalso
      obtain ⟨q, hq, hqe⟩ := List.mem_map.mp he
      have hn := hp.nodes q hq
      rw [hqe] at hn
      exact not_leaf_of_ancestor h hn hlf
    · exact hd

/-- **Lemma 8, the exhausted case.** When the stack is empty, the whole tree is
finite, and `Y` lists the answer substitution of every success leaf of the tree,
in left-to-right order, one per leaf. -/
theorem lemma8_exhausted {p : PredSym} (h : TreeOk P cls Δ ū τs (rootBranch p ū))
    {Y : List Subst} (ht : Trav P p ū ([], Y)) :
    ∃ (V : List (List Nat)) (A : List (List Nat × Subst)),
      (∀ x, IsNode P (rootBranch p ū) x → x ∈ V) ∧ A.map Prod.snd = Y ∧
      (∀ e, e ∈ A → AnswerAt P (rootBranch p ū) ū e.1 e.2) ∧
      (A.map Prod.fst).Pairwise PathLeft ∧
      ∀ l, l ∈ A.map Prod.fst ↔ IsLeaf P (rootBranch p ū) l := by
  obtain ⟨L, A, V, hp⟩ := Trav.prefix h ht
  have hL : L = [] := List.map_eq_nil_iff.mp hp.stack
  subst hL
  exact ⟨V, A, fun x hx => hp.finite x hx trivial, hp.answers, hp.answerAt, hp.answerOrder,
    fun l => (hp.leaves l).trans ⟨fun h => h.1, fun h => ⟨h, trivial⟩⟩⟩

/-! ### Lemma 6(c): the traversal is a function of the query -/

/-- Any two paths: one is to the left of the other, or one is a prefix of the other. -/
theorem PathLeft.trichotomy : ∀ (π π' : List Nat),
    PathLeft π π' ∨ PathLeft π' π ∨ (∃ τ, π' = π ++ τ) ∨ ∃ τ, π = π' ++ τ := by
  intro π
  induction π with
  | nil => intro π'; exact Or.inr (Or.inr (Or.inl ⟨π', rfl⟩))
  | cons a π ih =>
    intro π'
    cases π' with
    | nil => exact Or.inr (Or.inr (Or.inr ⟨a :: π, rfl⟩))
    | cons b π' =>
      rcases Nat.lt_trichotomy a b with h | rfl | h
      · exact Or.inl (Or.inl h)
      · rcases ih π' with h | h | ⟨τ, rfl⟩ | ⟨τ, rfl⟩
        · exact Or.inl (Or.inr ⟨rfl, h⟩)
        · exact Or.inr (Or.inl (Or.inr ⟨rfl, h⟩))
        · exact Or.inr (Or.inr (Or.inl ⟨τ, rfl⟩))
        · exact Or.inr (Or.inr (Or.inr ⟨τ, rfl⟩))
      · exact Or.inr (Or.inl (Or.inl h))

theorem LeftOf.of_left {πs : List (List Nat)} {x y : List Nat} (h : PathLeft x y)
    (hy : LeftOf πs y) : LeftOf πs x := by
  cases πs with
  | nil => trivial
  | cons e _ => exact PathLeft.trans h hy

/-- Two lists in left-to-right order with the same members are equal. -/
theorem PathLeft.sorted_eq : ∀ {l₁ l₂ : List (List Nat)}, l₁.Pairwise PathLeft →
    l₂.Pairwise PathLeft → (∀ x, x ∈ l₁ ↔ x ∈ l₂) → l₁ = l₂ := by
  intro l₁
  induction l₁ with
  | nil =>
    intro l₂ _ _ h
    cases l₂ with
    | nil => rfl
    | cons b _ => exact absurd ((h b).mpr (List.mem_cons.mpr (Or.inl rfl))) List.not_mem_nil
  | cons a l₁ ih =>
    intro l₂ h₁ h₂ h
    cases l₂ with
    | nil => exact absurd ((h a).mp (List.mem_cons.mpr (Or.inl rfl))) List.not_mem_nil
    | cons b l₂ =>
      have h₁' := List.pairwise_cons.mp h₁
      have h₂' := List.pairwise_cons.mp h₂
      have hab : a = b := by
        rcases List.mem_cons.mp ((h a).mp (List.mem_cons.mpr (Or.inl rfl))) with e | ha
        · exact e
        · rcases List.mem_cons.mp ((h b).mpr (List.mem_cons.mpr (Or.inl rfl))) with e | hb
          · exact e.symm
          · exact absurd (h₁'.1 b hb) (PathLeft.asymm (h₂'.1 a ha))
      subst hab
      refine congrArg (a :: ·) (ih h₁'.2 h₂'.2 fun x => ⟨fun hx => ?_, fun hx => ?_⟩)
      · rcases List.mem_cons.mp ((h x).mp (List.mem_cons.mpr (Or.inr hx))) with e | e
        · subst e; exact absurd (h₁'.1 _ hx) (PathLeft.irrefl _)
        · exact e
      · rcases List.mem_cons.mp ((h x).mpr (List.mem_cons.mpr (Or.inr hx))) with e | e
        · subst e; exact absurd (h₂'.1 _ hx) (PathLeft.irrefl _)
        · exact e

/-- The answer substitution of a success leaf does not depend on the node chosen
at its path (Lemma 6(b)). -/
theorem AnswerAt.unique (h : TreeOk P cls Δ ū τs b₀) {l : List Nat} {η η' : Subst}
    (h₁ : AnswerAt P b₀ ū l η) (h₂ : AnswerAt P b₀ ū l η') : η = η' := by
  obtain ⟨r, hn, hη⟩ := h₁
  obtain ⟨r', hn', hη'⟩ := h₂
  have hg := (lemma5_d_answer (lemma5_c' h.ok h.root hn)).1
  obtain ⟨ρ, e⟩ := Node.variant h hn hn'
  simp only [Branch.ren, Prod.mk.injEq] at e
  have hr : r' = r := by
    rw [e.1]
    exact Term.map_ren_fixed ρ (fun y hy => absurd hy (hg y))
  subst hr
  exact lemma6_b_answer hg hη hη'

/-- Lists of success leaves with their answers, at the same paths, have the same answers. -/
theorem answers_eq (h : TreeOk P cls Δ ū τs b₀) : ∀ {A₁ A₂ : List (List Nat × Subst)},
    A₁.map Prod.fst = A₂.map Prod.fst → (∀ e, e ∈ A₁ → AnswerAt P b₀ ū e.1 e.2) →
    (∀ e, e ∈ A₂ → AnswerAt P b₀ ū e.1 e.2) → A₁.map Prod.snd = A₂.map Prod.snd := by
  intro A₁
  induction A₁ with
  | nil =>
    intro A₂ e _ _
    cases A₂ with
    | nil => rfl
    | cons _ _ => cases e
  | cons a A₁ ih =>
    intro A₂ e h₁ h₂
    cases A₂ with
    | nil => cases e
    | cons b A₂ =>
      obtain ⟨e₁, e₂⟩ := List.cons.inj e
      have ha := h₁ a (List.mem_cons.mpr (Or.inl rfl))
      have hb := h₂ b (List.mem_cons.mpr (Or.inl rfl))
      rw [e₁] at ha
      show a.2 :: A₁.map Prod.snd = b.2 :: A₂.map Prod.snd
      rw [AnswerAt.unique h ha hb, ih e₂ (fun x hx => h₁ x (List.mem_cons.mpr (Or.inr hx)))
        (fun x hx => h₂ x (List.mem_cons.mpr (Or.inr hx)))]

/-- Two success leaves to the left of every other success leaf are the same leaf. -/
theorem leaf_first_unique (h : TreeOk P cls Δ ū τs b₀) {l₁ l₂ : List Nat}
    (h₁ : IsLeaf P b₀ l₁) (h₂ : IsLeaf P b₀ l₂) (f₁ : ¬ PathLeft l₂ l₁) (f₂ : ¬ PathLeft l₁ l₂) :
    l₁ = l₂ := by
  rcases PathLeft.trichotomy l₁ l₂ with h' | h' | ⟨τ, rfl⟩ | ⟨τ, rfl⟩
  · exact absurd h' f₂
  · exact absurd h' f₁
  · cases τ with
    | nil => simp
    | cons i τ => obtain ⟨_, hn⟩ := h₂; exact absurd h₁ (not_leaf_of_ancestor h hn)
  · cases τ with
    | nil => simp
    | cons i τ => obtain ⟨_, hn⟩ := h₁; exact absurd h₂ (not_leaf_of_ancestor h hn)

/-- **Lemma 6(c), the traversal.** The reference traversal of a realized query is a
function of the query, whatever mgu representatives and fresh variables its steps
choose. The tree has one shape: two nodes at a path are variants (`Node.variant`),
and the success leaves have one answer substitution each (`AnswerAt.unique`). And
the outcome of the search under `once` and `if` is fixed: (1) two traversals that
exhaust the tree end with the same answer sequence `Y`; (2) two configurations with
one answer yielded have yielded the same one, the first answer substitution; (3) a
traversal that exhausts the tree without an answer excludes any configuration with
an answer. Otherwise the traversal runs on without an answer: it diverges. -/
theorem lemma6_c {p : PredSym} (h : TreeOk P cls Δ ū τs (rootBranch p ū)) :
    (∀ {Y₁ Y₂ : List Subst}, Trav P p ū ([], Y₁) → Trav P p ū ([], Y₂) → Y₁ = Y₂) ∧
    (∀ {Ξ₁ Ξ₂ : Stack} {η₁ η₂ : Subst}, Trav P p ū (Ξ₁, [η₁]) → Trav P p ū (Ξ₂, [η₂]) →
      η₁ = η₂) ∧
    (∀ {Ξ : Stack} {η : Subst} {Y : List Subst}, Trav P p ū ([], []) →
      ¬ Trav P p ū (Ξ, η :: Y)) := by
  refine ⟨fun ht₁ ht₂ => ?_, fun ht₁ ht₂ => ?_, fun ht₁ ht₂ => ?_⟩
  · obtain ⟨_, A₁, _, hY₁, ha₁, ho₁, hl₁⟩ := lemma8_exhausted h ht₁
    obtain ⟨_, A₂, _, hY₂, ha₂, ho₂, hl₂⟩ := lemma8_exhausted h ht₂
    have e := PathLeft.sorted_eq ho₁ ho₂ (fun l => (hl₁ l).trans (hl₂ l).symm)
    rw [← hY₁, ← hY₂]
    exact answers_eq h e ha₁ ha₂
  · obtain ⟨L₁, A₁, _, _, _, _, hY₁, ha₁, _, hl₁, _⟩ := lemma8_I3 h ht₁
    obtain ⟨L₂, A₂, _, _, _, _, hY₂, ha₂, _, hl₂, _⟩ := lemma8_I3 h ht₂
    -- One answer yielded: one success leaf to the left of the stack.
    obtain ⟨e₁, rfl⟩ : ∃ e₁, A₁ = [e₁] := by
      cases A₁ with
      | nil => cases hY₁
      | cons e₁ A₁ =>
        cases A₁ with
        | nil => exact ⟨e₁, rfl⟩
        | cons _ _ => cases hY₁
    obtain ⟨e₂, rfl⟩ : ∃ e₂, A₂ = [e₂] := by
      cases A₂ with
      | nil => cases hY₂
      | cons e₂ A₂ =>
        cases A₂ with
        | nil => exact ⟨e₂, rfl⟩
        | cons _ _ => cases hY₂
    have hm₁ := (hl₁ e₁.1).mp (List.mem_singleton.mpr rfl)
    have hm₂ := (hl₂ e₂.1).mp (List.mem_singleton.mpr rfl)
    -- A success leaf to the left of the first answer would be to the left of the stack.
    have f₁ : ¬ PathLeft e₂.1 e₁.1 := fun hlt => by
      have := (hl₁ e₂.1).mpr ⟨hm₂.1, LeftOf.of_left hlt hm₁.2⟩
      rw [List.mem_singleton.mp this] at hlt
      exact PathLeft.irrefl _ hlt
    have f₂ : ¬ PathLeft e₁.1 e₂.1 := fun hlt => by
      have := (hl₂ e₁.1).mpr ⟨hm₁.1, LeftOf.of_left hlt hm₂.2⟩
      rw [List.mem_singleton.mp this] at hlt
      exact PathLeft.irrefl _ hlt
    have he := leaf_first_unique h hm₁.1 hm₂.1 f₁ f₂
    have a₁ := ha₁ e₁ (List.mem_singleton.mpr rfl)
    have a₂ := ha₂ e₂ (List.mem_singleton.mpr rfl)
    rw [he] at a₁
    simp only [List.map_cons, List.map_nil, List.cons.injEq] at hY₁ hY₂
    rw [← hY₁.1, ← hY₂.1]
    exact AnswerAt.unique h a₁ a₂
  · obtain ⟨_, A₁, _, hY₁, _, _, hl₁⟩ := lemma8_exhausted h ht₁
    obtain ⟨_, A₂, _, _, _, _, hY₂, _, _, hl₂, _⟩ := lemma8_I3 h ht₂
    cases A₂ with
    | nil => cases hY₂
    | cons e₂ A₂ =>
      have hleaf := ((hl₂ e₂.1).mp (List.mem_cons.mpr (Or.inl rfl))).1
      have := (hl₁ e₂.1).mpr hleaf
      rw [List.map_eq_nil_iff.mp hY₁] at this
      exact List.not_mem_nil this

end Tree

end StreamLog
