/-
StreamLog v0.11, §4.4: Lemma 8, the second part.

"For a node `N` of `𝒯(p(ū))`: if the subtree of `N` is finite with success
leaves `l₁, …, lₘ` in left-to-right order, then
`(N :: Ξ, Y) ↦* (Ξ, Y · η_{l₁} ⋯ η_{lₘ})` in finitely many steps; if the
subtree of `N` is infinite, no configuration reachable from `(N :: Ξ, Y)` has
stack `Ξ` or a proper suffix of `Ξ`."

A node is a branch at a path (`Node`); the subtree at `π` is finite when one
list holds every node below it (`FiniteAt`).

* The finite case (`traverse_finite`) is by induction on the length of such a
  list: the subtrees of the children are held by the list without `π`. The
  children are traversed one after the other (`traverse_list`). It needs a step
  at every node that is not an answer, which is Lemma 5(b)
  (`lemma5_b_progress'`, with the variants of §1.7, which exist:
  `variantsExist_of_clauses`), and an answer substitution at every success
  leaf, which exists because the answer is a ground instance of `ū`
  (`exists_mgu`). The answers come out as the success leaves below the node in
  left-to-right order, each with its answer (`Leaves`).
* The infinite case (`traverse_infinite`): every reachable stack has the form
  `M ++ Ξ` with an entry of `M` whose subtree is infinite, because an answer's
  subtree is finite (`finiteAt_answer`) and a node whose children all have
  finite subtrees has a finite subtree (`finiteAt_of_kids`; a node has finitely
  many children). This is the coinductive argument of the specification, as an
  invariant of every finite sequence of steps.

For the root: a finite tree is exhausted by the traversal, with the answers of
its success leaves in left-to-right order (`lemma8_finite_root`), and an
infinite tree is never exhausted (`lemma8_infinite_root`). With
`lemma8_exhausted` the traversal of a query is exhausted exactly when its tree
is finite.
-/
import StreamLog.Tree
import StreamLog.SearchProgress
import StreamLog.Variants

namespace StreamLog

/-- The subtree of the node at `π` is finite: one list holds every node below
it, `π` included. -/
def FiniteAt (P : Program) (b₀ : Branch) (π : List Nat) : Prop :=
  ∃ L : List (List Nat), ∀ τ, IsNode P b₀ (π ++ τ) → π ++ τ ∈ L

/-- `A` lists the success leaves that satisfy `below`, in left-to-right order,
each with its answer substitution. -/
structure Leaves (P : Program) (b₀ : Branch) (ū : List Term) (below : List Nat → Prop)
    (A : List (List Nat × Subst)) : Prop where
  order : (A.map Prod.fst).Pairwise PathLeft
  answerAt : ∀ e, e ∈ A → AnswerAt P b₀ ū e.1 e.2
  leaves : ∀ l, l ∈ A.map Prod.fst ↔ IsLeaf P b₀ l ∧ below l

section Traverse

variable {P : Program} {cls : Sym → List (List Var × Goal)} {Δ : NCtx} {ū : List Term}
  {τs : List Ty} {b₀ : Branch}

/-- A node below `π ++ [i]` makes `π ++ [i]` a node. -/
theorem IsNode.child_of {π : List Nat} {i : Nat} {τ : List Nat}
    (h : IsNode P b₀ (π ++ i :: τ)) : IsNode P b₀ (π ++ [i]) := by
  obtain ⟨b, hb⟩ := h
  obtain ⟨b₁, b₂, hn, hc⟩ := Node.prefix hb π i τ rfl
  exact ⟨b₂, Node.child hn hc⟩

/-- The children of a node are numbered below the number of branches a step
puts in its place. -/
theorem kid_lt (h : TreeOk P cls Δ ū τs b₀) {π : List Nat} {b : Branch} {N : Stack} {i : Nat}
    (hn : Node P b₀ π b) (hs : SStep P [b] N) (hi : IsNode P b₀ (π ++ [i])) : i < N.length := by
  obtain ⟨b₂, hb₂⟩ := hi
  obtain ⟨b₁, b₂', hn₁, hc⟩ := Node.prefix hb₂ π i [] rfl
  exact Node.child_lt h hn hs hn₁ hc

/-- The branches a step puts in place of a node are its children. -/
theorem kidsAt_node {π : List Nat} {b : Branch} {N : Stack} (hn : Node P b₀ π b)
    (hs : SStep P [b] N) : ∀ e, e ∈ kidsAt π 0 N → Node P b₀ e.1 e.2 := by
  intro e he
  obtain ⟨i, h₁, h₂⟩ := kidsAt_mem π N 0 e he
  rw [h₁, Nat.zero_add]
  exact Node.child hn ⟨N, hs, h₂⟩

/-- Below a success leaf there is nothing but the leaf. -/
theorem leaf_below (h : TreeOk P cls Δ ū τs b₀) {π : List Nat} {r : List Term}
    (hn : Node P b₀ π (r, .nil)) {τ : List Nat} (hτ : IsNode P b₀ (π ++ τ)) : τ = [] := by
  cases τ with
  | nil => rfl
  | cons i τ =>
    obtain ⟨b, hb⟩ := hτ
    exact absurd ⟨r, hn⟩ (not_leaf_of_ancestor h hb)

/-- A success leaf has a finite subtree. -/
theorem finiteAt_answer (h : TreeOk P cls Δ ū τs b₀) {π : List Nat} {r : List Term}
    (hn : Node P b₀ π (r, .nil)) : FiniteAt P b₀ π :=
  ⟨[π], fun τ hτ => by rw [leaf_below h hn hτ, List.append_nil]; exact List.mem_singleton_self π⟩

/-- A node whose children all have finite subtrees has a finite subtree: it has
finitely many children. -/
theorem finiteAt_of_kids (h : TreeOk P cls Δ ū τs b₀) {π : List Nat} {b : Branch} {N : Stack}
    (hn : Node P b₀ π b) (hs : SStep P [b] N)
    (hk : ∀ k, k ∈ kidsAt π 0 N → FiniteAt P b₀ k.1) : FiniteAt P b₀ π := by
  have one : ∀ ks : List (List Nat × Branch), (∀ k, k ∈ ks → FiniteAt P b₀ k.1) →
      ∃ L : List (List Nat), ∀ k, k ∈ ks → ∀ τ, IsNode P b₀ (k.1 ++ τ) → k.1 ++ τ ∈ L := by
    intro ks
    induction ks with
    | nil => intro _; exact ⟨[], fun k hk => by cases hk⟩
    | cons k ks ih =>
      intro hf
      obtain ⟨L₁, h₁⟩ := hf k List.mem_cons_self
      obtain ⟨L₂, h₂⟩ := ih (fun k' hk' => hf k' (List.mem_cons_of_mem _ hk'))
      refine ⟨L₁ ++ L₂, fun k' hk' τ hτ => ?_⟩
      rcases List.mem_cons.1 hk' with rfl | hk'
      · exact List.mem_append_left _ (h₁ τ hτ)
      · exact List.mem_append_right _ (h₂ k' hk' τ hτ)
  obtain ⟨L, hL⟩ := one _ hk
  refine ⟨π :: L, fun τ hτ => ?_⟩
  cases τ with
  | nil => rw [List.append_nil]; exact List.mem_cons_self
  | cons i τ =>
    have hi := kid_lt h hn hs (IsNode.child_of hτ)
    obtain ⟨k, hk, hk1⟩ := List.mem_map.1 (kidsAt_fst_mem π N 0 i hi)
    have e : π ++ i :: τ = k.1 ++ τ := by simp [hk1]
    rw [e] at hτ ⊢
    exact List.mem_cons_of_mem _ (hL k hk τ hτ)

/-- Every success leaf has an answer substitution: the answer is a ground
instance of `ū` (Lemma 5(c), (d)), so the two are unifiable. -/
theorem answer_exists (h : TreeOk P cls Δ ū τs b₀) {π : List Nat} {r : List Term}
    (hn : Node P b₀ π (r, .nil)) : ∃ η, IsMgu η ū r := by
  have hwm := lemma5_c' h.ok h.root hn
  have hgr := (lemma5_d_answer hwm).1
  obtain ⟨σ, hσ⟩ := hwm.2
  refine exists_mgu ⟨σ, ?_⟩
  rw [Term.substL_eq_self (θ := σ) (ts := r) (fun x hx => absurd hx (hgr x))]
  exact hσ.symm

/-- The statement of the finite case for one node, for subtrees that a list of
at most `n` paths holds. -/
def FinStmt (P : Program) (b₀ : Branch) (ū : List Term) (n : Nat) : Prop :=
  ∀ {π : List Nat} {b : Branch} {L : List (List Nat)}, L.length ≤ n → Node P b₀ π b →
    (∀ τ, IsNode P b₀ (π ++ τ) → π ++ τ ∈ L) → ∀ (Ξ : Stack) (Y : List Subst),
    ∃ A : List (List Nat × Subst), Star (DStep P ū) (b :: Ξ, Y) (Ξ, Y ++ A.map Prod.snd) ∧
      Leaves P b₀ ū (fun l => ∃ τ, l = π ++ τ) A

/-- Nodes in left-to-right order whose subtrees are finite are traversed one
after the other. -/
theorem traverse_list {n : Nat} (hone : FinStmt P b₀ ū n) :
    ∀ (ks : List (List Nat × Branch)), (ks.map Prod.fst).Pairwise PathLeft →
      (∀ k, k ∈ ks → Node P b₀ k.1 k.2) →
      (∀ k, k ∈ ks → ∃ L : List (List Nat), L.length ≤ n ∧
        ∀ τ, IsNode P b₀ (k.1 ++ τ) → k.1 ++ τ ∈ L) →
      ∀ (Ξ : Stack) (Y : List Subst), ∃ A : List (List Nat × Subst),
        Star (DStep P ū) (ks.map Prod.snd ++ Ξ, Y) (Ξ, Y ++ A.map Prod.snd) ∧
        Leaves P b₀ ū (fun l => ∃ k, k ∈ ks ∧ ∃ τ, l = k.1 ++ τ) A := by
  intro ks
  induction ks with
  | nil =>
    intro _ _ _ Ξ Y
    refine ⟨[], ?_, ⟨List.Pairwise.nil, (fun e he => by cases he), fun l => ?_⟩⟩
    · simp only [List.map_nil, List.nil_append, List.append_nil]
      exact Star.refl
    · simp
  | cons k ks ih =>
    intro hord hnodes hfin Ξ Y
    rw [List.map_cons, List.pairwise_cons] at hord
    obtain ⟨L, hLn, hL⟩ := hfin k List.mem_cons_self
    obtain ⟨A₁, hs₁, hl₁⟩ := hone hLn (hnodes k List.mem_cons_self) hL (ks.map Prod.snd ++ Ξ) Y
    obtain ⟨A₂, hs₂, hl₂⟩ := ih hord.2 (fun k' hk' => hnodes k' (List.mem_cons_of_mem _ hk'))
      (fun k' hk' => hfin k' (List.mem_cons_of_mem _ hk')) Ξ (Y ++ A₁.map Prod.snd)
    refine ⟨A₁ ++ A₂, ?_, ⟨?_, ?_, ?_⟩⟩
    · have e : Y ++ (A₁ ++ A₂).map Prod.snd = Y ++ A₁.map Prod.snd ++ A₂.map Prod.snd := by
        rw [List.map_append, List.append_assoc]
      rw [e]
      exact hs₁.trans hs₂
    · rw [List.map_append, List.pairwise_append]
      refine ⟨hl₁.order, hl₂.order, fun a ha c hc => ?_⟩
      obtain ⟨_, τ, rfl⟩ := (hl₁.leaves a).1 ha
      obtain ⟨_, k', hk', τ', rfl⟩ := (hl₂.leaves c).1 hc
      exact PathLeft.append_right τ (PathLeft.append_left τ' (hord.1 _ (List.mem_map_of_mem hk')))
    · intro e he
      rcases List.mem_append.1 he with he | he
      · exact hl₁.answerAt e he
      · exact hl₂.answerAt e he
    · intro l
      rw [List.map_append, List.mem_append, hl₁.leaves, hl₂.leaves]
      constructor
      · rintro (⟨hl, τ, rfl⟩ | ⟨hl, k', hk', τ, rfl⟩)
        · exact ⟨hl, k, List.mem_cons_self, τ, rfl⟩
        · exact ⟨hl, k', List.mem_cons_of_mem _ hk', τ, rfl⟩
      · rintro ⟨hl, k', hk', τ, rfl⟩
        rcases List.mem_cons.1 hk' with rfl | hk'
        · exact Or.inl ⟨hl, τ, rfl⟩
        · exact Or.inr ⟨hl, k', hk', τ, rfl⟩

/-- **Lemma 8, second part, the finite case.** A node whose subtree a list of
at most `n` paths holds is traversed in finitely many steps, `(b :: Ξ, Y) ↦*
(Ξ, Y · η_{l₁} ⋯ η_{lₘ})`, with the success leaves `l₁, …, lₘ` below it in
left-to-right order and their answer substitutions. -/
theorem traverse_finite (h : TreeOk P cls Δ ū τs b₀) : ∀ n, FinStmt P b₀ ū n := by
  intro n
  induction n with
  | zero =>
    intro π b L hLn hn hL Ξ Y
    have hm := hL [] ⟨b, by rw [List.append_nil]; exact hn⟩
    cases L with
    | nil => exact absurd hm List.not_mem_nil
    | cons _ _ => simp at hLn
  | succ n ih =>
    intro π b L hLn hn hL Ξ Y
    obtain ⟨r, G⟩ := b
    by_cases hG : G = .nil
    · subst hG
      obtain ⟨η, hη⟩ := answer_exists h hn
      refine ⟨[(π, η)], Star.single (DStep.yield hη), ⟨List.pairwise_singleton _ _, ?_, ?_⟩⟩
      · intro e he
        rw [List.mem_singleton.1 he]
        exact ⟨r, hn, hη⟩
      · intro l
        constructor
        · intro hl
          simp only [List.map_cons, List.map_nil, List.mem_singleton] at hl
          rw [hl]
          exact ⟨⟨r, hn⟩, [], (List.append_nil π).symm⟩
        · rintro ⟨⟨r', hl⟩, τ, rfl⟩
          rw [leaf_below h hn ⟨_, hl⟩, List.append_nil]
          simp
    · obtain ⟨Ξ', hs⟩ := lemma5_b_progress' (variantsExist_of_clauses h.variants) h.ok.aggTyped Ξ
        (lemma5_c' h.ok h.root hn) hG
      obtain ⟨N, rfl, hs₁⟩ := SStep.head hs
      have hπ : π ∈ L := by
        have := hL [] ⟨_, by rw [List.append_nil]; exact hn⟩
        rwa [List.append_nil] at this
      have hlen : (L.erase π).length ≤ n := by
        rw [List.length_erase_of_mem hπ]
        omega
      have hcover : ∀ k, k ∈ kidsAt π 0 N → ∃ L' : List (List Nat), L'.length ≤ n ∧
          ∀ τ, IsNode P b₀ (k.1 ++ τ) → k.1 ++ τ ∈ L' := by
        intro k hk
        refine ⟨L.erase π, hlen, fun τ hτ => ?_⟩
        obtain ⟨i, h₁, _⟩ := kidsAt_mem π N 0 k hk
        rw [h₁] at hτ ⊢
        have e : π ++ [0 + i] ++ τ = π ++ ((0 + i) :: τ) := by simp
        rw [e] at hτ ⊢
        refine (List.mem_erase_of_ne ?_).2 (hL _ hτ)
        intro he
        have := congrArg List.length he
        simp at this
      obtain ⟨A, hstar, hlv⟩ := traverse_list ih (kidsAt π 0 N) (kidsAt_pairwise π N 0)
        (kidsAt_node hn hs₁) hcover Ξ Y
      · refine ⟨A, ?_, ⟨hlv.order, hlv.answerAt, fun l => ?_⟩⟩
        · rw [kidsAt_snd π N 0] at hstar
          exact Star.trans (Star.single (DStep.step hs)) hstar
        · rw [hlv.leaves]
          constructor
          · rintro ⟨hl, k, hk, τ, rfl⟩
            obtain ⟨i, h₁, _⟩ := kidsAt_mem π N 0 k hk
            refine ⟨hl, [0 + i] ++ τ, ?_⟩
            rw [h₁, List.append_assoc]
          · rintro ⟨hl, τ, rfl⟩
            cases τ with
            | nil =>
              rw [List.append_nil] at hl
              obtain ⟨r', hl'⟩ := hl
              exact (Node.answer_no_step h hl' hn hs₁).elim
            | cons i τ =>
              obtain ⟨r', hl'⟩ := hl
              have hi := kid_lt h hn hs₁ (IsNode.child_of ⟨_, hl'⟩)
              obtain ⟨k, hk, hk1⟩ := List.mem_map.1 (kidsAt_fst_mem π N 0 i hi)
              refine ⟨⟨r', hl'⟩, k, hk, τ, ?_⟩
              simp [hk1]

/-- **Lemma 8, second part, the infinite case.** If the subtree of a node is
infinite, every configuration reachable from `(b :: Ξ, Y)` has a stack `M ++ Ξ`
with `M` nonempty, so its stack is neither `Ξ` nor a proper suffix of it. -/
theorem traverse_infinite (h : TreeOk P cls Δ ū τs b₀) {π : List Nat} {b : Branch}
    (hn : Node P b₀ π b) (hinf : ¬ FiniteAt P b₀ π) {Ξ : Stack} {Y : List Subst} {c : IterCfg}
    (hc : Star (DStep P ū) (b :: Ξ, Y) c) : ¬ ∃ pre, Ξ = pre ++ c.1 := by
  have inv : ∃ M : List (List Nat × Branch), c.1 = M.map Prod.snd ++ Ξ ∧
      (∀ e, e ∈ M → Node P b₀ e.1 e.2) ∧ ∃ e, e ∈ M ∧ ¬ FiniteAt P b₀ e.1 := by
    induction hc with
    | refl => exact ⟨[(π, b)], rfl, fun e he => by rw [List.mem_singleton.1 he]; exact hn,
        (π, b), List.mem_singleton_self _, hinf⟩
    | tail _ hd ih =>
      obtain ⟨M, hM, hnodes, e, he, hef⟩ := ih
      cases M with
      | nil => cases he
      | cons m M' =>
        cases hd with
        | step hs =>
          dsimp only at hM ⊢
          rw [hM, List.map_cons, List.cons_append] at hs
          obtain ⟨N, rfl, hs₁⟩ := SStep.head hs
          have hm := hnodes m List.mem_cons_self
          refine ⟨kidsAt m.1 0 N ++ M', ?_, fun e' he' => ?_, ?_⟩
          · rw [List.map_append, kidsAt_snd, List.append_assoc]
          · rcases List.mem_append.1 he' with he' | he'
            · exact kidsAt_node hm hs₁ e' he'
            · exact hnodes e' (List.mem_cons_of_mem _ he')
          · rcases List.mem_cons.1 he with rfl | he
            · refine Classical.byContradiction fun hall => hef ?_
              refine finiteAt_of_kids h hm hs₁ fun k hk => Classical.byContradiction fun hk' => ?_
              exact hall ⟨k, List.mem_append_left _ hk, hk'⟩
            · exact ⟨e, List.mem_append_right _ he, hef⟩
        | yield hη =>
          dsimp only at hM ⊢
          rw [List.map_cons, List.cons_append] at hM
          obtain ⟨hm2, hrest⟩ := List.cons.inj hM
          refine ⟨M', hrest, fun e' he' => hnodes e' (List.mem_cons_of_mem _ he'), ?_⟩
          rcases List.mem_cons.1 he with rfl | he
          · have hm := hnodes _ List.mem_cons_self
            rw [← hm2] at hm
            exact absurd (finiteAt_answer h hm) hef
          · exact ⟨e, he, hef⟩
  rintro ⟨pre, hpre⟩
  obtain ⟨M, hM, _, e, he, _⟩ := inv
  have h₁ := congrArg List.length hpre
  rw [hM, List.length_append, List.length_append, List.length_map] at h₁
  have : 0 < M.length := List.length_pos_of_mem he
  omega

/-- **Lemma 8, second part, at the root.** A finite search tree is exhausted by
the traversal, which yields the answers of its success leaves in left-to-right
order. -/
theorem lemma8_finite_root {p : PredSym} (h : TreeOk P cls Δ ū τs (rootBranch p ū))
    (hfin : FiniteAt P (rootBranch p ū) []) :
    ∃ A : List (List Nat × Subst), Trav P p ū ([], A.map Prod.snd) ∧
      Leaves P (rootBranch p ū) ū (fun _ => True) A := by
  obtain ⟨L, hL⟩ := hfin
  obtain ⟨A, hs, hl⟩ := traverse_finite h L.length (Nat.le_refl _) Node.root hL [] []
  refine ⟨A, ?_, ⟨hl.order, hl.answerAt, fun l => ?_⟩⟩
  · show Star (DStep P ū) ([rootBranch p ū], []) ([], A.map Prod.snd)
    simpa using hs
  rw [hl.leaves]
  exact ⟨fun ⟨hl', _⟩ => ⟨hl', trivial⟩, fun ⟨hl', _⟩ => ⟨hl', l, rfl⟩⟩

/-- **Lemma 8, second part, at the root.** An infinite search tree is never
exhausted: no configuration of the traversal has the empty stack. -/
theorem lemma8_infinite_root {p : PredSym} (h : TreeOk P cls Δ ū τs (rootBranch p ū))
    (hinf : ¬ FiniteAt P (rootBranch p ū) []) {Y : List Subst} : ¬ Trav P p ū ([], Y) := by
  intro ht
  exact traverse_infinite h Node.root hinf ht ⟨[], rfl⟩

end Traverse

end StreamLog
