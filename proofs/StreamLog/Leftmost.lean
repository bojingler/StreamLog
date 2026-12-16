/-
Theorem 5(c) for an infinite search tree (§4.3): the tree has a leftmost infinite branch
(it is finitely branching), the traversal never ends, and the answers it yields are exactly
those of the success leaves to the left of that branch, in left-to-right order, each after
finitely many steps; a success leaf to the right of the branch is never yielded.

A node lies on the leftmost infinite branch (`OnLeftmost`) if its subtree is infinite and,
at every ancestor, the children to the left of the one on the way to it have finite
subtrees. Such nodes exist at every depth (`leftmost_exists`, König's argument: a node with
an infinite subtree has a child with one, `finiteAt_of_kids`, and the least such child is
taken) and form one chain (`OnLeftmost.chain`). The traversal reaches each of them with
exactly the leaves to its left yielded (`traverse_leftmost`, by induction along the branch:
the children to the left are finite and traversed one after the other, `traverse_list`),
and by (I3) it never yields anything else (`yielded_left`): a node of the branch is never
to the left of the stack, since everything to the left of the stack has been visited and is
finite.
-/
import StreamLog.Traverse

namespace StreamLog

/-- The node at `π` lies on the leftmost infinite branch of the tree: its subtree is
infinite, and at every ancestor the children to the left of the one on the way to `π` have
finite subtrees (a path that is no node counts as finite: nothing lies below it). -/
def OnLeftmost (P : Program) (b₀ : Branch) (π : List Nat) : Prop :=
  ¬ FiniteAt P b₀ π ∧ ∀ x j τ, π = x ++ j :: τ → ∀ i, i < j → FiniteAt P b₀ (x ++ [i])

/-- `l` is to the left of the leftmost infinite branch. -/
def LeftOfLeftmost (P : Program) (b₀ : Branch) (l : List Nat) : Prop :=
  ∃ π, OnLeftmost P b₀ π ∧ PathLeft l π

/-- `l` is to the right of the leftmost infinite branch. -/
def RightOfLeftmost (P : Program) (b₀ : Branch) (l : List Nat) : Prop :=
  ∃ π, OnLeftmost P b₀ π ∧ PathLeft π l

/-! ### Paths -/

/-- The least number with a property, classically. -/
theorem exists_least {Q : Nat → Prop} {n : Nat} (hn : Q n) :
    ∃ m, Q m ∧ ∀ k, k < m → ¬ Q k := by
  refine Classical.byContradiction fun hno => ?_
  have hall : ∀ k m, m ≤ k → ¬ Q m := by
    intro k
    induction k with
    | zero =>
      intro m hm hq
      have hm0 : m = 0 := by omega
      subst hm0
      exact hno ⟨0, hq, fun k hk => absurd hk (Nat.not_lt_zero k)⟩
    | succ k ih =>
      intro m hm hq
      rcases Nat.lt_or_ge m (k + 1) with h | h
      · exact ih m (by omega) hq
      · have e : m = k + 1 := by omega
        subst e
        exact hno ⟨k + 1, hq, fun j hj => ih j (by omega)⟩
  exact hall n n (Nat.le_refl n) hn

/-- A path ending in `i`, split at one of its entries: the last one, or an earlier one. -/
theorem snoc_decomp {π x τ : List Nat} {i j : Nat} (e : π ++ [i] = x ++ j :: τ) :
    (x = π ∧ j = i ∧ τ = []) ∨ ∃ τ', τ = τ' ++ [i] ∧ π = x ++ j :: τ' := by
  rcases List.eq_nil_or_concat τ with rfl | ⟨τ', k, eτ⟩
  · obtain ⟨h₁, h₂⟩ := List.append_inj' e rfl
    obtain ⟨h₃, -⟩ := List.cons.inj h₂
    exact Or.inl ⟨h₁.symm, h₃.symm, rfl⟩
  · rw [List.concat_eq_append] at eτ
    subst eτ
    have e' : π ++ [i] = (x ++ j :: τ') ++ [k] := by rw [e]; simp
    obtain ⟨h₁, h₂⟩ := List.append_inj' e' rfl
    obtain ⟨h₃, -⟩ := List.cons.inj h₂
    subst h₃
    exact Or.inr ⟨τ', rfl, h₁⟩

/-- Two paths in left-to-right order agree up to an entry where the first is smaller. -/
theorem PathLeft.split : ∀ {π π' : List Nat}, PathLeft π π' →
    ∃ x j τ j' τ', π = x ++ j :: τ ∧ π' = x ++ j' :: τ' ∧ j < j'
  | [], _, h => absurd h (PathLeft.nil_left _)
  | _ :: _, [], h => absurd h (PathLeft.nil_right _)
  | i :: π, k :: π', h => by
    rcases h with h | ⟨rfl, h⟩
    · exact ⟨[], i, π, k, π', rfl, rfl, h⟩
    · obtain ⟨x, j, τ, j', τ', e, e', hj⟩ := PathLeft.split h
      exact ⟨i :: x, j, τ, j', τ', by rw [e]; rfl, by rw [e']; rfl, hj⟩

/-- A common prefix does not change the order. -/
theorem PathLeft.cancel : ∀ (x : List Nat) {a b : List Nat}, PathLeft (x ++ a) (x ++ b) →
    PathLeft a b
  | [], _, _, h => h
  | c :: x, _, _, h => by
    rcases h with h | ⟨_, h⟩
    · exact absurd h (Nat.lt_irrefl c)
    · exact PathLeft.cancel x h

/-- To the left of `π ++ [i]`: to the left of `π`, or below a child of `π` before `i`. -/
theorem PathLeft.snoc_cases {l π : List Nat} {i : Nat} (h : PathLeft l (π ++ [i])) :
    PathLeft l π ∨ ∃ j τ, j < i ∧ l = π ++ j :: τ := by
  rcases PathLeft.trichotomy l π with hl | hl | ⟨τ, rfl⟩ | ⟨τ, rfl⟩
  · exact Or.inl hl
  · exact absurd h (PathLeft.asymm (PathLeft.append_right [i] hl))
  · rw [List.append_assoc] at h
    exact absurd h (PathLeft.not_ext_right l (τ ++ [i]))
  · cases τ with
    | nil =>
      rw [List.append_nil] at h
      exact absurd h (PathLeft.not_ext_right π [i])
    | cons j τ =>
      have h' := PathLeft.cancel π h
      rcases h' with hj | ⟨_, h'⟩
      · exact Or.inr ⟨j, τ, hj, rfl⟩
      · exact absurd h' (PathLeft.nil_right τ)

section Leftmost

variable {P : Program} {cls : Sym → List (List Var × Goal)} {Δ : NCtx} {ū : List Term}
  {τs : List Ty} {b₀ : Branch}

/-! ### Finite subtrees -/

theorem FiniteAt.append {π : List Nat} (h : FiniteAt P b₀ π) (σ : List Nat) :
    FiniteAt P b₀ (π ++ σ) := by
  obtain ⟨L, hL⟩ := h
  exact ⟨L, fun τ hτ => by rw [List.append_assoc] at hτ ⊢; exact hL _ hτ⟩

/-- A path that is no node has a finite subtree: nothing lies below it. -/
theorem FiniteAt.of_not_node {π : List Nat} (h : ¬ IsNode P b₀ π) : FiniteAt P b₀ π := by
  refine ⟨[], fun τ hτ => absurd ?_ h⟩
  cases τ with
  | nil => rwa [List.append_nil] at hτ
  | cons i τ =>
    obtain ⟨b, hb⟩ := hτ
    obtain ⟨b₁, _, hn, _⟩ := Node.prefix hb π i τ rfl
    exact ⟨b₁, hn⟩

/-- Finitely many finite subtrees are held by lists of a common bound. -/
theorem finite_bound : ∀ (ks : List (List Nat × Branch)), (∀ k, k ∈ ks → FiniteAt P b₀ k.1) →
    ∃ n, ∀ k, k ∈ ks → ∃ L : List (List Nat), L.length ≤ n ∧
      ∀ τ, IsNode P b₀ (k.1 ++ τ) → k.1 ++ τ ∈ L
  | [], _ => ⟨0, fun _ hk => by cases hk⟩
  | k :: ks, hf => by
    obtain ⟨L, hL⟩ := hf k List.mem_cons_self
    obtain ⟨n, hn⟩ := finite_bound ks (fun k' hk' => hf k' (List.mem_cons_of_mem _ hk'))
    refine ⟨L.length + n, fun k' hk' => ?_⟩
    rcases List.mem_cons.1 hk' with rfl | hk'
    · exact ⟨L, by omega, hL⟩
    · obtain ⟨L', hL', hc⟩ := hn k' hk'
      exact ⟨L', by omega, hc⟩

/-! ### The leftmost infinite branch -/

theorem OnLeftmost.node {π : List Nat} (h : OnLeftmost P b₀ π) : ∃ b, Node P b₀ π b :=
  Classical.byContradiction fun hn => h.1 (FiniteAt.of_not_node hn)

theorem OnLeftmost.root (h : ¬ FiniteAt P b₀ []) : OnLeftmost P b₀ [] :=
  ⟨h, fun x j τ e => by simp at e⟩

theorem OnLeftmost.parent {π : List Nat} {i : Nat} (h : OnLeftmost P b₀ (π ++ [i])) :
    OnLeftmost P b₀ π :=
  ⟨fun hf => h.1 (hf.append [i]), fun x j τ e k hk => h.2 x j (τ ++ [i]) (by rw [e]; simp) k hk⟩

/-- A node of the branch is no success leaf, so a step puts its children in its place. -/
theorem OnLeftmost.step (h : TreeOk P cls Δ ū τs b₀) {π : List Nat} {b : Branch}
    (hπ : OnLeftmost P b₀ π) (hn : Node P b₀ π b) (Ξ : Stack) :
    ∃ N, SStep P (b :: Ξ) (N ++ Ξ) ∧ SStep P [b] N := by
  obtain ⟨r, G⟩ := b
  have hG : G ≠ .nil := by
    intro hG
    subst hG
    exact hπ.1 (finiteAt_answer h hn)
  obtain ⟨Ξ', hs⟩ := lemma5_b_progress' (variantsExist_of_clauses h.variants) h.ok.aggTyped Ξ
    (lemma5_c' h.ok h.root hn) hG
  obtain ⟨N, rfl, hs₁⟩ := SStep.head hs
  exact ⟨N, hs, hs₁⟩

/-- **König's step.** A node of the branch has a child on the branch: some child has an
infinite subtree, since the node has finitely many children (`finiteAt_of_kids`), and the
least such child is on the branch. -/
theorem OnLeftmost.extend (h : TreeOk P cls Δ ū τs b₀) {π : List Nat} (hπ : OnLeftmost P b₀ π) :
    ∃ i, OnLeftmost P b₀ (π ++ [i]) := by
  obtain ⟨b, hn⟩ := hπ.node
  obtain ⟨N, _, hs₁⟩ := hπ.step h hn []
  have hk : ∃ k, k ∈ kidsAt π 0 N ∧ ¬ FiniteAt P b₀ k.1 :=
    Classical.byContradiction fun hno => hπ.1 (finiteAt_of_kids h hn hs₁ fun k hk =>
      Classical.byContradiction fun hk' => hno ⟨k, hk, hk'⟩)
  obtain ⟨k, hk, hkf⟩ := hk
  obtain ⟨i₀, h₁, _⟩ := kidsAt_mem π N 0 k hk
  rw [h₁, Nat.zero_add] at hkf
  obtain ⟨i, hi, hmin⟩ := exists_least (Q := fun i => ¬ FiniteAt P b₀ (π ++ [i])) hkf
  refine ⟨i, hi, fun x j τ e m hm => ?_⟩
  rcases snoc_decomp e with ⟨rfl, rfl, rfl⟩ | ⟨τ', rfl, e'⟩
  · exact Classical.byContradiction (hmin m hm)
  · exact hπ.2 x j τ' e' m hm

/-- The branch has a node at every depth. -/
theorem leftmost_exists (h : TreeOk P cls Δ ū τs b₀) (hinf : ¬ FiniteAt P b₀ []) :
    ∀ n, ∃ π, π.length = n ∧ OnLeftmost P b₀ π := by
  intro n
  induction n with
  | zero => exact ⟨[], rfl, OnLeftmost.root hinf⟩
  | succ n ih =>
    obtain ⟨π, hl, hπ⟩ := ih
    obtain ⟨i, hi⟩ := hπ.extend h
    exact ⟨π ++ [i], by simp [hl], hi⟩

/-- The nodes of the branch form one chain: of any two, one is an ancestor of the other. -/
theorem OnLeftmost.chain {π π' : List Nat} (h : OnLeftmost P b₀ π) (h' : OnLeftmost P b₀ π') :
    (∃ τ, π' = π ++ τ) ∨ ∃ τ, π = π' ++ τ := by
  have side : ∀ {π π' : List Nat}, OnLeftmost P b₀ π → OnLeftmost P b₀ π' →
      ¬ PathLeft π π' := by
    intro π π' h h' hl
    obtain ⟨x, j, τ, j', τ', rfl, rfl, hj⟩ := PathLeft.split hl
    have hf := (h'.2 x j' τ' rfl j hj).append τ
    rw [List.append_assoc] at hf
    exact h.1 hf
  rcases PathLeft.trichotomy π π' with hl | hl | hp | hp
  · exact absurd hl (side h h')
  · exact absurd hl (side h' h)
  · exact Or.inl hp
  · exact Or.inr hp

/-- So there is one node of the branch at each depth. -/
theorem OnLeftmost.unique {π π' : List Nat} (h : OnLeftmost P b₀ π) (h' : OnLeftmost P b₀ π')
    (hl : π.length = π'.length) : π = π' := by
  rcases h.chain h' with ⟨τ, rfl⟩ | ⟨τ, rfl⟩
  · rw [List.length_append] at hl
    have : τ = [] := List.eq_nil_of_length_eq_zero (by omega)
    simp [this]
  · rw [List.length_append] at hl
    have : τ = [] := List.eq_nil_of_length_eq_zero (by omega)
    simp [this]

/-- No path is both to the left and to the right of the branch. -/
theorem left_not_right {l : List Nat} (hl : LeftOfLeftmost P b₀ l) :
    ¬ RightOfLeftmost P b₀ l := by
  rintro ⟨π, hπ, hr⟩
  obtain ⟨π', hπ', hl'⟩ := hl
  rcases hπ.chain hπ' with ⟨τ, rfl⟩ | ⟨τ, rfl⟩
  · exact PathLeft.not_ext_right π τ (PathLeft.trans hr hl')
  · exact PathLeft.not_ext_left π' τ (PathLeft.trans hr hl')

/-! ### The traversal along the branch -/

theorem kidsAt_append (π : List Nat) : ∀ (n : Nat) (ks₁ ks₂ : List Branch),
    kidsAt π n (ks₁ ++ ks₂) = kidsAt π n ks₁ ++ kidsAt π (n + ks₁.length) ks₂ := by
  intro n ks₁
  induction ks₁ generalizing n with
  | nil => intro ks₂; simp [kidsAt]
  | cons k ks ih =>
    intro ks₂
    show (π ++ [n], k) :: kidsAt π (n + 1) (ks ++ ks₂) =
      (π ++ [n], k) :: (kidsAt π (n + 1) ks ++ kidsAt π (n + (ks.length + 1)) ks₂)
    rw [ih (n + 1), show n + 1 + ks.length = n + (ks.length + 1) by omega]

/-- **The traversal along the branch.** For every node of the branch, the traversal reaches a
configuration with that node on top of the stack and the answers of exactly the success
leaves to its left yielded, in left-to-right order. -/
theorem traverse_leftmost {p : PredSym} (h : TreeOk P cls Δ ū τs (rootBranch p ū)) :
    ∀ (n : Nat) {π : List Nat}, π.length = n → OnLeftmost P (rootBranch p ū) π →
      ∃ (b : Branch) (Ξ : Stack) (A : List (List Nat × Subst)),
        Node P (rootBranch p ū) π b ∧ Trav P p ū (b :: Ξ, A.map Prod.snd) ∧
        Leaves P (rootBranch p ū) ū (fun l => PathLeft l π) A := by
  intro n
  induction n with
  | zero =>
    intro π hl _
    have e : π = [] := List.eq_nil_of_length_eq_zero hl
    subst e
    refine ⟨rootBranch p ū, [], [], Node.root, Star.refl, ⟨List.Pairwise.nil,
      (fun e he => by cases he), fun l => ?_⟩⟩
    simp only [List.map_nil, List.not_mem_nil, false_iff, not_and]
    exact fun _ => PathLeft.nil_right l
  | succ n ih =>
    intro π hl hπ
    rcases List.eq_nil_or_concat π with rfl | ⟨π₀, i, eπ⟩
    · simp at hl
    rw [List.concat_eq_append] at eπ
    subst eπ
    have hπ₀ := hπ.parent
    obtain ⟨b, Ξ, A, hn, ht, hlv⟩ := ih (by simp at hl; omega) hπ₀
    obtain ⟨N, hs, hs₁⟩ := hπ₀.step h hn Ξ
    obtain ⟨bi, hbi⟩ := hπ.node
    have hi : i < N.length := kid_lt h hn hs₁ ⟨bi, hbi⟩
    -- the children before `i`, finite, and the child at `i`
    let ks := kidsAt π₀ 0 (N.take i)
    have hsplit : N = N.take i ++ N[i] :: N.drop (i + 1) := by
      rw [← List.drop_eq_getElem_cons hi, List.take_append_drop]
    have hks_mem : ∀ k, k ∈ ks → k ∈ kidsAt π₀ 0 N := by
      intro k hk
      rw [hsplit, kidsAt_append]
      exact List.mem_append_left _ hk
    have hks_idx : ∀ k, k ∈ ks → ∃ j, j < i ∧ k.1 = π₀ ++ [j] := by
      intro k hk
      obtain ⟨j, h₁, h₂⟩ := kidsAt_mem π₀ (N.take i) 0 k hk
      obtain ⟨hj, _⟩ := List.getElem?_eq_some_iff.1 h₂
      rw [List.length_take] at hj
      exact ⟨j, by omega, by rw [h₁, Nat.zero_add]⟩
    have hks_fin : ∀ k, k ∈ ks → FiniteAt P (rootBranch p ū) k.1 := by
      intro k hk
      obtain ⟨j, hj, e⟩ := hks_idx k hk
      rw [e]
      exact hπ.2 π₀ i [] rfl j hj
    obtain ⟨m, hm⟩ := finite_bound ks hks_fin
    obtain ⟨A₂, hs₂, hl₂⟩ := traverse_list (traverse_finite h m) ks (kidsAt_pairwise π₀ _ 0)
      (fun k hk => kidsAt_node hn hs₁ k (hks_mem k hk)) hm
      (N[i] :: (N.drop (i + 1) ++ Ξ)) (A.map Prod.snd)
    have hNi : Node P (rootBranch p ū) (π₀ ++ [i]) N[i] :=
      Node.child hn ⟨N, hs₁, List.getElem?_eq_getElem hi⟩
    refine ⟨N[i], N.drop (i + 1) ++ Ξ, A ++ A₂, hNi, ?_, ⟨?_, ?_, ?_⟩⟩
    · -- the step at the node of the branch, then the children to the left
      have hstack : N ++ Ξ = ks.map Prod.snd ++ (N[i] :: (N.drop (i + 1) ++ Ξ)) := by
        show N ++ Ξ = (kidsAt π₀ 0 (N.take i)).map Prod.snd ++ (N[i] :: (N.drop (i + 1) ++ Ξ))
        rw [kidsAt_snd π₀ (N.take i) 0]
        have h3 : N ++ Ξ = (N.take i ++ N[i] :: N.drop (i + 1)) ++ Ξ := congrArg (· ++ Ξ) hsplit
        rw [h3, List.append_assoc, List.cons_append]
      have hstep : DStep P ū (b :: Ξ, A.map Prod.snd)
          (ks.map Prod.snd ++ (N[i] :: (N.drop (i + 1) ++ Ξ)), A.map Prod.snd) := by
        rw [← hstack]
        exact DStep.step hs
      show Star (DStep P ū) ([rootBranch p ū], [])
        (N[i] :: (N.drop (i + 1) ++ Ξ), (A ++ A₂).map Prod.snd)
      rw [List.map_append]
      exact (Star.trans ht (Star.single hstep)).trans hs₂
    · rw [List.map_append, List.pairwise_append]
      refine ⟨hlv.order, hl₂.order, fun a ha c hc => ?_⟩
      obtain ⟨_, hal⟩ := (hlv.leaves a).1 ha
      obtain ⟨_, k, hk, τ, rfl⟩ := (hl₂.leaves c).1 hc
      obtain ⟨j, _, e⟩ := hks_idx k hk
      rw [e, List.append_assoc]
      exact PathLeft.append_left _ hal
    · intro e he
      rcases List.mem_append.1 he with he | he
      · exact hlv.answerAt e he
      · exact hl₂.answerAt e he
    · intro l
      rw [List.map_append, List.mem_append, hlv.leaves, hl₂.leaves]
      constructor
      · rintro (⟨hlf, hll⟩ | ⟨hlf, k, hk, τ, rfl⟩)
        · exact ⟨hlf, PathLeft.append_left [i] hll⟩
        · obtain ⟨j, hj, e⟩ := hks_idx k hk
          refine ⟨hlf, ?_⟩
          rw [e]
          exact PathLeft.append_right τ (PathLeft.snoc π₀ hj)
      · rintro ⟨hlf, hll⟩
        rcases PathLeft.snoc_cases hll with hll | ⟨j, τ, hj, rfl⟩
        · exact Or.inl ⟨hlf, hll⟩
        · refine Or.inr ⟨hlf, ?_⟩
          obtain ⟨r, hr⟩ := hlf
          have hjN : j < N.length := kid_lt h hn hs₁ (IsNode.child_of ⟨_, hr⟩)
          have hjt : j < (N.take i).length := by rw [List.length_take]; omega
          obtain ⟨k, hk, hk1⟩ := List.mem_map.1 (kidsAt_fst_mem π₀ (N.take i) 0 j hjt)
          refine ⟨k, hk, τ, ?_⟩
          rw [hk1, Nat.zero_add, List.append_assoc]
          rfl

/-- Every configuration of the traversal has, after `Y`, only answers of leaves to the left
of the branch: a node of the branch is never to the left of the stack, because what lies to
the left of the stack has been visited completely and is finite (I3). -/
theorem yielded_left {p : PredSym} (h : TreeOk P cls Δ ū τs (rootBranch p ū))
    (hinf : ¬ FiniteAt P (rootBranch p ū) []) {c : IterCfg} (ht : Trav P p ū c) :
    ∃ A : List (List Nat × Subst), A.map Prod.snd = c.2 ∧ (A.map Prod.fst).Pairwise PathLeft ∧
      ∀ e, e ∈ A → AnswerAt P (rootBranch p ū) ū e.1 e.2 ∧
        LeftOfLeftmost P (rootBranch p ū) e.1 := by
  obtain ⟨L, A, V, _, _, hleft, hans, hansAt, hord, hleaves, _⟩ := lemma8_I3 h ht
  refine ⟨A, hans, hord, fun e he => ⟨hansAt e he, ?_⟩⟩
  obtain ⟨⟨r, hlf⟩, hlo⟩ := (hleaves e.1).1 (List.mem_map_of_mem he)
  obtain ⟨π, hlen, hπ⟩ := leftmost_exists h hinf (e.1.length + 1)
  refine ⟨π, hπ, ?_⟩
  rcases PathLeft.trichotomy e.1 π with hl | hl | ⟨τ, rfl⟩ | ⟨τ, hτ⟩
  · exact hl
  · -- the node of the branch would be to the left of the stack, hence finite
    exfalso
    have hπl := LeftOf.of_left hl hlo
    obtain ⟨_, hπn⟩ := hπ.node
    have hfin : FiniteAt P (rootBranch p ū) π := by
      refine ⟨V, fun τ hτ => ?_⟩
      exact (hleft (π ++ τ) hτ ((hleft π ⟨_, hπn⟩ hπl).2 τ)).1
    exact hπ.1 hfin
  · exfalso
    obtain ⟨_, hπn⟩ := hπ.node
    have := leaf_below h hlf ⟨_, hπn⟩
    subst this
    simp at hlen
  · exfalso
    have := congrArg List.length hτ
    simp at this
    omega

/-- **Theorem 5(c), an infinite tree.** If `𝒯(p(ū))` is infinite:
- it has a leftmost infinite branch: a node of it at every depth, all on one chain;
- the traversal is infinite: every configuration it reaches has a nonempty stack and a next
  configuration;
- every answer it has yielded is the answer of a success leaf to the left of the branch, in
  left-to-right order, so a leaf to the right of the branch is never yielded;
- every success leaf to the left of the branch is yielded after finitely many steps. -/
theorem theorem5_c_infinite {p : PredSym} (h : TreeOk P cls Δ ū τs (rootBranch p ū))
    (hinf : ¬ FiniteAt P (rootBranch p ū) []) :
    (∀ n, ∃ π, π.length = n ∧ OnLeftmost P (rootBranch p ū) π) ∧
    (∀ π π', OnLeftmost P (rootBranch p ū) π → OnLeftmost P (rootBranch p ū) π' →
      (∃ τ, π' = π ++ τ) ∨ ∃ τ, π = π' ++ τ) ∧
    (∀ c, Trav P p ū c → c.1 ≠ [] ∧ ∃ c', DStep P ū c c') ∧
    (∀ c, Trav P p ū c → ∃ A : List (List Nat × Subst), A.map Prod.snd = c.2 ∧
      (A.map Prod.fst).Pairwise PathLeft ∧
      ∀ e, e ∈ A → AnswerAt P (rootBranch p ū) ū e.1 e.2 ∧
        LeftOfLeftmost P (rootBranch p ū) e.1 ∧ ¬ RightOfLeftmost P (rootBranch p ū) e.1) ∧
    (∀ l, IsLeaf P (rootBranch p ū) l → LeftOfLeftmost P (rootBranch p ū) l →
      ∃ c, Trav P p ū c ∧ ∃ A : List (List Nat × Subst), A.map Prod.snd = c.2 ∧
        ∃ η, (l, η) ∈ A ∧ AnswerAt P (rootBranch p ū) ū l η) := by
  refine ⟨leftmost_exists h hinf, fun π π' hπ hπ' => hπ.chain hπ', fun c ht => ?_,
    fun c ht => ?_, fun l hlf hll => ?_⟩
  · -- never exhausted, and always a next step
    obtain ⟨Ξ, Y⟩ := c
    cases Ξ with
    | nil => exact absurd ht (lemma8_infinite_root h hinf)
    | cons b Ξ =>
      refine ⟨List.cons_ne_nil _ _, ?_⟩
      obtain ⟨L, hL, hnodes, _⟩ := lemma8_I2 h ht
      cases L with
      | nil => cases hL
      | cons e L =>
        obtain ⟨he, -⟩ := List.cons.inj hL
        have hn := hnodes e List.mem_cons_self
        rw [he] at hn
        obtain ⟨r, G⟩ := b
        by_cases hG : G = .nil
        · subst hG
          obtain ⟨η, hη⟩ := answer_exists h hn
          exact ⟨_, DStep.yield hη⟩
        · obtain ⟨Ξ', hs⟩ := lemma5_b_progress' (variantsExist_of_clauses h.variants) h.ok.aggTyped Ξ
            (lemma5_c' h.ok h.root hn) hG
          exact ⟨_, DStep.step hs⟩
  · obtain ⟨A, hA, hord, hall⟩ := yielded_left h hinf ht
    exact ⟨A, hA, hord, fun e he =>
      ⟨(hall e he).1, (hall e he).2, left_not_right (hall e he).2⟩⟩
  · obtain ⟨π, hπ, hl⟩ := hll
    obtain ⟨b, Ξ, A, _, ht, hlv⟩ := traverse_leftmost h π.length rfl hπ
    obtain ⟨e, he, rfl⟩ := List.mem_map.1 ((hlv.leaves l).2 ⟨hlf, hl⟩)
    exact ⟨_, ht, A, rfl, e.2, he, hlv.answerAt e he⟩

end Leftmost

end StreamLog
