/-
StreamLog v0.11, §4.2: **Lemma 10(c), finitely many instances**, and R28.

"Let `Inst` be the least set of pairs of a declaration and a closed instance
substitution for it that contains every pair used in an admissible typing of
`P₀` (§2.7), in a table or in `Ext`, and that contains, with `(d, σ)`, every
`(d', σ'σ)` such that `d` uses `d'` at `σ'` (§1.9). `Inst` is finite."

The development has declarations as maps and no program text, so the
dependency graph of §1.9 is given here as data (`DepGraph`): the declarations,
the type parameters of each, and the uses of each with the instance
substitution of the use, in types over the parameters of the using declaration
(`WF.over`). A *group* is a set of declarations that reach each other
(`SameGroup`), the strongly connected components; the rule of §1.9 is
`WF.group`: "where a declaration uses a member of its own group, every type
argument of that use is a type parameter of the using declaration". The pairs
that `Inst` starts from are a finite list `I₀` (those of an admissible typing
of `P₀`, of the tables and of `Ext`: finitely many, since the program is
finite); the typing of §2.7 that supplies them is not modelled. An instance
substitution is identified by its values on the declaration's parameters,
which is all a use reads (`WF.over`).

The proof follows the sketch: the number of declarations reachable from a
declaration (`reachCount`) does not grow along a use, and falls when the use
leaves the group (`reachCount_lt`), which gives the acyclic order of the
groups without computing them. Inside a group, every instance takes its
values among the finitely many types of the instance it entered with; a use of
another group leads to a declaration of smaller count, from finitely many
instances. Induction on the count (`from_finite`), uniformly over all instances
whose values lie in a given finite list of types.

R28 (`r28_inst`, `r28_ints`): the chain `dᵢ(x) :- dᵢ₊₁(pair(x, x))` is used at
one instance per declaration, and the type argument of `dᵢ` has `2^(i−1)`
occurrences of `int`: finite is not small.
-/
import StreamLog.Instantiate

namespace StreamLog

/-- The dependency graph of a program (§1.9), as far as Lemma 10(c) needs it:
its declarations, the type parameters of each, and the uses of each, `d` uses
`d'` at `σ'`. -/
structure DepGraph where
  decls : List Sym
  params : Sym → List TParam
  uses : Sym → List (Sym × Inst)

namespace DepGraph

variable (G : DepGraph)

/-- Reachability along uses, reflexive and transitive. -/
inductive Reach : Sym → Sym → Prop where
  | refl (d : Sym) : Reach d d
  | step {d d' d'' : Sym} {σ' : Inst} : (d', σ') ∈ G.uses d → Reach d' d'' → Reach d d''

/-- Two declarations are in one group: they reach each other. -/
def SameGroup (d d' : Sym) : Prop := G.Reach d d' ∧ G.Reach d' d

/-- The conditions of §1.9 on the graph. -/
structure WF : Prop where
  /-- a use is of a declaration -/
  closed : ∀ d, d ∈ G.decls → ∀ u, u ∈ G.uses d → u.1 ∈ G.decls
  /-- the instance of a use is in types over the parameters of the using
  declaration -/
  over : ∀ d d' σ', (d', σ') ∈ G.uses d → ∀ π, π ∈ G.params d' →
    ∀ π', π' ∈ (σ' π).params → π' ∈ G.params d
  /-- no polymorphic recursion: inside a group, every type argument is a
  parameter of the using declaration -/
  group : ∀ d d' σ', (d', σ') ∈ G.uses d → G.SameGroup d d' →
    ∀ π, π ∈ G.params d' → ∃ π', π' ∈ G.params d ∧ σ' π = .param π'

/-- `Inst`: the least set of pairs that contains `I₀` and, with `(d, σ)`, every
`(d', σ'σ)` such that `d` uses `d'` at `σ'`. -/
inductive InInst (I₀ : List (Sym × Inst)) : Sym → Inst → Prop where
  | init {d : Sym} {σ : Inst} : (d, σ) ∈ I₀ → InInst I₀ d σ
  | use {d : Sym} {σ : Inst} {d' : Sym} {σ' : Inst} :
      InInst I₀ d σ → (d', σ') ∈ G.uses d → InInst I₀ d' (σ'.comp σ)

/-- The pairs reached from `(d, σ)` by uses. -/
inductive From : Sym → Inst → Sym → Inst → Prop where
  | refl (d : Sym) (σ : Inst) : From d σ d σ
  | step {d : Sym} {σ : Inst} {d₁ : Sym} {σ₁ : Inst} {d' : Sym} {σ' : Inst} :
      (d₁, σ₁) ∈ G.uses d → From d₁ (σ₁.comp σ) d' σ' → From d σ d' σ'

variable {G}

theorem Reach.trans {d d' d'' : Sym} (h₁ : G.Reach d d') (h₂ : G.Reach d' d'') : G.Reach d d'' := by
  induction h₁ with
  | refl => exact h₂
  | step hu _ ih => exact .step hu (ih h₂)

theorem Reach.single {d d' : Sym} {σ' : Inst} (h : (d', σ') ∈ G.uses d) : G.Reach d d' :=
  .step h (.refl d')

theorem From.snoc {d : Sym} {σ : Inst} {d₁ : Sym} {σ₁ : Inst} (h : G.From d σ d₁ σ₁)
    {d₂ : Sym} {σ₂ : Inst} (hu : (d₂, σ₂) ∈ G.uses d₁) : G.From d σ d₂ (σ₂.comp σ₁) := by
  induction h with
  | refl => exact .step hu (.refl _ _)
  | step hu' _ ih => exact .step hu' (ih hu)

theorem InInst.from {I₀ : List (Sym × Inst)} {d : Sym} {σ : Inst} (h : G.InInst I₀ d σ) :
    ∃ e, e ∈ I₀ ∧ G.From e.1 e.2 d σ := by
  induction h with
  | init he => exact ⟨_, he, .refl _ _⟩
  | use _ hu ih =>
    obtain ⟨e, he, hf⟩ := ih
    exact ⟨e, he, hf.snoc hu⟩

/-! ### The count of reachable declarations -/

open Classical in
/-- The number of declarations reachable from `d`. -/
noncomputable def reachCount (G : DepGraph) (d : Sym) : Nat :=
  (G.decls.filter (fun x => decide (G.Reach d x))).length

theorem length_filter_mono {α : Type} {p q : α → Bool} :
    ∀ {l : List α}, (∀ x, x ∈ l → p x = true → q x = true) → (l.filter p).length ≤ (l.filter q).length
  | [], _ => Nat.le_refl _
  | x :: l, h => by
    have ih := length_filter_mono (l := l) (fun y hy => h y (List.mem_cons_of_mem _ hy))
    by_cases hp : p x = true
    · have hq := h x List.mem_cons_self hp
      simp only [List.filter_cons, hp, hq, ↓reduceIte, List.length_cons]
      omega
    · by_cases hq : q x = true
      · simp only [List.filter_cons, hp, hq, ↓reduceIte, List.length_cons, Bool.false_eq_true]
        omega
      · simp only [List.filter_cons, hp, hq, ↓reduceIte, Bool.false_eq_true]
        exact ih

theorem length_filter_lt {α : Type} {p q : α → Bool} :
    ∀ {l : List α}, (∀ x, x ∈ l → p x = true → q x = true) → ∀ a, a ∈ l → q a = true → p a = false →
      (l.filter p).length < (l.filter q).length
  | [], _, _, ha, _, _ => absurd ha List.not_mem_nil
  | x :: l, h, a, ha, hq, hp => by
    have hmono := length_filter_mono (l := l) (fun y hy => h y (List.mem_cons_of_mem _ hy))
    rcases List.mem_cons.1 ha with rfl | ha'
    · simp only [List.filter_cons, hp, hq, ↓reduceIte, List.length_cons, Bool.false_eq_true]
      omega
    · have ih := length_filter_lt (l := l) (fun y hy => h y (List.mem_cons_of_mem _ hy)) a ha' hq hp
      by_cases hpx : p x = true
      · have hqx := h x List.mem_cons_self hpx
        simp only [List.filter_cons, hpx, hqx, ↓reduceIte, List.length_cons]
        omega
      · by_cases hqx : q x = true
        · simp only [List.filter_cons, hpx, hqx, ↓reduceIte, List.length_cons, Bool.false_eq_true]
          omega
        · simp only [List.filter_cons, hpx, hqx, ↓reduceIte, Bool.false_eq_true]
          exact ih

open Classical in
/-- A use does not increase the count. -/
theorem reachCount_le {d d' : Sym} (h : G.Reach d d') : G.reachCount d' ≤ G.reachCount d := by
  unfold reachCount
  exact length_filter_mono fun x _ hx => by
    simp only [decide_eq_true_eq] at hx ⊢
    exact h.trans hx

open Classical in
/-- Leaving the group decreases the count. -/
theorem reachCount_lt {d d' : Sym} (hd : d ∈ G.decls) (h : G.Reach d d') (hn : ¬ G.Reach d' d) :
    G.reachCount d' < G.reachCount d := by
  unfold reachCount
  refine length_filter_lt (fun x _ hx => ?_) d hd ?_ ?_
  · simp only [decide_eq_true_eq] at hx ⊢
    exact h.trans hx
  · simp only [decide_eq_true_eq]; exact .refl d
  · simp only [decide_eq_false_iff_not]; exact hn

/-! ### Finitely many instances over finitely many types -/

/-- Every list of length `n` with members in `T`. -/
def allLists (T : List Ty) : Nat → List (List Ty)
  | 0 => [[]]
  | n + 1 => T.flatMap (fun x => (allLists T n).map (x :: ·))

theorem mem_allLists (T : List Ty) : ∀ (l : List Ty), (∀ x, x ∈ l → x ∈ T) → l ∈ allLists T l.length
  | [], _ => List.mem_singleton_self _
  | x :: l, h => by
    simp only [allLists, List.length_cons, List.mem_flatMap, List.mem_map]
    exact ⟨x, h x List.mem_cons_self, l,
      mem_allLists T l (fun y hy => h y (List.mem_cons_of_mem _ hy)), rfl⟩

/-- The instance substitution with the given values at the given parameters. -/
def instOf (ps : List TParam) (l : List Ty) : Inst :=
  fun π => ((ps.zip l).lookup π).getD (.param π)

theorem instOf_map (σ : Inst) : ∀ (ps : List TParam) (π : TParam), π ∈ ps →
    instOf ps (ps.map σ) π = σ π
  | [], _, h => absurd h List.not_mem_nil
  | p :: ps, π, h => by
    unfold instOf
    simp only [List.map_cons, List.zip_cons_cons, List.lookup_cons]
    by_cases hp : π = p
    · subst hp; simp
    · have hb : (π == p) = false := by simpa using hp
      rw [hb]
      have := instOf_map σ ps π (by rcases List.mem_cons.1 h with e | m; exact absurd e hp; exact m)
      exact this

/-- One finite list covering the lists of every item of a list, each of which
has one. -/
theorem cover_union {β : Type} {α : Type} (P : β → List α → Prop)
    (mono : ∀ b L L', (∀ x, x ∈ L → x ∈ L') → P b L → P b L') :
    ∀ items : List β, (∀ b, b ∈ items → ∃ L, P b L) → ∃ L, ∀ b, b ∈ items → P b L
  | [], _ => ⟨[], fun _ h => absurd h List.not_mem_nil⟩
  | b :: items, h => by
    obtain ⟨L₁, h₁⟩ := h b List.mem_cons_self
    obtain ⟨L₂, h₂⟩ := cover_union P mono items (fun b' hb' => h b' (List.mem_cons_of_mem _ hb'))
    refine ⟨L₁ ++ L₂, fun b' hb' => ?_⟩
    rcases List.mem_cons.1 hb' with rfl | hb'
    · exact mono _ _ _ (fun x hx => List.mem_append_left _ hx) h₁
    · exact mono _ _ _ (fun x hx => List.mem_append_right _ hx) (h₂ b' hb')

theorem reachCount_pos {d : Sym} (hd : d ∈ G.decls) : 0 < G.reachCount d := by
  classical
  unfold reachCount
  exact List.length_pos_of_mem (List.mem_filter.2 ⟨hd, by simp only [decide_eq_true_eq]; exact .refl d⟩)

/-- Every pair of a declaration and a list of values from `T` for its parameters. -/
def groupPairs (G : DepGraph) (T : List Ty) : List (Sym × List Ty) :=
  G.decls.flatMap (fun d'' => (allLists T (G.params d'').length).map (fun l => (d'', l)))

theorem mem_groupPairs {T : List Ty} {d₁ : Sym} (hd : d₁ ∈ G.decls) {σ : Inst}
    (hT : ∀ π, π ∈ G.params d₁ → σ π ∈ T) : (d₁, (G.params d₁).map σ) ∈ G.groupPairs T := by
  unfold groupPairs
  rw [List.mem_flatMap]
  refine ⟨d₁, hd, List.mem_map.2 ⟨(G.params d₁).map σ, ?_, rfl⟩⟩
  have := mem_allLists T ((G.params d₁).map σ) (fun x hx => by
    obtain ⟨π, hπ, rfl⟩ := List.mem_map.1 hx
    exact hT π hπ)
  rwa [List.length_map] at this

/-- The uses, with the declaration that makes each. -/
def edges (G : DepGraph) : List (Sym × (Sym × Inst)) :=
  G.decls.flatMap (fun d'' => (G.uses d'').map (fun u => (d'', u)))

theorem mem_edges {d₁ : Sym} (hd : d₁ ∈ G.decls) {u : Sym × Inst} (hu : u ∈ G.uses d₁) :
    (d₁, u) ∈ G.edges := by
  unfold edges
  rw [List.mem_flatMap]
  exact ⟨d₁, hd, List.mem_map.2 ⟨u, hu, rfl⟩⟩

theorem of_mem_edges {e : Sym × (Sym × Inst)} (he : e ∈ G.edges) :
    e.1 ∈ G.decls ∧ e.2 ∈ G.uses e.1 := by
  unfold edges at he
  obtain ⟨d₁, hd, hm⟩ := List.mem_flatMap.1 he
  obtain ⟨u, hu, rfl⟩ := List.mem_map.1 hm
  exact ⟨hd, hu⟩

/-- The types that the instance of a use of `d''` can give a parameter, when the
instance of `d''` takes its values in `T`. -/
def exitTypes (G : DepGraph) (T : List Ty) (d'' : Sym) (u : Sym × Inst) : List Ty :=
  (G.params u.1).flatMap
    (fun π => (allLists T (G.params d'').length).map (fun l => (u.2 π).isubst (instOf (G.params d'') l)))

theorem mem_exitTypes (hwf : G.WF) {T : List Ty} {d₁ d₂ : Sym} {σu σ₁ : Inst}
    (hu : (d₂, σu) ∈ G.uses d₁) (hT : ∀ π, π ∈ G.params d₁ → σ₁ π ∈ T) {π : TParam}
    (hπ : π ∈ G.params d₂) : (σu.comp σ₁) π ∈ G.exitTypes T d₁ (d₂, σu) := by
  unfold exitTypes
  rw [List.mem_flatMap]
  refine ⟨π, hπ, List.mem_map.2 ⟨(G.params d₁).map σ₁, ?_, ?_⟩⟩
  · have := mem_allLists T ((G.params d₁).map σ₁) (fun x hx => by
      obtain ⟨π', hπ', rfl⟩ := List.mem_map.1 hx
      exact hT π' hπ')
    rwa [List.length_map] at this
  · show (σu π).isubst (instOf (G.params d₁) ((G.params d₁).map σ₁)) = (σu π).isubst σ₁
    exact Ty.isubst_congr _ (fun π' hπ' => instOf_map σ₁ _ π' (hwf.over d₁ d₂ σu hu π hπ π' hπ'))

/-- The statement of the induction: from a declaration of count at most `n`,
the pairs reached from any instance whose values on its parameters lie in `T`
are among finitely many. -/
def FinFrom (G : DepGraph) (n : Nat) : Prop :=
  ∀ d, d ∈ G.decls → G.reachCount d ≤ n → ∀ T : List Ty, ∃ L : List (Sym × List Ty),
    ∀ σ, (∀ π, π ∈ G.params d → σ π ∈ T) →
      ∀ d' σ', G.From d σ d' σ' → (d', (G.params d').map σ') ∈ L

/-- Inside the group of `d`, values stay in `T`; a use that leaves the group is
covered by `LX`. -/
theorem from_group (hwf : G.WF) {d : Sym} {T : List Ty} {LX : List (Sym × List Ty)}
    (hLX : ∀ e, e ∈ G.edges → G.SameGroup d e.1 → ¬ G.SameGroup d e.2.1 →
      ∀ σ, (∀ π, π ∈ G.params e.2.1 → σ π ∈ G.exitTypes T e.1 e.2) →
        ∀ d' σ', G.From e.2.1 σ d' σ' → (d', (G.params d').map σ') ∈ LX) :
    ∀ {d₁ σ₁ d' σ'}, G.From d₁ σ₁ d' σ' → d₁ ∈ G.decls → G.SameGroup d d₁ →
      (∀ π, π ∈ G.params d₁ → σ₁ π ∈ T) → (d', (G.params d').map σ') ∈ G.groupPairs T ++ LX := by
  intro d₁ σ₁ d' σ' hf
  induction hf with
  | refl d₁ σ₁ =>
    intro hd₁ _ hT
    exact List.mem_append_left _ (mem_groupPairs hd₁ hT)
  | step hu hf ih' =>
    rename_i d₁ σ₁ d₂ σu d' σ'
    intro hd₁ hg₁ hT
    have hd₂ : d₂ ∈ G.decls := hwf.closed d₁ hd₁ (d₂, σu) hu
    by_cases hg₂ : G.SameGroup d d₂
    · refine ih' hd₂ hg₂ (fun π hπ => ?_)
      have hsg : G.SameGroup d₁ d₂ := ⟨hg₁.2.trans hg₂.1, hg₂.2.trans hg₁.1⟩
      obtain ⟨π', hπ', he⟩ := hwf.group d₁ d₂ σu hu hsg π hπ
      show (σu π).isubst σ₁ ∈ T
      rw [he]
      exact hT π' hπ'
    · exact List.mem_append_right _ (hLX (d₁, (d₂, σu)) (mem_edges hd₁ hu) hg₁ hg₂ (σu.comp σ₁)
        (fun π hπ => mem_exitTypes hwf hu hT hπ) d' σ' hf)

theorem from_finite (hwf : G.WF) : ∀ n, G.FinFrom n := by
  intro n
  induction n with
  | zero =>
    intro d hd hc
    have := reachCount_pos (G := G) hd
    omega
  | succ n ih =>
    intro d hd hc T
    have hex : ∃ L : List (Sym × List Ty), ∀ e, e ∈ G.edges → G.SameGroup d e.1 →
        ¬ G.SameGroup d e.2.1 → ∀ σ, (∀ π, π ∈ G.params e.2.1 → σ π ∈ G.exitTypes T e.1 e.2) →
          ∀ d' σ', G.From e.2.1 σ d' σ' → (d', (G.params d').map σ') ∈ L := by
      have hc := cover_union (fun (e : Sym × (Sym × Inst)) (L : List (Sym × List Ty)) =>
          G.SameGroup d e.1 → ¬ G.SameGroup d e.2.1 →
            ∀ σ, (∀ π, π ∈ G.params e.2.1 → σ π ∈ G.exitTypes T e.1 e.2) →
              ∀ d' σ', G.From e.2.1 σ d' σ' → (d', (G.params d').map σ') ∈ L)
        (fun _ _ _ hLL' hP hg hng σ hσ d' σ' hf => hLL' _ (hP hg hng σ hσ d' σ' hf))
        G.edges (fun e he => by
          by_cases hcase : G.SameGroup d e.1 ∧ ¬ G.SameGroup d e.2.1
          · obtain ⟨hg, hng⟩ := hcase
            obtain ⟨he₁, he₂⟩ := of_mem_edges he
            have hreach : G.Reach d e.2.1 := hg.1.trans (Reach.single he₂)
            have hnr : ¬ G.Reach e.2.1 d := fun h => hng ⟨hreach, h⟩
            have hlt := reachCount_lt hd hreach hnr
            obtain ⟨L, hL⟩ := ih e.2.1 (hwf.closed _ he₁ _ he₂) (by omega) (G.exitTypes T e.1 e.2)
            exact ⟨L, fun _ _ σ hσ d' σ' hf => hL σ hσ d' σ' hf⟩
          · exact ⟨[], fun hg hng => absurd ⟨hg, hng⟩ hcase⟩)
      obtain ⟨L, hL⟩ := hc
      exact ⟨L, fun e he => hL e he⟩
    obtain ⟨LX, hLX⟩ := hex
    exact ⟨G.groupPairs T ++ LX, fun σ hσ d' σ' hf =>
      from_group hwf hLX hf hd ⟨.refl d, .refl d⟩ hσ⟩

/-- **Lemma 10(c), finitely many instances.** Under the rule of §1.9 on
recursive groups, the least set `Inst` of pairs that contains the finitely many
pairs `I₀` and is closed under uses is finite: one list holds every pair, each
instance given by its values on the parameters of its declaration. -/
theorem lemma10_c (hwf : G.WF) (I₀ : List (Sym × Inst)) (h₀ : ∀ e, e ∈ I₀ → e.1 ∈ G.decls) :
    ∃ L : List (Sym × List Ty), ∀ d σ, G.InInst I₀ d σ → (d, (G.params d).map σ) ∈ L := by
  have hc := cover_union (fun (e : Sym × Inst) (L : List (Sym × List Ty)) =>
      ∀ d' σ', G.From e.1 e.2 d' σ' → (d', (G.params d').map σ') ∈ L)
    (fun _ _ _ hLL' hP d' σ' hf => hLL' _ (hP d' σ' hf)) I₀ (fun e he => by
      obtain ⟨L, hL⟩ := from_finite hwf (G.reachCount e.1) e.1 (h₀ e he) (Nat.le_refl _)
        ((G.params e.1).map e.2)
      exact ⟨L, fun d' σ' hf => hL e.2 (fun π hπ => List.mem_map_of_mem hπ) d' σ' hf⟩)
  obtain ⟨L, hL⟩ := hc
  refine ⟨L, fun d σ h => ?_⟩
  obtain ⟨e, he, hf⟩ := h.from
  exact hL e he d σ hf


end DepGraph

/-! ### R28 -/

mutual
/-- The occurrences of `int` in a type. -/
def Ty.ints : Ty → Nat
  | .base .int => 1
  | .base _ => 0
  | .param _ => 0
  | .data _ args => Ty.intsL args
  | .ch τ => τ.ints
  | .fut τ => τ.ints
  | .set τ => τ.ints
  | .snd τ => τ.ints
  | .rcv τ => τ.ints
  | .msg τ σs => τ.ints + Ty.intsL σs
def Ty.intsL : List Ty → Nat
  | [] => 0
  | τ :: τs => τ.ints + Ty.intsL τs
end

/-- The type argument of the `(i+1)`-th declaration of R28: `int`, then
`pair(τ, τ)`. -/
def r28Ty : Nat → Ty
  | 0 => .base .int
  | i + 1 => .data "pair" [r28Ty i, r28Ty i]

/-- R28: the type argument of `dᵢ₊₁` has `2^i` occurrences of `int`. -/
theorem r28_ints : ∀ i, (r28Ty i).ints = 2 ^ i
  | 0 => rfl
  | i + 1 => by
    simp only [r28Ty, Ty.ints, Ty.intsL, r28_ints i, Nat.pow_succ]
    omega

/-- The parameter `α` of every declaration of R28. -/
def r28α : TParam := ⟨0, false⟩

/-- The instance of each use in R28: `α ↦ pair(α, α)`. -/
def r28Pair : Inst := fun π => if π = r28α then .data "pair" [.param r28α, .param r28α] else .param π

/-- R28 with `k = 4`: `pred dᵢ : +α` with `dᵢ(x) :- dᵢ₊₁(pair(x, x)) . 0` for `i < 4`
and `d₄(x) :- 0`. -/
def r28Graph : DepGraph where
  decls := ["d1", "d2", "d3", "d4"]
  params := fun _ => [r28α]
  uses := fun d => match d with
    | "d1" => [("d2", r28Pair)]
    | "d2" => [("d3", r28Pair)]
    | "d3" => [("d4", r28Pair)]
    | _ => []

/-- The position of a declaration in the chain. -/
def r28Rank (d : Sym) : Nat :=
  match d with
  | "d1" => 1
  | "d2" => 2
  | "d3" => 3
  | "d4" => 4
  | _ => 0

theorem r28Rank_le (d : Sym) : r28Rank d ≤ 4 := by
  unfold r28Rank
  split <;> decide

theorem r28_use {d d' : Sym} {σ' : Inst} (h : (d', σ') ∈ r28Graph.uses d) :
    r28Rank d < r28Rank d' ∧ σ' = r28Pair ∧ r28Rank d' = r28Rank d + 1 ∧ r28Rank d' ≤ 4 := by
  simp only [r28Graph] at h
  split at h <;> simp only [List.mem_singleton, Prod.mk.injEq, List.not_mem_nil] at h <;>
    obtain ⟨rfl, rfl⟩ := h <;> exact ⟨by decide, rfl, by decide, by decide⟩

theorem r28_reach {d d' : Sym} (h : r28Graph.Reach d d') : r28Rank d ≤ r28Rank d' := by
  induction h with
  | refl => exact Nat.le_refl _
  | step hu _ ih => exact Nat.le_trans (Nat.le_of_lt (r28_use hu).1) ih

/-- R28 satisfies the conditions of §1.9: each declaration is a group of its own. -/
theorem r28_wf : r28Graph.WF where
  closed := by
    intro d _ u hu
    simp only [r28Graph] at hu ⊢
    split at hu <;> simp only [List.mem_singleton, List.not_mem_nil] at hu <;> subst hu <;> decide
  over := by
    intro d d' σ' hu π hπ π' hπ'
    obtain ⟨-, rfl, -, -⟩ := r28_use hu
    simp only [r28Graph, List.mem_singleton] at hπ ⊢
    subst hπ
    simpa [r28Pair, Ty.params, Ty.paramsL] using hπ'
  group := by
    intro d d' σ' hu hg
    have := (r28_use hu).1
    have := r28_reach hg.2
    omega

/-- R28: from `d₁(0)`, at `α ↦ int`, `Inst` holds one pair per declaration, the
`(i+1)`-th at `α ↦ r28Ty i`. -/
theorem r28_inst {d : Sym} {σ : Inst}
    (h : r28Graph.InInst [("d1", fun _ => .base .int)] d σ) :
    ∃ i, i < 4 ∧ r28Rank d = i + 1 ∧ σ r28α = r28Ty i := by
  induction h with
  | init he =>
    simp only [List.mem_singleton, Prod.mk.injEq] at he
    obtain ⟨rfl, rfl⟩ := he
    exact ⟨0, by decide, rfl, rfl⟩
  | use _ hu ih =>
    obtain ⟨i, hi, hr, hσ⟩ := ih
    obtain ⟨hlt, rfl, hr', hle⟩ := r28_use hu
    refine ⟨i + 1, by omega, by omega, ?_⟩
    simp [Inst.comp, r28Pair, Ty.isubst, hσ, r28Ty]

/-- R28: and each of the four pairs is in `Inst`. -/
theorem r28_inst_all : ∀ i, i < 4 → ∃ d σ, r28Graph.InInst [("d1", fun _ => .base .int)] d σ ∧
    r28Rank d = i + 1 ∧ σ r28α = r28Ty i := by
  intro i hi
  have h₀ : r28Graph.InInst [("d1", fun _ => .base .int)] "d1" (fun _ => .base .int) :=
    .init List.mem_cons_self
  have h₁ := DepGraph.InInst.use (G := r28Graph) h₀ (d' := "d2") (σ' := r28Pair) (by simp [r28Graph])
  have h₂ := DepGraph.InInst.use (G := r28Graph) h₁ (d' := "d3") (σ' := r28Pair) (by simp [r28Graph])
  have h₃ := DepGraph.InInst.use (G := r28Graph) h₂ (d' := "d4") (σ' := r28Pair) (by simp [r28Graph])
  match i, hi with
  | 0, _ => exact ⟨_, _, h₀, rfl, rfl⟩
  | 1, _ => exact ⟨_, _, h₁, rfl, by simp [Inst.comp, r28Pair, Ty.isubst, r28Ty]⟩
  | 2, _ => exact ⟨_, _, h₂, rfl, by simp [Inst.comp, r28Pair, Ty.isubst, r28Ty]⟩
  | 3, _ => exact ⟨_, _, h₃, rfl, by simp [Inst.comp, r28Pair, Ty.isubst, r28Ty]⟩


end StreamLog
