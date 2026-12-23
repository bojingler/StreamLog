/-
StreamLog v0.13.8, §4.3: the hypotheses of Theorem 4(b) and (c) hold together; R41 and R42 with
all of them.

The program `Pw` is that of `RegressionT4v13`, with exactly the variants of §1.7 and with the
outcomes of its own traversals. It satisfies `Bulk13` for `nos` (no clause, a finite search)
and for `loop` (`loop(x) :- loop(x) . 0`, a divergent one).

* `Lone.part_b` and `part_c` are instances of the two parts, each in a well-typed state.
* `r41_b`, `r41_c`: the state of R41 is not well-typed, because an abandoned channel has a
  message. Every other condition of `Δ ⊢ S` and every other hypothesis of Theorem 4 holds, and
  `Tr(S_all) = Tr(S_tab)`, respectively `Tr(S_all) ⊆ Tr(S_tab)`, fails.
* `r42`: in the group of R42 the program halts although the search diverges, with every
  hypothesis of Theorem 4(c).
-/
import StreamLog.Theorem4v13Inst
import StreamLog.RegressionT4v13

namespace StreamLog

namespace RT4

open Fx

/-- The clauses as written. -/
def clsT : Sym → List (List Var × Goal) := fun p =>
  if p = "loop" then [([0], .call (.user (.plain "loop")) [.var 0] .nil)] else []

/-- `Pt` with exactly the variants of §1.7. -/
def Pv : Program := { Pt with predVariants := clauseVariants Dt clsT }

/-- Every predicate is at level 0. -/
def lev : Sym → Nat := fun _ => 0

/-- The program: `Pv` with the outcomes of its traversals. -/
noncomputable def Pw : Program := Pv.leveled lev

theorem clsT_mem {p : Sym} {c : List Var × Goal} (h : c ∈ clsT p) :
    p = "loop" ∧ c = ([0], .call (.user (.plain "loop")) [.var 0] .nil) := by
  unfold clsT at h
  split at h
  · rename_i e; exact ⟨e, List.mem_singleton.mp h⟩
  · exact absurd h List.not_mem_nil

theorem predSig_some {p : Sym} {sig : List (IO × Ty)} (h : Dt.predSig p = some sig) :
    (p = "nos" ∨ p = "loop") ∧ sig = [(.out, int)] := by
  have h' : (if p = "nos" ∨ p = "loop" then some [(IO.out, int)] else none) = some sig := h
  split at h'
  · rename_i e; exact ⟨e, (Option.some.inj h').symm⟩
  · cases h'

theorem hasSig_eq {q : Ref} {sig : List (IO × Ty)} (h : HasPredSig Dt (.user q) sig) :
    sig = [(.out, int)] := by
  obtain ⟨sig₀, h₀, _, rfl⟩ := h
  rw [(predSig_some h₀).2]
  rfl

theorem pv_okC : Pv.OkC clsT where
  extCh := fun c σ h => by cases h
  extFin := ⟨[], fun c h => absurd rfl h⟩
  dataWF := by
    intro g τs δ πs hg _ τ hτ π hπ
    have h' : (if g = "std::done" then some (([] : List Ty), "std::outcome")
      else if g = "std::failed" then some ([.data "std::error" []], "std::outcome")
      else if g = "std::poisoned" then some ([.data "std::error" []], "std::error")
      else if g = "std::fail" ∨ g = "std::closed" ∨ g = "std::dropped" ∨ g = "std::aborted" then
        some ([], "std::error")
      else none) = some (τs, δ) := hg
    have hτs : τs = [] ∨ τs = [.data "std::error" []] := by
      split at h'
      · cases h'; exact Or.inl rfl
      · split at h'
        · cases h'; exact Or.inr rfl
        · split at h'
          · cases h'; exact Or.inr rfl
          · split at h'
            · cases h'; exact Or.inl rfl
            · cases h'
    rcases hτs with rfl | rfl
    · exact absurd hτ List.not_mem_nil
    · cases List.mem_singleton.mp hτ
      simp [Ty.params, Ty.paramsL] at hπ
  extClosed := fun c τ h => by cases h
  clauses :=
    ⟨fun p sig₀ hp c hc => by
      obtain ⟨rfl, rfl⟩ := clsT_mem hc
      obtain ⟨_, rfl⟩ := predSig_some hp
      refine ⟨rfl, List.nodup_cons.mpr ⟨List.not_mem_nil, List.nodup_nil⟩, ?_⟩
      have hy : qparamCtx [(.out, int)] [0] 0 = some (int, .u) := by simp [qparamCtx, Ctx.ext]
      refine .call (isQuery (Or.inr rfl) hy) (.nil fun z hz => ?_)
      have hz' : z = 0 := by
        rcases hz with hz | hz
        · exact hz
        · exact hz.elim
      subst hz'
      simp [Ctx.isG, Ctx.mark, hy],
    fun q ys B h => by cases h⟩
  variants := ⟨clauseVariants_of (P := Pv) (cls := clsT) (fun _ _ => Iff.rfl), fun _ _ _ h => h.elim⟩
  bulkTyped := fun _ _ _ _ h => h.elim
  builtins := fun _ _ h => by cases h
  aggTyped := by
    intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h
    cases h

theorem strat : Stratified clsT lev := by
  intro q c hc
  obtain ⟨rfl, rfl⟩ := clsT_mem hc
  exact ⟨Nat.le_refl _, trivial⟩

/-- No atom has a derivation: `nos` has no clause, `loop` only itself. -/
theorem no_derives {M : Interp} {W : Ty → Term → Prop} {σ : Subst} {G : Goal}
    (h : Derives (Pv.withModel M) clsT W σ G) :
    ∀ q ū G', G ≠ .call (.user q) ū G' := by
  induction h with
  | call σ' hc _ _ _ _ ihb _ =>
    obtain ⟨_, rfl⟩ := clsT_mem hc
    exact absurd rfl (ihb _ _ _)
  | _ => intro _ _ _ e; cases e

theorem bulk {n : Sym} (hn : n = "nos" ∨ n = "loop") : Bulk13 Pw clsT lev (.plain n) :=
  Bulk13.leveled pv_okC (fun _ _ => Iff.rfl) (fun _ _ h => h.elim) pt_outcomes
    (fun _ _ _ _ => rfl) (fun _ _ _ _ _ _ _ _ h => by cases h) strat hn
    (fun sig hs e he hm => by
      rw [hasSig_eq hs] at he
      cases List.mem_singleton.mp he
      cases hm)
    (fun _ _ _ _ => ⟨fun h => h.elim, fun h => (no_derives h _ _ _ rfl).elim⟩)

/-! ### The two trees -/

theorem pw_nos_finite : FiniteAt Pw (rootBranch (.user (.plain "nos")) [.var x]) [] := by
  refine ⟨[[]], fun τ h => ?_⟩
  obtain ⟨b, hb⟩ := h
  have h : ∀ π b, Node Pw (rootBranch (.user (.plain "nos")) [.var x]) π b →
      π = [] ∧ b = rootBranch (.user (.plain "nos")) [.var x] := by
    intro π b hb
    induction hb with
    | root => exact ⟨rfl, rfl⟩
    | child _ hc ih =>
      exfalso
      obtain ⟨_, rfl⟩ := ih
      obtain ⟨Ξ', hs, hi⟩ := hc
      cases hs with
      | @call _ _ _ _ _ cs hv _ =>
        have hl : VariantList (Ref.plain "nos").inst cs [] := hv.2.2
        cases cs with
        | nil => simp at hi
        | cons _ _ => exact hl.elim
  rw [(h _ _ hb).1]
  exact List.mem_singleton_self _

/-- Every node of the tree of `loop(x)` has the root as a child. -/
theorem loop_infinite : ¬ FiniteAt Pw (rootBranch (.user (.plain "loop")) [.var x]) [] := by
  have hstep : Child Pw (rootBranch (.user (.plain "loop")) [.var x]) 0
      (rootBranch (.user (.plain "loop")) [.var x]) := by
    refine ⟨_, .call (cs := [([1], .call (.user (.plain "loop")) [.var 1] .nil)])
      ⟨⟨[(.out, int)], rfl⟩, ?_,
        ⟨Ren.swap 0 1, rfl⟩, trivial⟩ ?_, rfl⟩
    · intro π hπ hn
      cases hn with
      | param h' => rw [hπ] at h'; cases h'
    · intro c hc z hz
      cases List.mem_singleton.mp hc
      have hz' : z = 1 := by simpa [Goal.vars, Term.varsL, Term.vars] using hz
      subst hz'
      decide
  have hnode : ∀ k : Nat, IsNode Pw (rootBranch (.user (.plain "loop")) [.var x])
      (List.replicate k 0) := by
    intro k
    refine ⟨rootBranch (.user (.plain "loop")) [.var x], ?_⟩
    induction k with
    | zero => exact .root
    | succ k ih => rw [List.replicate_succ']; exact .child ih hstep
  rintro ⟨L, hL⟩
  have hlen : ∀ (L : List (List Nat)) τ, τ ∈ L → τ.length ≤ (L.map List.length).sum := by
    intro L
    induction L with
    | nil => intro _ h; exact absurd h List.not_mem_nil
    | cons a L ih =>
      intro τ h
      simp only [List.map_cons, List.sum_cons]
      rcases List.mem_cons.mp h with rfl | h
      · omega
      · have := ih τ h; omega
  have h := hlen L _ (hL (List.replicate ((L.map List.length).sum + 1) 0) (hnode _))
  simp at h
  omega

/-! ### Part (b): a single task that searches `nos` -/

namespace Lone

/-- No channels, no promises, no groups, no other task. -/
def S₀ : State13 := ⟨fun _ => none, fun _ => none, fun _ => none, fun _ => none, fun _ => none⟩
/-- The designated task is `({1} = kd all(x : nos(x))) . 0`. -/
def S (kd : AllKind) : State13 := S₀.des 0 kd (.setv [lit 1]) (.var x) (.plain "nos") [.var x] .nil

theorem T_some {kd : AllKind} {i : Ident} {t : Task} (h : (S kd).T i = some t) : i = 0 ∧
    t = ⟨.act (.all kd (.setv [lit 1]) (.var x) (.user (.plain "nos")) [.var x]) .nil, .run⟩ := by
  by_cases hi : i = 0
  · subst hi
    exact ⟨rfl, (Option.some.inj ((put_T_same (S := S₀)).symm.trans h)).symm⟩
  · cases (put_T_other (S := S₀) hi).symm.trans h

theorem wt {kd : AllKind} : WTW13 Pw NCtx.empty (S kd) (fun _ => PCtx.empty) where
  finΦ := ⟨[], fun _ h => absurd rfl h⟩
  finM := ⟨[], fun _ h => absurd rfl h⟩
  finT := ⟨[0], fun i h => by
    cases hi : (S kd).T i with
    | none => exact absurd hi h
    | some t => rw [(T_some hi).1]; exact List.mem_singleton_self _⟩
  finG := ⟨[], fun _ h => absurd rfl h⟩
  dom := by
    intro k
    constructor
    · intro h; exact absurd rfl h
    · rintro (h | h | ⟨_, _, hc, _⟩ | h)
      · exact absurd rfl h
      · exact absurd rfl h
      · cases hc
      · exact absurd rfl h
  disj := fun _ _ => rfl
  agree := fun _ _ h => by cases h
  store := fun _ _ h => by cases h
  mbox := fun _ _ h => by cases h
  grpTop := fun _ _ h => by cases h
  grpMember := fun _ _ h => by cases h
  grpCap := fun _ _ h => by cases h
  grpOfTask := fun _ _ _ _ h => by cases h
  grpMarked := fun _ _ _ _ _ h => by cases h
  tasks := fun i t ht => by
    obtain ⟨rfl, rfl⟩ := T_some ht
    refine ⟨⟨R41.Γ, R41.Γ_allU, R41.desig_typed (Or.inl rfl) (fun v hv => ?_) (fun _ => rfl)⟩,
      trivial, (fun _ _ e => by cases e)⟩
    cases List.mem_singleton.mp hv
    exact .const .int
  empty := fun _ _ _ => rfl
  pvar := fun _ _ => rfl
  taskOwn := fun _ _ _ h => by cases h
  msgOwn := fun _ ⟨_, _, _, hc, _⟩ => by cases hc
  grpOwn := fun _ ⟨_, _, h, _⟩ => by cases h
  owned := fun _ h => by cases h
  tt := fun _ _ _ _ h => absurd rfl h
  tm := fun _ _ h => absurd rfl h
  tg := fun _ _ h => absurd rfl h
  mg := fun _ ⟨_, _, _, h, _⟩ => by cases h
  mm := fun _ _ _ _ _ _ _ _ _ h => by cases h
  gg := fun _ _ _ _ h => by cases h
  drained := fun _ _ h => by cases h

/-- Theorem 4(b) applies: the three states of `nos` are weakly bisimilar. -/
theorem part_b {k : AllKind} (hk : k ≠ .dfs) :
    WBisimilar (CStep Pw) (CStep Pw) (some (S .dfs)) (some (S k)) :=
  (theorem4_b_13 (k₀ := .dfs) (bulk (Or.inl rfl)) hk ⟨_, wt⟩ pw_nos_finite).1

end Lone

/-! ### Part (c): the state of R42 -/

/-- The typing of a state without a running search for `Pt` is one for `Pw`, which has the same
declarations. -/
theorem _root_.StreamLog.WTW13U.pw {Δ : NCtx} {S : State13} {Pis : Ident → PCtx}
    (h : WTW13U Pt Δ S Pis)
    (hs : ∀ {i : Ident} {t : Task}, S.T i = some t → ∀ Ξ A, t.st ≠ .srch Ξ A) :
    WTW13U Pw Δ S Pis where
  finΦ := h.finΦ
  finM := h.finM
  finT := h.finT
  finG := h.finG
  dom := h.dom
  disj := h.disj
  agree := h.agree
  store := h.store
  mbox := h.mbox
  grpTop := h.grpTop
  grpCap := h.grpCap
  grpOfTask := h.grpOfTask
  grpMarked := h.grpMarked
  tasks := fun i t ht => ⟨(h.tasks i t ht).proc, (h.tasks i t ht).coh, fun Ξ A e =>
    absurd e (hs ht Ξ A)⟩
  empty := h.empty
  pvar := h.pvar
  taskOwn := h.taskOwn
  msgOwn := h.msgOwn
  grpOwn := h.grpOwn
  owned := h.owned
  tt := h.tt
  tm := h.tm
  tg := h.tg
  mg := h.mg
  mm := h.mm
  gg := h.gg

theorem r42_wt : WTW13 Pw R42.Δ R42.S (fun _ => PCtx.empty) :=
  have hr : ∀ {i : Ident} {t : Task}, R42.S.T i = some t → ∀ Ξ A, t.st ≠ .srch Ξ A := by
    intro _ _ ht _ _ e
    rcases R42.T_some ht with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> cases e
  ⟨R42.wt.toWTW13U.pw hr, R42.wt.toSettled⟩

/-- Theorem 4(c) applies to the group of R42: `S_all ≈ S_Ω`. -/
theorem part_c : WBisimilar (CStep Pw) (OStep Pw 0) (some R42.S) (.omega R42.S) :=
  (theorem4_c_13 (k₀ := .dfs) (bulk (Or.inr rfl)) (Δ := R42.Δ) ⟨_, r42_wt⟩ loop_infinite).1

/-- **R42** with every hypothesis of Theorem 4(c): the program satisfies `Bulk13`, the state is
well-typed, the search diverges, and `caught(fail) ✓` is a trace of `S_all` and of `S_Ω`. -/
theorem r42 : Bulk13 Pw clsT lev (.plain "loop") ∧ WT13 Pw R42.Δ R42.S ∧
    ¬ FiniteAt Pw (rootBranch (.user (.plain "loop")) [.var x]) [] ∧
    Tr (CStep Pw) (some R42.S) [.caught .fail, .ok] ∧
    Tr (OStep Pw 0) (.omega R42.S) [.caught .fail, .ok] :=
  ⟨bulk (Or.inr rfl), ⟨_, r42_wt⟩, loop_infinite, R42.halts, R42.omega_halts⟩

/-! ### R41: the condition on abandoned channels is needed -/

theorem no_ext (p : Sym) (ā : List Term) : ¬ Pw.bulkExt p ā := fun h => h.elim

theorem r41_wtU {kd : AllKind} {n : Sym} (h : n = "nos" ∨ n = "loop") :
    WTW13U Pw R41.Δ (R41.S kd n) (fun _ => PCtx.empty) :=
  (R41.wtU h).pw fun ht _ _ e => by
    rcases R41.T_some ht with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> cases e

/-- **R41** for Theorem 4(b). The state is not well-typed. Every other condition of `Δ ⊢ S` and
every other hypothesis holds: the program satisfies `Bulk13` and the search is finite. `S_all`
and `S_tab` (or `S_gpu`) have different traces. -/
theorem r41_b {k : AllKind} (hk : k ≠ .dfs) :
    (∀ Δ, ¬ WT13 Pw Δ (R41.S .dfs "nos")) ∧
      WTW13U Pw R41.Δ (R41.S .dfs "nos") (fun _ => PCtx.empty) ∧
      (∀ g ge, (R41.S .dfs "nos").G g = some ge → HasMember (R41.S .dfs "nos") g) ∧
      Bulk13 Pw clsT lev (.plain "nos") ∧
      FiniteAt Pw (rootBranch (.user (.plain "nos")) [.var x]) [] ∧
      ¬ TraceEq (CStep Pw) (CStep Pw) (some (R41.S .dfs "nos")) (some (R41.S k "nos")) :=
  ⟨R41.not_wt, r41_wtU (Or.inl rfl), R41.members, bulk (Or.inl rfl), pw_nos_finite,
    R41.not_traceEq no_ext hk⟩

/-- **R41** for Theorem 4(c), with the divergent `loop`: `Tr(S_all) ⊆ Tr(S_tab)` fails. -/
theorem r41_c {k : AllKind} (hk : k ≠ .dfs) :
    (∀ Δ, ¬ WT13 Pw Δ (R41.S .dfs "loop")) ∧
      WTW13U Pw R41.Δ (R41.S .dfs "loop") (fun _ => PCtx.empty) ∧
      (∀ g ge, (R41.S .dfs "loop").G g = some ge → HasMember (R41.S .dfs "loop") g) ∧
      Bulk13 Pw clsT lev (.plain "loop") ∧
      ¬ FiniteAt Pw (rootBranch (.user (.plain "loop")) [.var x]) [] ∧
      ¬ ∀ w, Tr (CStep Pw) (some (R41.S .dfs "loop")) w →
        Tr (CStep Pw) (some (R41.S k "loop")) w :=
  ⟨R41.not_wt, r41_wtU (Or.inr rfl), R41.members, bulk (Or.inr rfl), loop_infinite,
    R41.not_included no_ext hk⟩

end RT4

end StreamLog
