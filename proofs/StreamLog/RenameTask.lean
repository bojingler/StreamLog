/-
StreamLog v0.10.1, §3.1 and §4.1: the typing of a task is invariant under its
renaming, so Theorem 1 speaks about tasks identified up to renaming.

Each task has its own variables, and tasks are identified up to renaming of
their free variables and α-conversion of their binders (§3.1). The
development's states hold raw representatives (`Dynamic.lean`); this module
shows that the choice of representative does not matter for `Δ ⊢ S`.

A task is renamed by a bijection `ρ` of the variables, applied to its process
and its status together (the branches and answers of a search included), and
a bijection `ν` of the names that leaves the names of the world alone, which
renames only the names bound in the process (`Task.ren`). The status keeps
its names: they are free, hence in the world.

The search invariant is kept because the reference traversal is equivariant
under renaming of variables (`SStep.ren`, `DStep.ren`, `Trav.ren`): a step of
a renamed stack is the renamed step. This uses that mgus are equivariant
(`IsMgu.ren`), and two facts of the specification that the program as a
parameter does not record by itself: a renaming of a list of clause variants
is a list of clause variants (`Program.VariantsRen`), and the interpretation
of a built-in consists of tuples of values (`Program.InterpGround`, §1.8).

Results: `TaskTyped.ren`, `WT.ren_task` and `theorem1_ren`.
-/
import StreamLog.Rename

namespace StreamLog

/-! ### Substitutions and renaming of variables

From here on names are not renamed in terms (`Ren.id`): a search, an answer
and a unifier contain no name binder, and their free names are those of the
world. -/

/-- `θρ`: the substitution that sends `ρ x` to `(θ x)ρ`. -/
def Subst.ren (ρ : Ren) (θ : Subst) : Subst := fun y => (θ (ρ.g y)).map (Term.ren ρ Ren.id)

/-- The substitution `x ↦ σ(ρ x)`, through which `σ` acts on a renamed term. -/
def Subst.pull (ρ : Ren) (σ : Subst) : Subst := fun x => some (σ.app (ρ.f x))

section SubstRen

variable (ρ : Ren)

theorem Subst.app_ren (θ : Subst) (x : Var) :
    (θ.ren ρ).app (ρ.f x) = (θ.app x).ren ρ Ren.id := by
  simp only [Subst.app, Subst.ren, ρ.gf]
  cases θ x <;> rfl

mutual
theorem Term.subst_ren (θ : Subst) :
    ∀ t : Term, (t.subst θ).ren ρ Ren.id = (t.ren ρ Ren.id).subst (θ.ren ρ)
  | .var x => (Subst.app_ren ρ θ x).symm
  | .const _ => rfl
  | .con _ args => by
    simp only [Term.subst, Term.ren]
    rw [Term.substL_renL θ args]
  | .name _ => rfl
  | .setv vs => by
    simp only [Term.subst, Term.ren]
    rw [Term.substL_renL θ vs]
theorem Term.substL_renL (θ : Subst) :
    ∀ ts : List Term, Term.renL ρ Ren.id (Term.substL θ ts) =
      Term.substL (θ.ren ρ) (Term.renL ρ Ren.id ts)
  | [] => rfl
  | t :: ts => by
    simp only [Term.substL, Term.renL]
    rw [Term.subst_ren θ t, Term.substL_renL θ ts]
end

theorem Term.substL_map_ren (θ : Subst) (ts : List Term) :
    (Term.substL θ ts).map (Term.ren ρ Ren.id) =
      Term.substL (θ.ren ρ) (ts.map (Term.ren ρ Ren.id)) := by
  rw [← Term.renL_eq_map, ← Term.renL_eq_map]
  exact Term.substL_renL ρ θ ts

mutual
theorem Term.ren_subst_pull (σ : Subst) :
    ∀ t : Term, (t.ren ρ Ren.id).subst σ = t.subst (Subst.pull ρ σ)
  | .var _ => rfl
  | .const _ => rfl
  | .con _ args => by
    simp only [Term.subst, Term.ren]
    rw [Term.renL_substL_pull σ args]
  | .name _ => rfl
  | .setv vs => by
    simp only [Term.subst, Term.ren]
    rw [Term.renL_substL_pull σ vs]
theorem Term.renL_substL_pull (σ : Subst) :
    ∀ ts : List Term, Term.substL σ (Term.renL ρ Ren.id ts) = Term.substL (Subst.pull ρ σ) ts
  | [] => rfl
  | t :: ts => by
    simp only [Term.substL, Term.renL]
    rw [Term.ren_subst_pull σ t, Term.renL_substL_pull σ ts]
end

theorem Term.substL_map_ren_pull (σ : Subst) (ts : List Term) :
    Term.substL σ (ts.map (Term.ren ρ Ren.id)) = Term.substL (Subst.pull ρ σ) ts := by
  rw [← Term.renL_eq_map]
  exact Term.renL_substL_pull ρ σ ts

mutual
/-- A term without variables is not changed by a renaming of variables. -/
theorem Term.ren_ground : ∀ t : Term, t.vars = [] → t.ren ρ Ren.id = t
  | .var _, h => by simp [Term.vars] at h
  | .const _, _ => rfl
  | .con _ args, h => by
    simp only [Term.ren]
    rw [Term.renL_ground args h]
  | .name _, _ => rfl
  | .setv vs, h => by
    simp only [Term.ren]
    rw [Term.renL_ground vs h]
theorem Term.renL_ground : ∀ ts : List Term, Term.varsL ts = [] → Term.renL ρ Ren.id ts = ts
  | [], _ => rfl
  | t :: ts, h => by
    simp only [Term.varsL, List.append_eq_nil_iff] at h
    simp only [Term.renL]
    rw [Term.ren_ground t h.1, Term.renL_ground ts h.2]
end

theorem Term.map_ren_ground {ts : List Term} (h : Term.varsL ts = []) :
    ts.map (Term.ren ρ Ren.id) = ts := by
  rw [← Term.renL_eq_map]
  exact Term.renL_ground ρ ts h

theorem Subst.ren_erase (θ : Subst) (x : Var) :
    (θ.erase x).ren ρ = (θ.ren ρ).erase (ρ.f x) := by
  funext y
  by_cases h : y = ρ.f x
  · subst h
    simp [Subst.ren, Subst.erase, ρ.gf]
  · have h' : ρ.g y ≠ x := fun e => h (ρ.g_eq_iff.mp e)
    simp [Subst.ren, Subst.erase, h, h']

theorem Subst.ren_eraseL : ∀ (θ : Subst) (xs : List Var),
    (θ.eraseL xs).ren ρ = (θ.ren ρ).eraseL (xs.map ρ.f)
  | _, [] => rfl
  | θ, x :: xs => by
    show ((θ.erase x).eraseL xs).ren ρ = ((θ.ren ρ).erase (ρ.f x)).eraseL (xs.map ρ.f)
    rw [Subst.ren_eraseL (θ.erase x) xs, Subst.ren_erase]

theorem Subst.ren_upd (θ : Subst) (x : Var) (t : Term) :
    (θ.upd x t).ren ρ = (θ.ren ρ).upd (ρ.f x) (t.ren ρ Ren.id) := by
  funext y
  by_cases h : y = ρ.f x
  · subst h
    simp [Subst.ren, Subst.upd, ρ.gf]
  · have h' : ρ.g y ≠ x := fun e => h (ρ.g_eq_iff.mp e)
    simp [Subst.ren, Subst.upd, h, h']

theorem Subst.ren_empty : Subst.empty.ren ρ = Subst.empty := rfl

theorem Subst.ren_single (x : Var) (t : Term) :
    (Subst.single x t).ren ρ = Subst.single (ρ.f x) (t.ren ρ Ren.id) := by
  funext y
  by_cases h : y = ρ.f x
  · subst h
    simp [Subst.ren, Subst.single, ρ.gf]
  · have h' : ρ.g y ≠ x := fun e => h (ρ.g_eq_iff.mp e)
    simp [Subst.ren, Subst.single, h, h']

theorem Subst.zip_ren : ∀ (ys : List Var) (ū : List Term),
    (Subst.zip ys ū).ren ρ = Subst.zip (ys.map ρ.f) (ū.map (Term.ren ρ Ren.id))
  | [], _ => rfl
  | _ :: _, [] => rfl
  | y :: ys, u :: ū => by
    show ((Subst.zip ys ū).upd y u).ren ρ =
      (Subst.zip (ys.map ρ.f) (ū.map (Term.ren ρ Ren.id))).upd (ρ.f y) (u.ren ρ Ren.id)
    rw [Subst.ren_upd, Subst.zip_ren ys ū]

/-! ### Goals -/

theorem Goal.vars_ren (ν : Ren) : ∀ G : Goal, (G.ren ρ ν).vars = G.vars.map ρ.f
  | .nil => rfl
  | .unify t₁ t₂ G => by
    simp only [Goal.ren, Goal.vars, List.map_append]
    rw [Term.vars_ren, Term.vars_ren, Goal.vars_ren ν G]
  | .call _ ū G => by
    simp only [Goal.ren, Goal.vars, List.map_append]
    rw [Term.varsL_map_ren, Goal.vars_ren ν G]
  | .ex x _ G => by
    simp only [Goal.ren, Goal.vars, List.map_cons]
    rw [Goal.vars_ren ν G]
  | .neg _ ū G => by
    simp only [Goal.ren, Goal.vars, List.map_append]
    rw [Term.varsL_map_ren, Goal.vars_ren ν G]
  | .agg _ d zs _ ū G => by
    simp only [Goal.ren, Goal.vars, List.map_append, List.map_map]
    rw [Term.vars_ren, Term.varsL_map_ren, Goal.vars_ren ν G]
    rfl

theorem Goal.subst_ren : ∀ (G : Goal) (θ : Subst),
    (G.subst θ).ren ρ Ren.id = (G.ren ρ Ren.id).subst (θ.ren ρ)
  | .nil, _ => rfl
  | .unify t₁ t₂ G, θ => by
    simp only [Goal.subst, Goal.ren]
    rw [Term.subst_ren, Term.subst_ren, Goal.subst_ren G θ]
  | .call p ū G, θ => by
    simp only [Goal.subst, Goal.ren]
    rw [Term.substL_map_ren, Goal.subst_ren G θ]
  | .ex x τ G, θ => by
    simp only [Goal.subst, Goal.ren]
    rw [Goal.subst_ren G (θ.erase x), Subst.ren_erase]
  | .neg p ū G, θ => by
    simp only [Goal.subst, Goal.ren]
    rw [Term.substL_map_ren, Goal.subst_ren G θ]
  | .agg k d zs p ū G, θ => by
    have hz : (zs.map fun z => (ρ.f z.1, z.2)).map Prod.fst = (zs.map Prod.fst).map ρ.f := by
      rw [List.map_map, List.map_map]; rfl
    simp only [Goal.subst, Goal.ren]
    rw [Term.subst_ren, Term.substL_map_ren, Goal.subst_ren G θ, Subst.ren_eraseL, hz]

theorem Goal.thread_ren (ν : Ren) : ∀ B G : Goal, (B ▹ₚ G).ren ρ ν = B.ren ρ ν ▹ₚ G.ren ρ ν
  | .nil, _ => rfl
  | .unify t₁ t₂ B, G => by
    show Goal.unify _ _ _ = Goal.unify _ _ _
    rw [Goal.thread_ren ν B G]
  | .call p ū B, G => by
    show Goal.call _ _ _ = Goal.call _ _ _
    rw [Goal.thread_ren ν B G]
  | .ex x τ B, G => by
    show Goal.ex _ _ _ = Goal.ex _ _ _
    rw [Goal.thread_ren ν B G]
  | .neg p ū B, G => by
    show Goal.neg _ _ _ = Goal.neg _ _ _
    rw [Goal.thread_ren ν B G]
  | .agg k d zs p ū B, G => by
    show Goal.agg _ _ _ _ _ _ = Goal.agg _ _ _ _ _ _
    rw [Goal.thread_ren ν B G]

theorem Goal.eqs_ren (ν : Ren) : ∀ (ts ws : List Term) (G : Goal),
    (Goal.eqs ts ws G).ren ρ ν = Goal.eqs (ts.map (Term.ren ρ ν)) (ws.map (Term.ren ρ ν)) (G.ren ρ ν)
  | [], _, _ => rfl
  | _ :: _, [], _ => rfl
  | t :: ts, w :: ws, G => by
    show Goal.unify _ _ _ = Goal.unify _ _ _
    rw [Goal.eqs_ren ν ts ws G]

end SubstRen

theorem pick_map {α β : Type} (f : α → β) (m : IO) :
    ∀ (ms : List IO) (as : List α), pick m ms (as.map f) = (pick m ms as).map f
  | [], _ => rfl
  | _ :: _, [] => rfl
  | m' :: ms, a :: as => by
    by_cases h : m' = m <;> simp [pick, h, pick_map f m ms as]

theorem mem_of_mem_pick {α : Type} {m : IO} {x : α} :
    ∀ {ms : List IO} {as : List α}, x ∈ pick m ms as → x ∈ as
  | [], _, h => by cases h
  | _ :: _, [], h => by cases h
  | m' :: ms, a :: as, h => by
    simp only [pick] at h
    by_cases hm : m' = m
    · rw [ite_eq_left hm] at h
      rcases List.mem_cons.mp h with rfl | h
      · exact List.mem_cons.mpr (Or.inl rfl)
      · exact List.mem_cons.mpr (Or.inr (mem_of_mem_pick h))
    · rw [ite_eq_right hm] at h
      exact List.mem_cons.mpr (Or.inr (mem_of_mem_pick h))

/-! ### Most general unifiers are equivariant -/

section Mgu

variable (ρ : Ren)

/-- If `θ = mgu(t̄, ū)` then `θρ = mgu(t̄ρ, ūρ)`. -/
theorem IsMgu.ren {θ : Subst} {ts us : List Term} (h : IsMgu θ ts us) :
    IsMgu (θ.ren ρ) (ts.map (Term.ren ρ Ren.id)) (us.map (Term.ren ρ Ren.id)) where
  unif := by
    rw [← Term.substL_map_ren, ← Term.substL_map_ren, h.unif]
  mg := by
    intro σ hσ y
    rw [Term.substL_map_ren_pull, Term.substL_map_ren_pull] at hσ
    have e := h.mg (Subst.pull ρ σ) hσ (ρ.g y)
    rw [← ρ.fg y, Subst.app_ren, Term.ren_subst_pull, e]
    all_goals rfl
  dom := by
    intro x hx
    have hx' : θ (ρ.g x) ≠ none := by
      intro e; apply hx; simp [Subst.ren, e]
    rw [Term.varsL_map_ren, Term.varsL_map_ren, ρ.mem_map_iff, ρ.mem_map_iff]
    exact h.dom _ hx'
  rng := by
    intro x t hx z hz
    simp only [Subst.ren] at hx
    cases h₀ : θ (ρ.g x) with
    | none => rw [h₀] at hx; simp at hx
    | some t₀ =>
      rw [h₀] at hx
      have ht : t = t₀.ren ρ Ren.id := (Option.some.inj hx).symm
      subst ht
      rw [Term.vars_ren, ρ.mem_map_iff] at hz
      obtain ⟨hm, hn⟩ := h.rng _ t₀ h₀ _ hz
      refine ⟨?_, ?_⟩
      · rw [Term.varsL_map_ren, Term.varsL_map_ren, ρ.mem_map_iff, ρ.mem_map_iff]
        exact hm
      · simp [Subst.ren, hn]

theorem Unifiable.of_ren {ts us : List Term}
    (h : Unifiable (ts.map (Term.ren ρ Ren.id)) (us.map (Term.ren ρ Ren.id))) :
    Unifiable ts us := by
  obtain ⟨σ, hσ⟩ := h
  rw [Term.substL_map_ren_pull, Term.substL_map_ren_pull] at hσ
  exact ⟨_, hσ⟩

end Mgu

/-! ### The traversal is equivariant -/

/-- A branch renamed. -/
def Branch.ren (ρ : Ren) (b : Branch) : Branch :=
  (b.1.map (Term.ren ρ Ren.id), b.2.ren ρ Ren.id)

/-- A clause variant renamed. -/
def Clause.ren (ρ : Ren) (c : List Var × Goal) : List Var × Goal :=
  (c.1.map ρ.f, c.2.ren ρ Ren.id)

/-- An iterator configuration renamed: its stack and its answer substitutions. -/
def IterCfg.ren (ρ : Ren) (c : IterCfg) : IterCfg :=
  (c.1.map (Branch.ren ρ), c.2.map (Subst.ren ρ))

/-- A renaming of a list of variants of the clauses of `p` is a list of
variants of them. True of the variants of §1.7, which are the clauses renamed
apart; `Program.predVariants` is a parameter, so this is a hypothesis. -/
def Program.VariantsRen (P : Program) : Prop :=
  ∀ p cs (ρ : Ren), P.predVariants p cs → P.predVariants p (cs.map (Clause.ren ρ))

/-- The interpretation of a built-in is a set of tuples of values (§1.8), so
of terms without variables. -/
def Program.InterpGround (P : Program) : Prop :=
  ∀ b tup, P.interp b tup → Term.varsL tup = []

/-- The completions of a built-in are tuples of values. -/
theorem completions_ground {P : Program} (hB : BuiltinsOk P) (hI : P.InterpGround)
    {b : Sym} {sch : Schema} (hb : P.D.builtinSig b = some sch) {vin wout : List Term}
    (hw : wout ∈ P.completions b vin) : Term.varsL wout = [] := by
  obtain ⟨tup, hi, _, _, hout⟩ := ((hB b sch hb).complete vin wout).mp hw
  have hg := hI b tup hi
  rw [← hout]
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro x hx
  obtain ⟨t, ht, hxt⟩ := Term.mem_varsL.mp hx
  have : x ∈ Term.varsL tup := Term.mem_varsL.mpr ⟨t, mem_of_mem_pick ht, hxt⟩
  rw [hg] at this
  cases this

section Traversal

variable {P : Program} (ρ : Ren)

theorem Subst.zip_map_inj : ∀ (xs : List Var) (ts : List Term) (x : Var),
    Subst.zip (xs.map ρ.f) ts (ρ.f x) = Subst.zip xs ts x
  | [], _, _ => rfl
  | _ :: _, [], _ => rfl
  | y :: ys, t :: ts, x => by
    show ((Subst.zip (ys.map ρ.f) ts).upd (ρ.f y) t) (ρ.f x) = ((Subst.zip ys ts).upd y t) x
    by_cases h : x = y
    · subst h; simp [Subst.upd]
    · have h' : ρ.f x ≠ ρ.f y := fun e => h (ρ.f_inj e)
      simp only [Subst.upd, h, h', ite_false]
      exact Subst.zip_map_inj ys ts x

theorem Subst.zip_some : ∀ (xs : List Var) (ts : List Term) (x : Var), x ∈ xs →
    xs.length ≤ ts.length → ∃ t, Subst.zip xs ts x = some t
  | [], _, _, h, _ => by cases h
  | _ :: _, [], _, _, hl => by simp at hl
  | y :: ys, t :: ts, x, h, hl => by
    show ∃ t', ((Subst.zip ys ts).upd y t) x = some t'
    by_cases e : x = y
    · exact ⟨t, by simp [Subst.upd, e]⟩
    · have hx : x ∈ ys := (List.mem_cons.mp h).resolve_left e
      obtain ⟨t', ht'⟩ := Subst.zip_some ys ts x hx (Nat.le_of_succ_le_succ hl)
      exact ⟨t', by simp [Subst.upd, e, ht']⟩

/-- The atom of an aggregate in the form S-AGG reads does not change when the variables
are renamed. -/
theorem canonAtom_ren {xs : List Var} {ū : List Term} (h : ∀ x, x ∈ Term.varsL ū → x ∈ xs) :
    canonAtom (xs.map ρ.f) (ū.map (Term.ren ρ Ren.id)) = canonAtom xs ū := by
  unfold canonAtom tuplePositions
  rw [List.length_map, Term.substL_map_ren_pull]
  apply Term.substL_congr
  intro x hx
  obtain ⟨t, ht⟩ := Subst.zip_some xs ((List.range xs.length).map Term.var) x (h x hx) (by simp)
  simp only [Subst.app, Subst.pull, Option.getD_some]
  rw [Subst.zip_map_inj, ht]
  rfl

/-- **A step of a renamed stack is the renamed step** (§3.4). -/
theorem SStep.ren (hV : P.VariantsRen) (hB : BuiltinsOk P) (hI : P.InterpGround)
    {Ξ Ξ' : Stack} (h : SStep P Ξ Ξ') :
    SStep P (Ξ.map (Branch.ren ρ)) (Ξ'.map (Branch.ren ρ)) := by
  cases h with
  | @unify r t₁ t₂ G Ξ η hη =>
    show SStep P ((r.map (Term.ren ρ Ren.id), Goal.unify (t₁.ren ρ Ren.id) (t₂.ren ρ Ren.id)
      (G.ren ρ Ren.id)) :: Ξ.map (Branch.ren ρ))
      (((Term.substL η r).map (Term.ren ρ Ren.id), (G.subst η).ren ρ Ren.id) :: Ξ.map (Branch.ren ρ))
    rw [Term.substL_map_ren, Goal.subst_ren]
    exact .unify (hη.ren ρ)
  | @fail r t₁ t₂ G Ξ hn =>
    exact .fail (fun hu => hn (Unifiable.of_ren ρ (ts := [t₁]) (us := [t₂]) hu))
  | @ex r x τ G Ξ x' h₁ h₂ h₃ =>
    show SStep P ((r.map (Term.ren ρ Ren.id), Goal.ex (ρ.f x) τ (G.ren ρ Ren.id)) ::
      Ξ.map (Branch.ren ρ))
      ((r.map (Term.ren ρ Ren.id), (G.subst (Subst.single x (.var x'))).ren ρ Ren.id) ::
        Ξ.map (Branch.ren ρ))
    rw [Goal.subst_ren, Subst.ren_single]
    refine .ex ?_ ?_ ?_
    · rw [Term.varsL_map_ren, ρ.mem_map_iff, ρ.gf]; exact h₁
    · exact fun e => h₂ (ρ.f_inj e)
    · rw [Goal.vars_ren, ρ.mem_map_iff, ρ.gf]; exact h₃
  | @call r p ū G Ξ cs hcs hfresh =>
    show SStep P ((r.map (Term.ren ρ Ren.id), Goal.call (.user p) (ū.map (Term.ren ρ Ren.id))
      (G.ren ρ Ren.id)) :: Ξ.map (Branch.ren ρ)) _
    have e : (cs.map (fun c => (r, (c.2 ▹ₚ G).subst (Subst.zip c.1 ū))) ++ Ξ).map (Branch.ren ρ) =
        (cs.map (Clause.ren ρ)).map (fun c => (r.map (Term.ren ρ Ren.id),
          (c.2 ▹ₚ G.ren ρ Ren.id).subst (Subst.zip c.1 (ū.map (Term.ren ρ Ren.id))))) ++
          Ξ.map (Branch.ren ρ) := by
      rw [List.map_append, List.map_map, List.map_map]
      congr 1
      apply List.map_congr_left
      intro c _
      simp only [Function.comp_apply, Branch.ren, Clause.ren]
      rw [Goal.subst_ren, Goal.thread_ren, Subst.zip_ren]
    rw [e]
    refine .call (hV p cs ρ hcs) ?_
    intro c hc z hz
    obtain ⟨c₀, hc₀, rfl⟩ := List.mem_map.mp hc
    simp only [Clause.ren] at hz
    rw [Goal.vars_ren, ← List.map_append, ρ.mem_map_iff] at hz
    have hn := hfresh c₀ hc₀ (ρ.g z) hz
    rw [Term.varsL_map_ren, Term.varsL_map_ren, Goal.vars_ren, ← List.map_append,
      ← List.map_append, ρ.mem_map_iff]
    exact hn
  | @builtin r b ū G Ξ sch hb hin =>
    have hin' : Term.varsL (pick .inp sch.modes (ū.map (Term.ren ρ Ren.id))) = [] := by
      rw [pick_map, Term.varsL_map_ren, hin, List.map_nil]
    have hpin : pick .inp sch.modes (ū.map (Term.ren ρ Ren.id)) = pick .inp sch.modes ū := by
      rw [pick_map, Term.map_ren_ground ρ hin]
    show SStep P ((r.map (Term.ren ρ Ren.id), Goal.call (.builtin b) (ū.map (Term.ren ρ Ren.id))
      (G.ren ρ Ren.id)) :: Ξ.map (Branch.ren ρ)) _
    have e : ((P.completions b (pick .inp sch.modes ū)).map
          (fun wout => (r, Goal.eqs (pick .out sch.modes ū) wout G)) ++ Ξ).map (Branch.ren ρ) =
        (P.completions b (pick .inp sch.modes (ū.map (Term.ren ρ Ren.id)))).map
          (fun wout => (r.map (Term.ren ρ Ren.id),
            Goal.eqs (pick .out sch.modes (ū.map (Term.ren ρ Ren.id))) wout (G.ren ρ Ren.id))) ++
          Ξ.map (Branch.ren ρ) := by
      rw [List.map_append, List.map_map, hpin]
      congr 1
      apply List.map_congr_left
      intro wout hw
      simp only [Function.comp_apply, Branch.ren]
      rw [Goal.eqs_ren, pick_map, Term.map_ren_ground ρ (completions_ground hB hI hb hw)]
    rw [e]
    exact .builtin hb hin'

  | @notYes r q ū G Ξ h₁ h₂ =>
    show SStep P ((r.map (Term.ren ρ Ren.id), Goal.neg q (ū.map (Term.ren ρ Ren.id))
      (G.ren ρ Ren.id)) :: _) (_)
    rw [Term.map_ren_ground ρ h₁]
    exact .notYes h₁ h₂
  | @notNo r q ū G Ξ h₁ h₂ =>
    show SStep P ((r.map (Term.ren ρ Ren.id), Goal.neg q (ū.map (Term.ren ρ Ren.id))
      (G.ren ρ Ren.id)) :: _)
      ((r.map (Term.ren ρ Ren.id), G.ren ρ Ren.id) :: _)
    rw [Term.map_ren_ground ρ h₁]
    exact .notNo h₁ h₂
  | @notDiv r q ū G Ξ h₁ h₂ =>
    show SStep P ((r.map (Term.ren ρ Ren.id), Goal.neg q (ū.map (Term.ren ρ Ren.id))
      (G.ren ρ Ren.id)) :: _)
      ((r.map (Term.ren ρ Ren.id), Goal.neg q (ū.map (Term.ren ρ Ren.id)) (G.ren ρ Ren.id)) ::
        _)
    rw [Term.map_ren_ground ρ h₁]
    exact .notDiv h₁ h₂
  | @aggVal r k d zs p ū G Ξ S v h₁ h₂ h₃ h₄ =>
    have hz : (zs.map fun z => (ρ.f z.1, z.2)).map Prod.fst = (zs.map Prod.fst).map ρ.f := by
      rw [List.map_map, List.map_map]; rfl
    show SStep P ((r.map (Term.ren ρ Ren.id), Goal.agg k (d.ren ρ Ren.id)
      (zs.map fun z => (ρ.f z.1, z.2)) p (ū.map (Term.ren ρ Ren.id)) (G.ren ρ Ren.id)) ::
        _)
      ((r.map (Term.ren ρ Ren.id), Goal.unify (d.ren ρ Ren.id) (v.ren ρ Ren.id) (G.ren ρ Ren.id)) ::
        _)
    rw [Term.ren_ground ρ v h₄]
    refine .aggVal (fun x hx => ?_) ?_ h₃ h₄
    · rw [Term.varsL_map_ren, ρ.mem_map_iff] at hx
      rw [hz, ρ.mem_map_iff]
      exact h₁ _ hx
    · rw [hz, List.length_map, canonAtom_ren ρ h₁]; exact h₂
  | @aggNone r k d zs p ū G Ξ S h₁ h₂ h₃ =>
    have hz : (zs.map fun z => (ρ.f z.1, z.2)).map Prod.fst = (zs.map Prod.fst).map ρ.f := by
      rw [List.map_map, List.map_map]; rfl
    show SStep P ((r.map (Term.ren ρ Ren.id), Goal.agg k (d.ren ρ Ren.id)
      (zs.map fun z => (ρ.f z.1, z.2)) p (ū.map (Term.ren ρ Ren.id)) (G.ren ρ Ren.id)) ::
        _) (_)
    refine .aggNone (fun x hx => ?_) ?_ h₃
    · rw [Term.varsL_map_ren, ρ.mem_map_iff] at hx
      rw [hz, ρ.mem_map_iff]
      exact h₁ _ hx
    · rw [hz, List.length_map, canonAtom_ren ρ h₁]; exact h₂
  | @aggDiv r k d zs p ū G Ξ h₁ h₂ =>
    have hz : (zs.map fun z => (ρ.f z.1, z.2)).map Prod.fst = (zs.map Prod.fst).map ρ.f := by
      rw [List.map_map, List.map_map]; rfl
    show SStep P ((r.map (Term.ren ρ Ren.id), Goal.agg k (d.ren ρ Ren.id)
      (zs.map fun z => (ρ.f z.1, z.2)) p (ū.map (Term.ren ρ Ren.id)) (G.ren ρ Ren.id)) ::
        _)
      ((r.map (Term.ren ρ Ren.id), Goal.agg k (d.ren ρ Ren.id)
      (zs.map fun z => (ρ.f z.1, z.2)) p (ū.map (Term.ren ρ Ren.id)) (G.ren ρ Ren.id)) ::
        _)
    refine .aggDiv (fun x hx => ?_) ?_
    · rw [Term.varsL_map_ren, ρ.mem_map_iff] at hx
      rw [hz, ρ.mem_map_iff]
      exact h₁ _ hx
    · rw [hz, List.length_map, canonAtom_ren ρ h₁]; exact h₂

/-- A step of the reference traversal, renamed. -/
theorem DStep.ren (hV : P.VariantsRen) (hB : BuiltinsOk P) (hI : P.InterpGround)
    {ū : List Term} {c c' : IterCfg} (h : DStep P ū c c') :
    DStep P (ū.map (Term.ren ρ Ren.id)) (c.ren ρ) (c'.ren ρ) := by
  cases h with
  | step hs => exact .step (hs.ren ρ hV hB hI)
  | @yield r Ξ Y η hη =>
    show DStep P _ ((r.map (Term.ren ρ Ren.id), Goal.nil) :: Ξ.map (Branch.ren ρ),
      Y.map (Subst.ren ρ)) (Ξ.map (Branch.ren ρ), (Y ++ [η]).map (Subst.ren ρ))
    rw [List.map_append]
    exact .yield (hη.ren ρ)

/-- **The traversal is equivariant**: if `(Ξ, Y)` is reached by the traversal
of `p(ū)`, then `(Ξρ, Yρ)` is reached by the traversal of `p(ūρ)`. -/
theorem Trav.ren (hV : P.VariantsRen) (hB : BuiltinsOk P) (hI : P.InterpGround)
    {p : PredSym} {ū : List Term} {c : IterCfg} (h : Trav P p ū c) :
    Trav P p (ū.map (Term.ren ρ Ren.id)) (c.ren ρ) := by
  unfold Trav at h ⊢
  have e : IterCfg.ren ρ ([rootBranch p ū], []) =
      ([rootBranch p (ū.map (Term.ren ρ Ren.id))], []) := rfl
  rw [← e]
  induction h with
  | refl => exact .refl
  | tail _ hs ih => exact .tail ih (hs.ren ρ hV hB hI)

end Traversal

/-! ### The variants of §1.7 satisfy the hypotheses

The variants that S-CALL takes are the clauses of `p` in their textual
order, each renamed apart, at the instance recorded at the call. As a
relation (`clauseVariants`), it satisfies both `Program.VariantsOf` (its pure
part) and `Program.VariantsRen`, so the two hypotheses hold together for the
program of the specification. -/

/-- Composition of renamings: first `ρ`, then `σ`. -/
def Ren.comp (ρ σ : Ren) : Ren :=
  ⟨fun x => σ.f (ρ.f x), fun x => ρ.g (σ.g x), fun x => by rw [σ.gf, ρ.gf],
    fun x => by rw [ρ.fg, σ.fg]⟩

mutual
theorem Term.ren_ren (ρ ν ρ' ν' : Ren) :
    ∀ t : Term, (t.ren ρ ν).ren ρ' ν' = t.ren (ρ.comp ρ') (ν.comp ν')
  | .var _ => rfl
  | .const _ => rfl
  | .con _ args => by
    simp only [Term.ren]
    rw [Term.renL_renL ρ ν ρ' ν' args]
  | .name _ => rfl
  | .setv vs => by
    simp only [Term.ren]
    rw [Term.renL_renL ρ ν ρ' ν' vs]
theorem Term.renL_renL (ρ ν ρ' ν' : Ren) :
    ∀ ts : List Term, Term.renL ρ' ν' (Term.renL ρ ν ts) = Term.renL (ρ.comp ρ') (ν.comp ν') ts
  | [] => rfl
  | t :: ts => by
    simp only [Term.renL]
    rw [Term.ren_ren ρ ν ρ' ν' t, Term.renL_renL ρ ν ρ' ν' ts]
end

theorem Goal.ren_ren (ρ ν ρ' ν' : Ren) :
    ∀ G : Goal, (G.ren ρ ν).ren ρ' ν' = G.ren (ρ.comp ρ') (ν.comp ν')
  | .nil => rfl
  | .unify t₁ t₂ G => by
    simp only [Goal.ren]
    rw [Term.ren_ren, Term.ren_ren, Goal.ren_ren ρ ν ρ' ν' G]
  | .call p ū G => by
    simp only [Goal.ren, List.map_map]
    rw [Goal.ren_ren ρ ν ρ' ν' G]
    congr 1
    exact List.map_congr_left (fun t _ => Term.ren_ren ρ ν ρ' ν' t)
  | .ex x τ G => by
    simp only [Goal.ren]
    rw [Goal.ren_ren ρ ν ρ' ν' G]
    rfl
  | .neg p ū G => by
    simp only [Goal.ren, List.map_map]
    rw [Goal.ren_ren ρ ν ρ' ν' G]
    congr 1
    exact List.map_congr_left (fun t _ => Term.ren_ren ρ ν ρ' ν' t)
  | .agg k d zs p ū G => by
    simp only [Goal.ren, List.map_map]
    rw [Goal.ren_ren ρ ν ρ' ν' G, Term.ren_ren]
    congr 1
    exact List.map_congr_left (fun t _ => Term.ren_ren ρ ν ρ' ν' t)

theorem Goal.tsubst_ren (σ : Inst) (ρ ν : Ren) :
    ∀ G : Goal, (G.tsubst σ).ren ρ ν = (G.ren ρ ν).tsubst σ
  | .nil => rfl
  | .unify t₁ t₂ G => by
    simp only [Goal.tsubst, Goal.ren]
    rw [Goal.tsubst_ren σ ρ ν G]
  | .call p ū G => by
    simp only [Goal.tsubst, Goal.ren]
    rw [Goal.tsubst_ren σ ρ ν G]
  | .ex x τ G => by
    simp only [Goal.tsubst, Goal.ren]
    rw [Goal.tsubst_ren σ ρ ν G]
  | .neg p ū G => by
    simp only [Goal.tsubst, Goal.ren]
    rw [Goal.tsubst_ren σ ρ ν G]
  | .agg k d zs p ū G => by
    simp only [Goal.tsubst, Goal.ren, List.map_map]
    rw [Goal.tsubst_ren σ ρ ν G]
    rfl

theorem Ren.id_comp_id : Ren.id.comp Ren.id = Ren.id := rfl

/-- `cs` lists the clauses `cs₀` in their order, each with its variables renamed by some
`ρ`, at the instance `σ`. (A pure clause is typed with no name in scope, so it has no
name to rename.) -/
def VariantList (σ : Inst) : List (List Var × Goal) → List (List Var × Goal) → Prop
  | [], [] => True
  | c :: cs, c₀ :: cs₀ =>
    (∃ ρ : Ren, c = (c₀.1.map ρ.f, (c₀.2.ren ρ Ren.id).tsubst σ)) ∧ VariantList σ cs cs₀
  | _, _ => False

/-- The variants that S-CALL takes for `p` (§1.7, §3.4): the clauses of the
declared symbol `p.sym` in their order, each renamed, at the instance recorded
at the call, which is an instance substitution. -/
def clauseVariants (D : Decls) (cls : Sym → List (List Var × Goal)) (p : Ref)
    (cs : List (List Var × Goal)) : Prop :=
  (∃ sig₀, D.predSig p.sym = some sig₀) ∧ InstSubst D p.inst ∧ VariantList p.inst cs (cls p.sym)

theorem VariantList.mem {σ : Inst} :
    ∀ {cs cs₀ : List (List Var × Goal)}, VariantList σ cs cs₀ → ∀ c, c ∈ cs →
      ∃ c₀, c₀ ∈ cs₀ ∧ ∃ ρ ν : Ren, c = (c₀.1.map ρ.f, (c₀.2.ren ρ ν).tsubst σ)
  | [], _, _, _, hc => by cases hc
  | _ :: _, [], h, _, _ => h.elim
  | c' :: cs, c₀ :: cs₀, h, c, hc => by
    rcases List.mem_cons.mp hc with rfl | hc
    · obtain ⟨ρ, e⟩ := h.1
      exact ⟨c₀, List.mem_cons.mpr (Or.inl rfl), ρ, Ren.id, e⟩
    · obtain ⟨c₁, hc₁, hr⟩ := VariantList.mem h.2 c hc
      exact ⟨c₁, List.mem_cons.mpr (Or.inr hc₁), hr⟩

theorem VariantList.ren {σ : Inst} (ρ' : Ren) :
    ∀ {cs cs₀ : List (List Var × Goal)}, VariantList σ cs cs₀ →
      VariantList σ (cs.map (Clause.ren ρ')) cs₀
  | [], [], _ => trivial
  | [], _ :: _, h => h.elim
  | _ :: _, [], h => h.elim
  | c :: cs, c₀ :: cs₀, h => by
    obtain ⟨⟨ρ, rfl⟩, hr⟩ := h
    refine ⟨⟨ρ.comp ρ', ?_⟩, VariantList.ren ρ' hr⟩
    simp only [Clause.ren, List.map_map]
    rw [Goal.tsubst_ren, Goal.ren_ren, Ren.id_comp_id]
    rfl

/-- A program whose S-CALL takes exactly the variants of §1.7 satisfies
`Program.VariantsRen`, and the pure part of `Program.VariantsOf`. -/
theorem clauseVariants_ren {P : Program} {cls : Sym → List (List Var × Goal)}
    (h : ∀ p cs, P.predVariants p cs ↔ clauseVariants P.D cls p cs) : P.VariantsRen := by
  intro p cs ρ hp
  obtain ⟨hs, hi, hl⟩ := (h p cs).mp hp
  exact (h p _).mpr ⟨hs, hi, hl.ren ρ⟩

theorem clauseVariants_of {P : Program} {cls : Sym → List (List Var × Goal)}
    (h : ∀ p cs, P.predVariants p cs ↔ clauseVariants P.D cls p cs) :
    ∀ p cs, P.predVariants p cs →
      (∃ sig₀, P.D.predSig p.sym = some sig₀) ∧ InstSubst P.D p.inst ∧
      ∀ c, c ∈ cs → ∃ c₀, c₀ ∈ cls p.sym ∧ ∃ ρ ν : Ren,
        c = (c₀.1.map ρ.f, (c₀.2.ren ρ ν).tsubst p.inst) := by
  intro p cs hp
  obtain ⟨hs, hi, hl⟩ := (h p cs).mp hp
  exact ⟨hs, hi, hl.mem⟩

/-! ### Names that the world fixes -/

section Names

variable {D : Decls}

/-- A renaming of names that leaves the world alone changes nothing in a term
typed in it. -/
theorem HasTy.ren_names {Δ : NCtx} {Γ : Ctx} {t : Term} {τ : Ty} (ρ ν : Ren)
    (hν : ∀ n, Δ n ≠ none → ν.f n = n) (h : HasTy D Δ Γ t τ) :
    t.ren ρ ν = t.ren ρ Ren.id := by
  induction h with
  | var _ => rfl
  | const _ => rfl
  | @con Γ g args τs δ targs _ hl _ ih =>
    simp only [Term.ren]
    rw [Term.renL_eq_map, Term.renL_eq_map]
    congr 1
    apply List.map_congr_left
    intro a ha
    obtain ⟨τ', hm⟩ := mem_zip_of_mem_left hl ha
    exact ih _ hm
  | @chan Γ c τ hc =>
    show Term.name (ν.f c) = Term.name c
    rw [hν c (by simp [hc])]
  | @fut Γ φ τ hφ =>
    show Term.name (ν.f φ) = Term.name φ
    rw [hν φ (by simp [hφ])]
  | @sndEnd Γ φ τ hφ =>
    show Term.name (ν.f φ) = Term.name φ
    rw [hν φ (by simp [hφ])]
  | @rcvEnd Γ φ τ hφ =>
    show Term.name (ν.f φ) = Term.name φ
    rw [hν φ (by simp [hφ])]
  | @set Γ vs τ _ _ ih =>
    simp only [Term.ren]
    rw [Term.renL_eq_map, Term.renL_eq_map]
    congr 1
    exact List.map_congr_left (fun v hv => ih v hv)

theorem QArgs.ren_names {Δ : NCtx} {Γ : Ctx} {sig : List (IO × Ty)} {ū : List Term}
    (ρ ν : Ren) (hν : ∀ n, Δ n ≠ none → ν.f n = n) (h : QArgs D Δ Γ sig ū) :
    ū.map (Term.ren ρ ν) = ū.map (Term.ren ρ Ren.id) := by
  induction h with
  | nil => rfl
  | cons ht _ _ ih =>
    simp only [List.map]
    rw [ht.ren_names ρ ν hν, ih]

/-- A renaming of names leaves `Δ` alone if it fixes every name of `Δ`. -/
theorem NCtx.ren_fixed {Δ : NCtx} {ν : Ren} (hν : ∀ n, Δ n ≠ none → ν.f n = n) :
    Δ.ren ν = Δ := by
  funext n
  show Δ (ν.g n) = Δ n
  by_cases hm : Δ (ν.g n) = none
  · by_cases hn : Δ n = none
    · rw [hm, hn]
    · have : ν.g n = n := ν.g_eq_iff.mpr (hν n hn).symm
      rw [this] at hm
      exact absurd hm hn
  · have hf := hν (ν.g n) hm
    rw [ν.fg] at hf
    rw [← hf]

/-- A promise context of capabilities `φ!` with `φ` in the world is not
changed by a renaming that fixes the world. -/
theorem PCtx.ren_fixed {Δ : NCtx} {Pi : PCtx} (ρ : Ren) {ν : Ren}
    (hν : ∀ n, Δ n ≠ none → ν.f n = n)
    (hPi : ∀ w, Pi w ≠ none → ∃ φ, w = .fut φ ∧ Δ φ ≠ none) : Pi.ren ρ ν = Pi := by
  have hpv : ∀ y, Pi (.pvar y) = none := by
    intro y
    cases h : Pi (.pvar y) with
    | none => rfl
    | some τ =>
      obtain ⟨φ, e, _⟩ := hPi (.pvar y) (by simp [h])
      cases e
  funext w
  cases w with
  | pvar y =>
    show Pi (.pvar (ρ.g y)) = Pi (.pvar y)
    rw [hpv, hpv]
  | fut φ =>
    show Pi (.fut (ν.g φ)) = Pi (.fut φ)
    by_cases hm : Pi (.fut (ν.g φ)) = none
    · by_cases hn : Pi (.fut φ) = none
      · rw [hm, hn]
      · obtain ⟨φ', e, hd⟩ := hPi _ hn
        rw [← Cap.fut.inj e] at hd
        have : ν.g φ = φ := ν.g_eq_iff.mpr (hν φ hd).symm
        rw [this] at hm
        exact absurd hm hn
    · obtain ⟨φ', e, hd⟩ := hPi _ hm
      rw [← Cap.fut.inj e] at hd
      have hf := hν _ hd
      rw [ν.fg] at hf
      rw [← hf]

theorem HasTy.name_dom {Δ : NCtx} {Γ : Ctx} {n : Name} {τ : Ty}
    (h : HasTy D Δ Γ (.name n) τ) : Δ n ≠ none := by
  cases h with
  | chan h => simp [h]
  | fut h => simp [h]
  | sndEnd h => simp [h]
  | rcvEnd h => simp [h]

end Names

/-! ### Tasks -/

/-- A status renamed: the variables of a search, its branches and its
answers. The names of a status are free, and stay. -/
def Status.ren (ρ : Ren) : Status → Status
  | .run => .run
  | .srch Ξ A => .srch (Ξ.map (Branch.ren ρ)) (A.map (Term.ren ρ Ren.id))
  | .waitf φ => .waitf φ
  | .waitc c => .waitc c
  | .blk c => .blk c

/-- A task renamed (§3.1): its process and its status, with one renaming of
the variables, and the names bound in the process renamed by `ν`. -/
def Task.ren (ρ ν : Ren) (t : Task) : Task := ⟨t.proc.ren ρ ν, t.st.ren ρ⟩

theorem QForm.ren {H : Proc} {p : PredSym} {ū : List Term} {ot : Option Term} (ρ ν : Ren)
    (h : QForm H p ū ot) : QForm (H.ren ρ ν) p (ū.map (Term.ren ρ ν)) (ot.map (Term.ren ρ ν)) := by
  cases h with
  | once => exact .once
  | ite => exact .ite
  | all => exact .all

/-- The query of a typed query head is typed, and so is the template of an
all form. -/
theorem Typed.qform {D : Decls} {O : VSet} {Γ : Ctx} {Δ : NCtx} {Pi : PCtx} {H : Proc}
    {p : PredSym} {ū : List Term} {ot : Option Term} (h : Typed D O Γ Δ Pi H)
    (hq : QForm H p ū ot) :
    ∃ Γ₁, Query D Δ Γ p ū Γ₁ ∧ ∀ t, ot = some t → ∃ τ, HasTy D Δ Γ₁ t τ := by
  cases hq with
  | once =>
    cases h with
    | once hq _ => exact ⟨_, hq, fun _ e => by cases e⟩
  | ite =>
    cases h with
    | ite hq _ _ => exact ⟨_, hq, fun _ e => by cases e⟩
  | all =>
    cases h with
    | all hq ht _ _ _ _ _ => exact ⟨_, hq, fun _ e => by cases e; exact ⟨_, ht⟩⟩

section TaskRen

variable {P : Program}

/-- **The typing of a task is invariant under its renaming** (§3.1, §4.1): a
bijection of its variables applied to its process and its status, and one of
the names bound in its process that leaves the world alone. -/
theorem TaskTyped.ren (hV : P.VariantsRen) (hB : BuiltinsOk P) (hI : P.InterpGround)
    {Δ : NCtx} {M : MBoxes} {Pi : PCtx} {t : Task} (ρ ν : Ren)
    (hν : ∀ n, Δ n ≠ none → ν.f n = n)
    (hPi : ∀ w, Pi w ≠ none → ∃ φ, w = .fut φ ∧ Δ φ ≠ none)
    (h : TaskTyped P Δ M Pi t) : TaskTyped P Δ M Pi (t.ren ρ ν) := by
  obtain ⟨Q, st⟩ := t
  obtain ⟨⟨Γ, hU, ht⟩, hc, hinv⟩ := h
  have htr := ht.ren ρ ν
  rw [NCtx.ren_fixed hν, PCtx.ren_fixed ρ hν hPi] at htr
  have hproc : ∃ Γ' : Ctx, Γ'.AllU ∧ Typed P.D VSet.empty Γ' Δ Pi (Q.ren ρ ν) :=
    ⟨Γ.ren ρ, hU.ren ρ, htr⟩
  cases st with
  | run =>
    exact TaskTyped.susp hproc trivial
      (fun Ξ A e => by have e' : Status.run = Status.srch Ξ A := e; cases e')
  | waitf φ =>
    obtain ⟨x, Q', rfl⟩ := hc
    cases ht with
    | wait hk _ _ _ _ =>
      refine TaskTyped.susp hproc ?_
        (fun Ξ A e => by have e' : Status.waitf φ = Status.srch Ξ A := e; cases e')
      show ∃ y Q'', Proc.act (.wait (.name (ν.f φ)) (ρ.f x)) (Q'.ren ρ ν) =
        .act (.wait (.name φ) y) Q''
      rw [hν φ hk.name_dom]
      exact ⟨ρ.f x, Q'.ren ρ ν, rfl⟩
  | waitc c =>
    obtain ⟨⟨x, Q', rfl⟩, hM⟩ := hc
    cases ht with
    | recv hk _ _ _ _ _ =>
      refine TaskTyped.susp hproc ?_
        (fun Ξ A e => by have e' : Status.waitc c = Status.srch Ξ A := e; cases e')
      show (∃ y Q'', Proc.act (.recv (.name (ν.f c)) (ρ.f x)) (Q'.ren ρ ν) =
        .act (.recv (.name c) y) Q'') ∧ M c ≠ none
      rw [hν c hk.name_dom]
      exact ⟨⟨ρ.f x, Q'.ren ρ ν, rfl⟩, hM⟩
  | blk c =>
    obtain ⟨⟨u, Q', rfl⟩, hM⟩ := hc
    cases ht with
    | send hk _ _ _ _ =>
      refine TaskTyped.susp hproc ?_
        (fun Ξ A e => by have e' : Status.blk c = Status.srch Ξ A := e; cases e')
      show (∃ u' Q'', Proc.act (.send (.name (ν.f c)) (u.ren ρ ν)) (Q'.ren ρ ν) =
        .act (.send (.name c) u') Q'') ∧ M c ≠ none
      rw [hν c hk.name_dom]
      exact ⟨⟨u.ren ρ ν, Q'.ren ρ ν, rfl⟩, hM⟩
  | srch Ξ A =>
    obtain ⟨p, ū, ot, Y, hq, htrav, hA⟩ := hinv Ξ A rfl
    obtain ⟨Γ₁, hquery, htmpl⟩ := ht.qform hq
    obtain ⟨sig, _, hargs, _⟩ := hquery
    have hū := hargs.ren_names ρ ν hν
    refine TaskTyped.srch hproc ?_
    unfold SearchInv
    refine ⟨p, ū.map (Term.ren ρ ν), ot.map (Term.ren ρ ν), Y.map (Subst.ren ρ),
      hq.ren ρ ν, ?_, ?_⟩
    · rw [hū]
      exact htrav.ren ρ hV hB hI
    · cases ot with
      | none =>
        obtain ⟨rfl, rfl⟩ := hA
        exact And.intro rfl rfl
      | some tm =>
        have hA' : ∀ v, v ∈ A ↔ ∃ η, η ∈ Y ∧ v = tm.subst η := hA
        obtain ⟨τ, htm⟩ := htmpl tm rfl
        have htn := htm.ren_names ρ ν hν
        show ∀ v, v ∈ A.map (Term.ren ρ Ren.id) ↔
          ∃ η, η ∈ Y.map (Subst.ren ρ) ∧ v = (tm.ren ρ ν).subst η
        intro v
        rw [htn]
        constructor
        · intro hv
          obtain ⟨v₀, hv₀, rfl⟩ := List.mem_map.mp hv
          obtain ⟨η, hη, rfl⟩ := (hA' v₀).mp hv₀
          exact ⟨η.ren ρ, List.mem_map.mpr ⟨η, hη, rfl⟩, Term.subst_ren ρ η tm⟩
        · rintro ⟨η', hη', rfl⟩
          obtain ⟨η, hη, rfl⟩ := List.mem_map.mp hη'
          exact List.mem_map.mpr ⟨tm.subst η, (hA' _).mpr ⟨η, hη, rfl⟩,
            Term.subst_ren ρ η tm⟩

/-- **`Δ ⊢ S` is invariant under the renaming of a task** (§3.1): renaming
the variables of one task, and the names bound in its process apart from the
world, gives a well-typed state again. -/
theorem WT.ren_task (hV : P.VariantsRen) (hB : BuiltinsOk P) (hI : P.InterpGround)
    {Δ : NCtx} {S : State} (h : WT P Δ S) {i : Ident} {t : Task} (hi : S.T i = some t)
    (ρ ν : Ren) (hν : ∀ n, Δ n ≠ none → ν.f n = n) :
    WT P Δ ⟨S.Φ, S.M, setAt S.T i (some (t.ren ρ ν))⟩ := by
  obtain ⟨Pis, hw⟩ := h
  refine ⟨Pis, ?_⟩
  have hsome : ∀ j, setAt S.T i (some (t.ren ρ ν)) j ≠ none → S.T j ≠ none := by
    intro j hj
    simp only [setAt] at hj
    by_cases hji : j = i
    · rw [hji, hi]; simp
    · rwa [ite_eq_right hji] at hj
  exact {
    finΦ := hw.finΦ
    finM := hw.finM
    finT := by
      obtain ⟨l, hl⟩ := hw.finT
      exact ⟨l, fun j hj => hl j (hsome j hj)⟩
    dom := hw.dom
    disj := hw.disj
    agree := hw.agree
    store := hw.store
    mbox := hw.mbox
    tasks := by
      intro j u hj
      simp only [setAt] at hj
      by_cases hji : j = i
      · rw [ite_eq_left hji] at hj
        cases hj
        rw [hji]
        refine (hw.tasks i t hi).ren hV hB hI ρ ν hν ?_
        intro w hwn
        obtain ⟨τ, hτ⟩ := Option.ne_none_iff_exists'.mp hwn
        obtain ⟨φ, rfl, _, hd⟩ := (hw.own w τ).mp ⟨i, hτ⟩
        exact ⟨φ, rfl, by simp [hd]⟩
      · rw [ite_eq_right hji] at hj
        exact hw.tasks j u hj
    empty := by
      intro j hj
      simp only [setAt] at hj
      by_cases hji : j = i
      · rw [ite_eq_left hji] at hj; cases hj
      · rw [ite_eq_right hji] at hj; exact hw.empty j hj
    disjoint := hw.disjoint
    own := hw.own }

/-- **Theorem 1 for tasks identified up to renaming.** A step from a state in
which one task is replaced by a renaming of it preserves typing as a step
from the state itself does: the representative does not matter. -/
theorem theorem1_ren (hP : P.Ok) (hV : P.VariantsRen) (hI : P.InterpGround)
    {Δ : NCtx} {S : State} (hwt : WT P Δ S) {i : Ident} {t : Task} (hi : S.T i = some t)
    (ρ ν : Ren) (hν : ∀ n, Δ n ≠ none → ν.f n = n) {ℓ : Label} {o : Option State}
    (hstep : Step P ⟨S.Φ, S.M, setAt S.T i (some (t.ren ρ ν))⟩ ℓ o) :
    (o = none ∧ (ℓ = .ok ∨ ℓ = .dead)) ∨ ∃ S' Δ', o = some S' ∧ Δ.Le Δ' ∧ WT P Δ' S' :=
  theorem1' hP (hwt.ren_task hV hP.builtins hI hi ρ ν hν) hstep

end TaskRen

end StreamLog
