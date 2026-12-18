/-
StreamLog v0.11, §4.3: **Theorem 5 (Soundness and completeness of the pure fragment)**,
with respect to the least model of `LeastModel.lean`.

* (a) *Soundness* (`theorem5_a`, `theorem5_a_model`): at the success leaf of every path of
  the search tree of a well-moded query `p(ū)`, whether a depth-first traversal reaches it
  or not, the answer `r` is ground, is `ū` under the unifiers of the path, and `p(r)` is
  derived by ground instances of the clauses as written, read at the instances of the
  calls: for a declared `p` it is in `M_{Cls,Δ}` at the instance of the query; for a
  built-in, `r` is in `⟦p⟧`. Since `r` is ground, `p(r)` is the only ground instance of
  `p(ū)η`.

  The proof is the sketch of §4.3 on top of Lemma 5(e3) (`lemma5_e3_answer`), whose ground
  proof trees (`Holds`) select the clause *variants* that S-CALL took. A variant is a
  clause as written, renamed and read at the instance of the call (`Program.VariantsOf`),
  so a proof tree over variants is a derivation over the clauses (`Holds.derives`): a
  renaming of variables is undone by `Subst.pull`, names do not occur in a well-typed
  clause (it is typed in the empty world), and every call has as many arguments as its
  signature (`Goal.ArityOk`, from the typing).
-/
import StreamLog.Bulk

namespace StreamLog

variable {P : Program} {cls : Sym → List (List Var × Goal)}

/-! ### Calls have the arity of their signatures -/

/-- Every call of a declared predicate in `G` has as many arguments as its signature. -/
def Goal.ArityOk (D : Decls) : Goal → Prop
  | .nil => True
  | .unify _ _ G => G.ArityOk D
  | .call (.user p) ū G => (∃ sig, D.predSig p.sym = some sig ∧ ū.length = sig.length) ∧
      G.ArityOk D
  | .call (.builtin _) _ G => G.ArityOk D
  | .ex _ _ G => G.ArityOk D
  | .neg (.user p) ū G => (∃ sig, D.predSig p.sym = some sig ∧ ū.length = sig.length) ∧
      G.ArityOk D
  | .neg (.builtin _) _ G => G.ArityOk D
  | .agg _ _ _ (.user p) ū G => (∃ sig, D.predSig p.sym = some sig ∧ ū.length = sig.length) ∧
      G.ArityOk D
  | .agg _ _ _ (.builtin _) _ G => G.ArityOk D

theorem PTyped.arityOk {D : Decls} {Δ : NCtx} {O : VSet} {Γ : Ctx} {G : Goal}
    (h : PTyped D Δ O Γ G) : G.ArityOk D := by
  induction h with
  | nil => trivial
  | unify _ _ _ ih => exact ih
  | @call O Γ Γ₁ p ū G hq _ ih =>
    cases p with
    | builtin b => exact ih
    | user r =>
      obtain ⟨sig, ⟨sig₀, hsig₀, _, rfl⟩, hqa, _⟩ := hq
      refine ⟨⟨sig₀, hsig₀, ?_⟩, ih⟩
      rw [← QArgs.length_eq hqa]
      simp [Schema.inst]
  | ex _ _ ih => exact ih
  | @neg O Γ Γ₁ p ū G hq _ _ ih =>
    cases p with
    | builtin b => exact ih
    | user r =>
      obtain ⟨sig, ⟨sig₀, hsig₀, _, rfl⟩, hqa, _⟩ := hq
      refine ⟨⟨sig₀, hsig₀, ?_⟩, ih⟩
      rw [← QArgs.length_eq hqa]
      simp [Schema.inst]
  | @agg O Γ Γ₁ k d zs p ū G τ _ _ hq _ _ _ _ _ ih =>
    cases p with
    | builtin b => exact ih
    | user r =>
      obtain ⟨sig, ⟨sig₀, hsig₀, _, rfl⟩, hqa, _⟩ := hq
      refine ⟨⟨sig₀, hsig₀, ?_⟩, ih⟩
      rw [← QArgs.length_eq hqa]
      simp [Schema.inst]

theorem Goal.ArityOk.ren {D : Decls} (ρ ν : Ren) : ∀ {G : Goal}, G.ArityOk D →
    (G.ren ρ ν).ArityOk D
  | .nil, _ => trivial
  | .unify _ _ G, h => Goal.ArityOk.ren ρ ν (G := G) h
  | .call (.user _) ū G, h => by
    obtain ⟨⟨sig, hs, hl⟩, h'⟩ := h
    exact ⟨⟨sig, hs, by rw [List.length_map]; exact hl⟩, Goal.ArityOk.ren ρ ν h'⟩
  | .call (.builtin _) _ G, h => Goal.ArityOk.ren ρ ν (G := G) h
  | .ex _ _ G, h => Goal.ArityOk.ren ρ ν (G := G) h
  | .neg (.user _) ū G, h => by
    obtain ⟨⟨sig, hs, hl⟩, h'⟩ := h
    exact ⟨⟨sig, hs, by rw [List.length_map]; exact hl⟩, Goal.ArityOk.ren ρ ν h'⟩
  | .neg (.builtin _) _ G, h => Goal.ArityOk.ren ρ ν (G := G) h
  | .agg _ _ _ (.user _) ū G, h => by
    obtain ⟨⟨sig, hs, hl⟩, h'⟩ := h
    exact ⟨⟨sig, hs, by rw [List.length_map]; exact hl⟩, Goal.ArityOk.ren ρ ν h'⟩
  | .agg _ _ _ (.builtin _) _ G, h => Goal.ArityOk.ren ρ ν (G := G) h

theorem Goal.ArityOk.tsubst {D : Decls} (s : Inst) : ∀ {G : Goal}, G.ArityOk D →
    (G.tsubst s).ArityOk D
  | .nil, _ => trivial
  | .unify _ _ G, h => Goal.ArityOk.tsubst s (G := G) h
  | .call (.user _) _ _, h => ⟨h.1, Goal.ArityOk.tsubst s h.2⟩
  | .call (.builtin _) _ G, h => Goal.ArityOk.tsubst s (G := G) h
  | .ex _ _ G, h => Goal.ArityOk.tsubst s (G := G) h
  | .neg (.user _) _ _, h => ⟨h.1, Goal.ArityOk.tsubst s h.2⟩
  | .neg (.builtin _) _ G, h => Goal.ArityOk.tsubst s (G := G) h
  | .agg _ _ _ (.user _) _ _, h => ⟨h.1, Goal.ArityOk.tsubst s h.2⟩
  | .agg _ _ _ (.builtin _) _ G, h => Goal.ArityOk.tsubst s (G := G) h

/-! ### A well-typed clause has no names -/

theorem Term.namesL_eq_nil : ∀ ts : List Term, (∀ t, t ∈ ts → t.names = []) →
    Term.namesL ts = []
  | [], _ => rfl
  | t :: ts, h => by
    simp only [Term.namesL, List.append_eq_nil_iff]
    exact ⟨h t List.mem_cons_self, Term.namesL_eq_nil ts (fun u hu => h u (List.mem_cons_of_mem _ hu))⟩

theorem Term.namesL_zip : ∀ (ts : List Term) (τs : List Ty), ts.length = τs.length →
    (∀ p, p ∈ ts.zip τs → p.1.names = []) → Term.namesL ts = []
  | [], _, _, _ => rfl
  | t :: ts, τ :: τs, hl, h => by
    simp only [Term.namesL, List.append_eq_nil_iff]
    exact ⟨h (t, τ) List.mem_cons_self,
      Term.namesL_zip ts τs (by simpa using hl) (fun p hp => h p (List.mem_cons_of_mem _ hp))⟩
  | _ :: _, [], hl, _ => by simp at hl

/-- A term typed in the empty world contains no name. -/
theorem HasTy.names_nil {D : Decls} {Γ : Ctx} {t : Term} {τ : Ty}
    (h : HasTy D NCtx.empty Γ t τ) : t.names = [] := by
  induction h with
  | var _ => rfl
  | const _ => rfl
  | @con Γ g args τs δ targs _ hl _ ih => exact Term.namesL_zip args τs hl ih
  | chan h => simp [NCtx.empty] at h
  | fut h => simp [NCtx.empty] at h
  | sndEnd h => simp [NCtx.empty] at h
  | rcvEnd h => simp [NCtx.empty] at h
  | @set Γ vs τ _ _ ih => exact Term.namesL_eq_nil vs ih

theorem QArgs.names_nil {D : Decls} {Γ : Ctx} {sig : List (IO × Ty)} {ū : List Term}
    (h : QArgs D NCtx.empty Γ sig ū) : ∀ u, u ∈ ū → u.names = [] := by
  induction h with
  | nil => intro u hu; exact absurd hu List.not_mem_nil
  | cons hty _ _ ih =>
    intro u hu
    rcases List.mem_cons.1 hu with rfl | hu
    · exact hty.names_nil
    · exact ih u hu

/-- The terms of a goal typed in the empty world contain no name. -/
theorem PTyped.names_nil {D : Decls} {O : VSet} {Γ : Ctx} {G : Goal}
    (h : PTyped D NCtx.empty O Γ G) : ∀ t, G.Terms t → t.names = [] := by
  induction h with
  | nil => intro t ht; exact absurd ht (by simp [Goal.Terms])
  | unify h₁ h₂ _ ih =>
    intro t ht
    rcases ht with rfl | rfl | ht
    · exact h₁.names_nil
    · exact h₂.names_nil
    · exact ih t ht
  | call hq _ ih =>
    intro t ht
    rcases ht with ht | ht
    · obtain ⟨_, _, hqa, _⟩ := hq
      exact hqa.names_nil t ht
    · exact ih t ht
  | ex _ _ ih => exact ih
  | neg hq _ _ ih =>
    intro t ht
    rcases ht with ht | ht
    · obtain ⟨_, _, hqa, _⟩ := hq
      exact hqa.names_nil t ht
    · exact ih t ht
  | agg _ _ hq _ _ _ hd _ ih =>
    intro t ht
    rcases ht with rfl | ht | ht
    · exact hd.names_nil
    · obtain ⟨_, _, hqa, _⟩ := hq
      exact hqa.names_nil t ht
    · exact ih t ht

mutual
theorem Term.ren_of_names (ρ ν : Ren) : ∀ t : Term, t.names = [] → t.ren ρ ν = t.ren ρ Ren.id
  | .var _, _ => rfl
  | .const _, _ => rfl
  | .con _ args, h => by
    simp only [Term.ren]
    rw [Term.renL_of_names ρ ν args h]
  | .name _, h => by simp [Term.names] at h
  | .setv vs, h => by
    simp only [Term.ren]
    rw [Term.renL_of_names ρ ν vs h]
theorem Term.renL_of_names (ρ ν : Ren) : ∀ ts : List Term, Term.namesL ts = [] →
    Term.renL ρ ν ts = Term.renL ρ Ren.id ts
  | [], _ => rfl
  | t :: ts, h => by
    simp only [Term.namesL, List.append_eq_nil_iff] at h
    simp only [Term.renL]
    rw [Term.ren_of_names ρ ν t h.1, Term.renL_of_names ρ ν ts h.2]
end

/-- Without names in its terms, a goal is renamed by its variables alone. -/
theorem Goal.ren_of_names (ρ ν : Ren) : ∀ {G : Goal}, (∀ t, G.Terms t → t.names = []) →
    G.ren ρ ν = G.ren ρ Ren.id
  | .nil, _ => rfl
  | .unify t₁ t₂ G, h => by
    simp only [Goal.ren]
    rw [Term.ren_of_names ρ ν t₁ (h t₁ (Or.inl rfl)), Term.ren_of_names ρ ν t₂ (h t₂ (Or.inr (Or.inl rfl))),
      Goal.ren_of_names ρ ν (G := G) (fun t ht => h t (Or.inr (Or.inr ht)))]
  | .call p ū G, h => by
    simp only [Goal.ren]
    rw [Goal.ren_of_names ρ ν (G := G) (fun t ht => h t (Or.inr ht))]
    congr 1
    exact List.map_congr_left (fun u hu => Term.ren_of_names ρ ν u (h u (Or.inl hu)))
  | .ex x τ G, h => by
    simp only [Goal.ren]
    rw [Goal.ren_of_names ρ ν (G := G) h]
  | .neg p ū G, h => by
    simp only [Goal.ren]
    rw [Goal.ren_of_names ρ ν (G := G) (fun t ht => h t (Or.inr ht))]
    congr 1
    exact List.map_congr_left (fun u hu => Term.ren_of_names ρ ν u (h u (Or.inl hu)))
  | .agg k d zs p ū G, h => by
    simp only [Goal.ren]
    rw [Goal.ren_of_names ρ ν (G := G) (fun t ht => h t (Or.inr (Or.inr ht))),
      Term.ren_of_names ρ ν d (h d (Or.inl rfl))]
    congr 1
    exact List.map_congr_left (fun u hu => Term.ren_of_names ρ ν u (h u (Or.inr (Or.inl hu))))

/-! ### Derivations under a renaming of variables -/

theorem Subst.zip_map (f : Term → Term) : ∀ (ys : List Var) (ū : List Term) (y : Var),
    Subst.zip ys (ū.map f) y = (Subst.zip ys ū y).map f
  | [], _, _ => rfl
  | _ :: _, [], _ => rfl
  | y' :: ys, u :: ū, y => by
    simp only [List.map, Subst.zip, Subst.upd]
    split
    · rfl
    · exact Subst.zip_map f ys ū y

/-- The parameters of a renamed head map as those of the head. -/
theorem Subst.zip_ren_params (ρ : Ren) : ∀ (ys : List Var) (ū : List Term) (y : Var),
    Subst.zip (ys.map ρ.f) ū (ρ.f y) = Subst.zip ys ū y
  | [], _, _ => rfl
  | _ :: _, [], _ => rfl
  | y' :: ys, u :: ū, y => by
    simp only [List.map, Subst.zip, Subst.upd]
    by_cases e : y = y'
    · subst e; simp
    · have hne : ρ.f y ≠ ρ.f y' := fun h => e (ρ.f_inj h)
      simp only [hne, e, ↓reduceIte]
      exact Subst.zip_ren_params ρ ys ū y

theorem Subst.pull_upd (ρ : Ren) (σ : Subst) (x : Var) (v : Term) :
    Subst.pull ρ (σ.upd (ρ.f x) v) = (Subst.pull ρ σ).upd x v := by
  funext y
  simp only [Subst.pull, Subst.upd, Subst.app]
  by_cases e : y = x
  · subst e; simp
  · have hne : ρ.f y ≠ ρ.f x := fun h => e (ρ.f_inj h)
    simp [hne, e]

/-- The atom of an aggregate whose group is ground under the pulled-back environment, in
the form S-AGG reads, is the same before and after renaming the variables. -/
theorem aggAtom_pull (ρ : Ren) {σ : Subst} {xs : List Var} {ū : List Term}
    (hgv : ∀ x, x ∈ Term.varsL ū → x ∉ xs → ((Subst.pull ρ σ).app x).vars = []) :
    canonAtom (xs.map ρ.f) (Term.substL (σ.eraseL (xs.map ρ.f)) (ū.map (Term.ren ρ Ren.id))) =
      canonAtom xs (Term.substL ((Subst.pull ρ σ).eraseL xs) ū) := by
  have hA : Term.substL (σ.eraseL (xs.map ρ.f)) (ū.map (Term.ren ρ Ren.id)) =
      (Term.substL ((Subst.pull ρ σ).eraseL xs) ū).map (Term.ren ρ Ren.id) := by
    rw [Term.substL_map_ren, Term.substL_map_ren_pull, Term.substL_map_ren_pull]
    refine Term.substL_congr ū (fun x hx => ?_)
    simp only [Subst.app, Subst.pull, Option.getD_some]
    rw [← Subst.app, ← Subst.app, Subst.app_ren]
    by_cases hxz : x ∈ xs
    · have h₁' : ρ.f x ∈ xs.map ρ.f := List.mem_map_of_mem hxz
      have e₁ : (σ.eraseL (xs.map ρ.f)).app (ρ.f x) = .var (ρ.f x) := by
        simp only [Subst.app, Subst.eraseL_mem h₁', Option.getD_none]
      have e₂ : ((Subst.pull ρ σ).eraseL xs).app x = .var x := by
        simp only [Subst.app, Subst.eraseL_mem hxz, Option.getD_none]
      rw [e₁, e₂]; rfl
    · have h₁' : ρ.f x ∉ xs.map ρ.f := by rw [ρ.mem_map_iff, ρ.gf]; exact hxz
      have e₁ : (σ.eraseL (xs.map ρ.f)).app (ρ.f x) = σ.app (ρ.f x) := by
        simp only [Subst.app, Subst.eraseL_not_mem h₁']
      have e₂ : ((Subst.pull ρ σ).eraseL xs).app x = σ.app (ρ.f x) := by
        simp only [Subst.app, Subst.eraseL_not_mem hxz, Subst.pull, Option.getD_some]
      rw [e₁, e₂, Term.ren_ground ρ _ (by
        have := hgv x hx hxz
        simpa [Subst.app, Subst.pull] using this)]
  have hvars : ∀ x, x ∈ Term.varsL (Term.substL ((Subst.pull ρ σ).eraseL xs) ū) → x ∈ xs := by
    intro y hy
    obtain ⟨x, hx, hyx⟩ := (Term.mem_varsL_substL _).mp hy
    by_cases hxz : x ∈ xs
    · simp [Subst.app, Subst.eraseL_mem hxz, Term.vars] at hyx
      rw [hyx]; exact hxz
    · simp only [Subst.app, Subst.eraseL_not_mem hxz] at hyx
      have := hgv x hx hxz
      simp only [Subst.app] at this
      rw [this] at hyx
      cases hyx
  rw [hA, canonAtom_ren ρ hvars]

theorem tuple_ren_fst (ρ : Ren) (zs : List (Var × Ty)) :
    (zs.map fun z => (ρ.f z.1, z.2)).map Prod.fst = (zs.map Prod.fst).map ρ.f := by
  rw [List.map_map, List.map_map]; rfl

/-- An aggregate renamed holds under `σ` iff it holds under `σ` pulled back. -/
theorem Program.AggHolds.of_ren (ρ : Ren) {σ : Subst} {k : AggKind} {d : Term}
    {zs : List (Var × Ty)} {p : PredSym} {ū : List Term}
    (h : P.AggHolds σ k (d.ren ρ Ren.id) (zs.map fun z => (ρ.f z.1, z.2)) p
      (ū.map (Term.ren ρ Ren.id))) :
    P.AggHolds (Subst.pull ρ σ) k d zs p ū := by
  obtain ⟨hgv, S, h₁, h₂⟩ := h
  rw [tuple_ren_fst] at hgv h₁
  rw [List.length_map] at h₁
  have hgv' : ∀ x, x ∈ Term.varsL ū → x ∉ zs.map Prod.fst →
      ((Subst.pull ρ σ).app x).vars = [] := by
    intro x hx hn
    have hfx : ρ.f x ∈ Term.varsL (ū.map (Term.ren ρ Ren.id)) := by
      rw [Term.varsL_map_ren]; exact List.mem_map_of_mem hx
    have hfn : ρ.f x ∉ (zs.map Prod.fst).map ρ.f := by rw [ρ.mem_map_iff, ρ.gf]; exact hn
    simp only [Subst.app, Subst.pull, Option.getD_some]
    exact hgv (ρ.f x) hfx hfn
  rw [aggAtom_pull ρ hgv'] at h₁
  exact ⟨hgv', S, h₁, by rw [← Term.ren_subst_pull]; exact h₂⟩

theorem Program.AggHolds.to_ren (ρ : Ren) {σ : Subst} {k : AggKind} {d : Term}
    {zs : List (Var × Ty)} {p : PredSym} {ū : List Term}
    (h : P.AggHolds (Subst.pull ρ σ) k d zs p ū) :
    P.AggHolds σ k (d.ren ρ Ren.id) (zs.map fun z => (ρ.f z.1, z.2)) p
      (ū.map (Term.ren ρ Ren.id)) := by
  obtain ⟨hgv', S, h₁, h₂⟩ := h
  refine ⟨fun x hx hn => ?_, S, ?_, by rw [Term.ren_subst_pull]; exact h₂⟩
  · rw [Term.varsL_map_ren] at hx
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
    rw [tuple_ren_fst] at hn
    have hyn : y ∉ zs.map Prod.fst := fun hm => hn (List.mem_map_of_mem hm)
    have := hgv' y hy hyn
    simpa [Subst.app, Subst.pull] using this
  · rw [tuple_ren_fst, List.length_map, aggAtom_pull ρ hgv']; exact h₁

/-- A derivation of a goal renamed in its variables is a derivation of the goal, under
the environment pulled back along the renaming. The clauses called are not renamed. -/
theorem Derives.pull {W : Ty → Term → Prop} (ρ : Ren) : ∀ {G : Goal} {σ : Subst},
    Derives P cls W σ (G.ren ρ Ren.id) → Derives P cls W (Subst.pull ρ σ) G
  | .nil, _, _ => .nil
  | .unify t₁ t₂ G, σ, h => by
    simp only [Goal.ren] at h
    cases h with
    | unify he hg =>
      refine .unify ?_ (Derives.pull ρ hg)
      rw [← Term.ren_subst_pull, ← Term.ren_subst_pull]
      exact he
  | .ex x τ G, σ, h => by
    simp only [Goal.ren] at h
    cases h with
    | ex v hv hg =>
      have := Derives.pull ρ hg
      rw [Subst.pull_upd] at this
      exact .ex v hv this
  | .call (.builtin b) ū G, σ, h => by
    simp only [Goal.ren] at h
    cases h with
    | builtin hb hc hg =>
      refine .builtin hb ?_ (Derives.pull ρ hg)
      rwa [Term.substL_map_ren_pull] at hc
  | .call (.user p) ū G, σ, h => by
    simp only [Goal.ren] at h
    cases h with
    | @call _ _ _ _ c σ' hc hlen hpar hb hg =>
      refine .call σ' hc (by rw [hlen, List.length_map]) (fun y hy => ?_) hb (Derives.pull ρ hg)
      obtain ⟨u, hu⟩ := Option.ne_none_iff_exists'.mp hy
      have hz : Subst.zip c.1 (ū.map (Term.ren ρ Ren.id)) y = some (u.ren ρ Ren.id) := by
        rw [Subst.zip_map, hu]; rfl
      rw [hpar y (by rw [hz]; simp), Subst.app_of_some hz, Term.ren_subst_pull,
        Subst.app_of_some hu]
  | .neg q ū G, σ, h => by
    simp only [Goal.ren] at h
    cases h with
    | neg hn hg =>
      refine .neg ?_ (Derives.pull ρ hg)
      obtain ⟨hn₁, hn₂⟩ := hn
      rw [Term.substL_map_ren_pull] at hn₁ hn₂
      exact ⟨hn₁, hn₂⟩
  | .agg k d zs p ū G, σ, h => by
    simp only [Goal.ren] at h
    cases h with
    | agg ha hg => exact .agg (Program.AggHolds.of_ren ρ ha) (Derives.pull ρ hg)

/-! ### Proof trees over variants are derivations over the clauses -/

/-- A ground proof tree of Lemma 5(e3), whose calls are instances of the clause variants
the search took, is a derivation by instances of the clauses as written. -/
theorem Holds.derives (hv : P.VariantsOf cls) (hc : P.ClausesOk cls) {Δ : NCtx} {σ : Subst}
    {G : Goal} (h : Holds P Δ σ G) : G.ArityOk P.D → Derives P cls (WVal P Δ) σ G := by
  induction h with
  | nil => intro _; exact .nil
  | unify he _ ih => intro ha; exact .unify he (ih ha)
  | ex v hv₀ hty _ ih => intro ha; exact .ex v ⟨hv₀, hty⟩ (ih ha)
  | builtin hb hcomp _ ih => intro ha; exact .builtin hb hcomp (ih ha)
  | @neg σ q ū G hn _ ih =>
    intro ha
    cases q with
    | builtin b => exact .neg hn (ih ha)
    | user r => exact .neg hn (ih ha.2)
  | @agg σ k d zs p ū G hag _ ih =>
    intro ha
    cases p with
    | builtin b => exact .agg hag (ih ha)
    | user r => exact .agg hag (ih ha.2)
  | @call σ p ū G cs c σ' hpv hcs hpar _ _ ihb ihg =>
    intro ha
    obtain ⟨⟨sig, hsig, hlen⟩, ha'⟩ := ha
    obtain ⟨_, _, hvar⟩ := hv.pred p cs hpv
    obtain ⟨c₀, hc₀, ρ, ν, rfl⟩ := hvar c hcs
    have hcok := hc.pred p.sym sig hsig c₀ hc₀
    have hnames : ∀ t, (c₀.2.tsubst p.inst).Terms t → t.names = [] :=
      fun t ht => hcok.typed.names_nil t ((Goal.terms_tsubst _ _ t).1 ht)
    have hd := ihb ((hcok.typed.arityOk.ren ρ ν).tsubst p.inst)
    rw [← Goal.tsubst_ren, Goal.ren_of_names ρ ν hnames] at hd
    refine .call (Subst.pull ρ σ') hc₀ (by rw [hcok.arity, hlen]) (fun y hy => ?_)
      (Derives.pull ρ hd) (ihg ha')
    have hz := Subst.zip_ren_params ρ c₀.1 ū y
    obtain ⟨u, hu⟩ := Option.ne_none_iff_exists'.mp hy
    show σ'.app (ρ.f y) = _
    rw [hpar (ρ.f y) (by rw [hz]; exact hy)]
    simp only [Subst.app, hz, hu, Option.getD_some]

/-! ### Theorem 5(a) -/

/-- **Theorem 5(a) (Soundness).** At the success leaf of every path of the search tree of a
well-moded query `p(ū)` (Lemma 5), whether a depth-first traversal reaches it or not, the
answer `r` is ground, is `ū` under the unifiers of the path, and `p(r)` is derived by
ground instances of the clauses as written: in the model at the instance of the query for
a declared `p` (`theorem5_a_model`), in `⟦p⟧` for a built-in. -/
theorem theorem5_a (hP : P.OkC cls) (hI : P.InterpGround) {Δ : NCtx} {τs : List Ty}
    {p : PredSym} {ū : List Term} {h₀ : List (Term × Ty)}
    (hroot : WellModedH P.D Δ τs (ū, h₀, .call p ū .nil)) {us : List Subst} {b' : HBranch}
    (hp : HPath P (ū, h₀, .call p ū .nil) us b') (hleaf : b'.2.2 = .nil) :
    (∀ z, z ∉ Term.varsL b'.1) ∧ b'.1 = Term.substL (finSubst us) ū ∧
      Derives P cls (WVal P Δ) Subst.empty (.call p b'.1 .nil) := by
  obtain ⟨hg, hr, hh⟩ := lemma5_e3_answer hP.ok hI hroot hp hleaf
  refine ⟨hg, hr, hh.derives hP.variants hP.clauses ?_⟩
  obtain ⟨_, _, _, ht, _, _⟩ := hroot
  have ha : (Goal.call p ū .nil).ArityOk P.D := ht.arityOk
  rw [hr]
  cases p with
  | builtin b => trivial
  | user r =>
    obtain ⟨⟨sig, hs, hl⟩, _⟩ := ha
    exact ⟨⟨sig, hs, by rw [Term.length_substL]; exact hl⟩, trivial⟩

/-- **Theorem 5(a), for a declared predicate**: `p(r)` is in the least model at the
instance of the query, `ModelAt`, and so in `Model`. -/
theorem theorem5_a_model (hP : P.OkC cls) (hI : P.InterpGround) {Δ : NCtx} {τs : List Ty}
    {p : Ref} {ū : List Term} {h₀ : List (Term × Ty)}
    (hroot : WellModedH P.D Δ τs (ū, h₀, .call (.user p) ū .nil)) {us : List Subst}
    {b' : HBranch} (hp : HPath P (ū, h₀, .call (.user p) ū .nil) us b')
    (hleaf : b'.2.2 = .nil) :
    ModelAt P cls Δ p b'.1 ∧ Model P cls Δ p.sym b'.1 := by
  have hm := (theorem5_a hP hI hroot hp hleaf).2.2
  refine ⟨hm, p.inst, ?_, hm⟩
  obtain ⟨_, _, _, ht, _, _⟩ := hroot
  cases ht with
  | call hq _ =>
    obtain ⟨_, ⟨_, _, hinst, _⟩, _, _⟩ := hq
    exact hinst

end StreamLog
