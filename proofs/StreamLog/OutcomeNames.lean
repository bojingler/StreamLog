/-
StreamLog v0.13.16, §3.4: **the outcome of a negated call or of an aggregate does not depend on names.**

A predicate that is negated, or asked for an aggregate, may get a channel or a future, and hand it on, but it has no means to look at it. So its
traversal with other names is the traversal with these names (`Trav.renN`), if this is true of the levels below (§1.6); and by induction on the
levels it is true of all (`outcomes_blind`). The aggregates count tuples and add up, compare and choose among values without names
(`aggOf_names`).
-/
import StreamLog.SearchNames
import StreamLog.Standing13
import StreamLog.Aggregates

namespace StreamLog

/-! ### The aggregates -/

/-- The aggregates do not look at names: of tuples that have other channels in them the value is the same. What `min` and `max` choose from has
no names, since its type is name-free ((p-agg), §2.4). -/
def Program.AggNames (P : Program) : Prop := ∀ (k : AggKind) (S : List (List Term)) (ν : Ren),
  (k = .min ∨ k = .max → ∀ w, w ∈ S → ∀ v, w.head? = some v → v.names = []) →
    P.aggregate k (S.map (List.map (Term.ren Ren.id ν))) = P.aggregate k S

section Agg

variable {ν : Ren}

theorem Term.renN_inj {t u : Term} (h : t.ren Ren.id ν = u.ren Ren.id ν) : t = u := by
  have := congrArg (Term.ren Ren.id.inv ν.inv) h
  rwa [Term.ren_back, Term.ren_back] at this

theorem Term.renNL_inj : ∀ {ts us : List Term}, ts.map (Term.ren Ren.id ν) = us.map (Term.ren Ren.id ν) → ts = us
  | [], [], _ => rfl
  | [], _ :: _, h | _ :: _, [], h => by cases h
  | t :: ts, u :: us, h => by
    obtain ⟨h₁, h₂⟩ := List.cons.inj h
    rw [Term.renN_inj h₁, Term.renNL_inj h₂]

theorem once_renN : ∀ S : List (List Term), once (S.map (List.map (Term.ren Ren.id ν))) = (once S).map (List.map (Term.ren Ren.id ν))
  | [] => rfl
  | w :: ws => by
    have e : (w.map (Term.ren Ren.id ν) ∈ ws.map (List.map (Term.ren Ren.id ν))) ↔ w ∈ ws :=
      ⟨fun h => by obtain ⟨w', h', e⟩ := List.mem_map.mp h; exact Term.renNL_inj e ▸ h', fun h => List.mem_map_of_mem h⟩
    simp only [List.map_cons, once, once_renN ws]
    by_cases h : w ∈ ws
    · rw [ite_eq_left (e.mpr h), ite_eq_left h]
    · rw [ite_eq_right (fun h' => h (e.mp h')), ite_eq_right h]; rfl

theorem firstNum_renN (w : List Term) : firstNum (w.map (Term.ren Ren.id ν)) = firstNum w := by
  cases w with
  | nil => rfl
  | cons t _ => cases t <;> rfl

theorem sumFirst_renN : ∀ S : List (List Term), sumFirst (S.map (List.map (Term.ren Ren.id ν))) = sumFirst S
  | [] => rfl
  | w :: ws => by simp only [List.map_cons, sumFirst, firstNum_renN, sumFirst_renN ws]

/-- **The aggregates of §3.4 do not look at names.** -/
theorem aggOf_names (rank : Sym → Nat) (k : AggKind) (S : List (List Term)) (ν : Ren)
    (h : k = .min ∨ k = .max → ∀ w, w ∈ S → ∀ v, w.head? = some v → v.names = []) :
    aggOf rank k (S.map (List.map (Term.ren Ren.id ν))) = aggOf rank k S := by
  have heads : ∀ {S : List (List Term)}, (∀ w, w ∈ S → ∀ v, w.head? = some v → v.names = []) →
      (S.map (List.map (Term.ren Ren.id ν))).filterMap List.head? = S.filterMap List.head? := by
    intro S h
    induction S with
    | nil => rfl
    | cons w S ih =>
      have ih := ih (fun w hw => h w (List.mem_cons_of_mem _ hw))
      cases w with
      | nil => exact ih
      | cons v vs =>
        have e : v.ren Ren.id ν = v := by
          have := Term.map_renN_fixed (ν := ν) (ts := [v]) (fun n hn => by simp [Term.namesL, h _ List.mem_cons_self v rfl] at hn)
          simpa using this
        show v.ren Ren.id ν :: List.filterMap List.head? (S.map _) = v :: _
        rw [e, ih]
  cases k with
  | count => simp only [aggOf, once_renN, List.length_map]
  | sum => simp only [aggOf, once_renN, sumFirst_renN]
  | min => simp only [aggOf, heads (h (.inl rfl))]
  | max => simp only [aggOf, heads (h (.inr rfl))]

end Agg

/-- So a program with the aggregates of §3.4 has what is asked here. -/
theorem Program.AggNames.of_aggOf {P : Program} {rank : Sym → Nat} (ha : ∀ k S, P.aggregate k S = aggOf rank k S) : P.AggNames :=
  fun k S ν h => by rw [ha, ha]; exact aggOf_names rank k S ν h

/-! ### Traversals -/

/-- What is said of a program here: its clauses are stratified, and the outcomes are those of the traversals. -/
structure Program.Outer (P : Program) (cls : Sym → List (List Var × Goal)) (ℓ : Sym → Nat) : Prop where
  ok : P.OkC cls
  preds : ∀ p cs, P.predVariants p cs ↔ clauseVariants P.D cls p cs
  interp : P.InterpGround
  strat : Stratified cls ℓ
  negates : ∀ q vs, P.negates q vs = negOfTrav (Trav P q vs)
  collects : ∀ q a k, P.collects q a k = collOfTrav (Trav P q a) k
  aggNames : P.AggNames

section Trav

variable {P : Program} {cls : Sym → List (List Var × Goal)} {ℓ : Sym → Nat} {ν : Ren} {Δ : NCtx}

theorem RootOk.renN {q : PredSym} {vs : List Term} (h : RootOk P Δ q vs) (ν : Ren) :
    RootOk P (Δ.ren ν) q (vs.map (Term.ren Ren.id ν)) := by
  obtain ⟨τs, ⟨O, Γ, hU, hG, hT, hO⟩, hσ⟩ := h
  clear hσ
  refine ⟨τs, ⟨O.ren Ren.id, Γ.ren Ren.id, fun x τ m hx => hU (Ren.id.g x) τ m hx, by simpa [rootBranch, Goal.ren] using hG.ren Ren.id ν, ?_, ?_⟩,
    Subst.empty, (Term.substL_empty _).symm⟩
  · show TyL P.D (Δ.ren ν) (Γ.ren Ren.id) (vs.map (Term.ren Ren.id ν)) τs
    have hT' : TyL P.D Δ Γ vs τs := hT
    clear hT hG hO
    induction hT' with
    | nil => exact .nil
    | cons h _ ih => exact .cons (h.ren Ren.id ν) ih
  · intro x hx
    have hx : x ∈ Term.varsL (vs.map (Term.ren Ren.id ν)) := hx
    rw [Term.varsL_renN] at hx
    exact hO x hx

/-- What the goal negates next, or asks for an aggregate. -/
def Goal.asks : Goal → Option PredSym
  | .neg q _ _ | .agg _ _ _ q _ _ => some q
  | _ => none

/-- A goal at the head of a well-moded branch is blind, if the predicate is that it negates or asks for an aggregate. -/
theorem WM.blind (hP : P.Outer cls ℓ) {ts : List Term} {τs : List Ty} {G : Goal} (h : WM P.D Δ ts τs G)
    (hb : ∀ q, G.asks = some q → P.Blind ν q) : G.Blind P ν := by
  obtain ⟨O, Γ, _, hG, _, _⟩ := h
  cases hG with
  | neg hq _ _ =>
    intro hv
    obtain ⟨sig, _, _, _, hr⟩ := StreamLog.negRoot hq hv
    exact (hb _ rfl Δ _ ⟨_, hr⟩).1
  | @agg _ _ _ k d zs p ū G τ hfr hnd hq _ htg hres _ _ =>
    intro hz
    have hroot : RootOk P Δ p (canonAtom (zs.map Prod.fst) ū) := by
      obtain ⟨sig, _, _, _, hr, _⟩ := StreamLog.aggRoot hq hnd hfr htg hz
      obtain ⟨π, hπ⟩ := canon_ren hnd
      rw [canonAtom_eq_ren hz hπ]
      exact RootOk.ren ⟨_, hr⟩ π.inv
    refine ⟨(hb _ rfl Δ _ hroot).2 _, fun S hS => hP.aggNames k S ν (fun hk w hw v hv => ?_)⟩
    rw [hP.collects] at hS
    obtain ⟨Y, hY, rfl⟩ := collOfTrav_canon hP.ok hP.interp hP.preds hq hnd hfr htg hz hS
    have htup := agg_tuples hP.ok hP.interp hP.preds hq hnd hfr htg hz hY
    obtain ⟨η, hη, rfl⟩ := List.mem_map.mp hw
    cases zs with
    | nil => cases hv
    | cons z zs =>
      cases hv
      have hnf : z.2.NameFree P.D := by
        rcases hk with rfl | rfl <;> cases hres <;> assumption
      exact (htup η hη z List.mem_cons_self).2.names_nameFree hnf
  | _ => exact trivial

/-- **The traversal with other names is the traversal with these names**, if no goal that it meets looks at names. -/
theorem Trav.renN (hP : P.Outer cls ℓ) {q : PredSym} {vs : List Term} (hroot : RootOk P Δ q vs) {I : Stack → Prop} (h₀ : I [rootBranch q vs])
    (hstep : ∀ {Ξ Ξ'}, SStep P Ξ Ξ' → I Ξ → I Ξ') (hpop : ∀ {b Ξ}, I (b :: Ξ) → I Ξ)
    (hb : ∀ {ts τs G Ξ}, I ((ts, G) :: Ξ) → WM P.D Δ ts τs G → G.Blind P ν) {c : IterCfg} (h : Trav P q vs c) :
    Trav P q (vs.map (Term.ren Ren.id ν)) (c.1.map (Branch.rename Ren.id ν), c.2.map (Subst.ren₂ Ren.id ν)) := by
  obtain ⟨τs, hwm⟩ := hroot
  have key : Trav P q (vs.map (Term.ren Ren.id ν)) (c.1.map (Branch.rename Ren.id ν), c.2.map (Subst.ren₂ Ren.id ν)) ∧
      (∀ b, b ∈ c.1 → WellModed P.D Δ vs τs b) ∧ I c.1 := by
    unfold Trav at h ⊢
    induction h with
    | refl => exact ⟨.refl, fun b hb => by rw [List.mem_singleton.mp hb]; exact hwm, h₀⟩
    | @tail c c' _ hd ih =>
      obtain ⟨ih₁, ih₂, ih₃⟩ := ih
      cases hd with
      | @step Ξ Ξ' Y hs =>
        refine ⟨ih₁.tail (.step (hs.renN hP.ok.ok (fun b hb => (ih₂ b (List.mem_of_head? hb)).1) (fun b hh => ?_))),
          lemma5_b_stack hP.ok.ok (mguTyped P.D) ih₂ hs, hstep hs ih₃⟩
        cases Ξ with
        | nil => cases hh
        | cons b' R => cases hh; exact hb ih₃ (ih₂ _ List.mem_cons_self).1
      | @yield r Ξ Y η hη =>
        refine ⟨ih₁.tail ?_, fun b hb => ih₂ b (List.mem_cons_of_mem _ hb), hpop ih₃⟩
        have := DStep.yield (P := P) (Ξ := Ξ.map (Branch.rename Ren.id ν)) (Y := Y.map (Subst.ren₂ Ren.id ν)) (hη.ren₂ (ρ := Ren.id) (ν := ν))
        rw [List.map_append]; exact this
  exact key.1

theorem negOfTrav_congr {T T' : IterCfg → Prop} (h : ∀ c, T c → ∃ c', T' c' ∧ (c'.1 = [] ↔ c.1 = []) ∧ (c'.2 = [] ↔ c.2 = []))
    (h' : ∀ c, T' c → ∃ c', T c' ∧ (c'.1 = [] ↔ c.1 = []) ∧ (c'.2 = [] ↔ c.2 = [])) : negOfTrav T' = negOfTrav T := by
  have a : (∃ Ξ Y, T' (Ξ, Y) ∧ Y ≠ []) ↔ ∃ Ξ Y, T (Ξ, Y) ∧ Y ≠ [] := by
    constructor
    · rintro ⟨Ξ, Y, hT, hY⟩
      obtain ⟨⟨Ξ', Y'⟩, hT', _, e⟩ := h' _ hT
      exact ⟨Ξ', Y', hT', fun h => hY (e.mp h)⟩
    · rintro ⟨Ξ, Y, hT, hY⟩
      obtain ⟨⟨Ξ', Y'⟩, hT', _, e⟩ := h _ hT
      exact ⟨Ξ', Y', hT', fun h => hY (e.mp h)⟩
  have b : T' ([], []) ↔ T ([], []) := by
    constructor
    · intro hT
      obtain ⟨⟨Ξ', Y'⟩, hT', e₁, e₂⟩ := h' _ hT
      have e₁ : Ξ' = [] := e₁.mpr rfl
      have e₂ : Y' = [] := e₂.mpr rfl
      rw [e₁, e₂] at hT'; exact hT'
    · intro hT
      obtain ⟨⟨Ξ', Y'⟩, hT', e₁, e₂⟩ := h _ hT
      have e₁ : Ξ' = [] := e₁.mpr rfl
      have e₂ : Y' = [] := e₂.mpr rfl
      rw [e₁, e₂] at hT'; exact hT'
  unfold negOfTrav
  by_cases h₁ : ∃ Ξ Y, T (Ξ, Y) ∧ Y ≠ []
  · rw [ite_eq_left h₁, ite_eq_left (a.mpr h₁)]
  · rw [ite_eq_right h₁, ite_eq_right (fun h => h₁ (a.mp h))]
    by_cases h₂ : T ([], [])
    · rw [ite_eq_left h₂, ite_eq_left (b.mpr h₂)]
    · rw [ite_eq_right h₂, ite_eq_right (fun h => h₂ (b.mp h))]

/-- If the traversals go along, there and back, the outcomes are the same. -/
theorem blind_of_trav (hP : P.Outer cls ℓ) {q : PredSym} (h : ∀ (ν : Ren) (Δ : NCtx) (vs : List Term), RootOk P Δ q vs → ∀ c, Trav P q vs c →
    Trav P q (vs.map (Term.ren Ren.id ν)) (c.1.map (Branch.rename Ren.id ν), c.2.map (Subst.ren₂ Ren.id ν))) (ν : Ren) : P.Blind ν q := by
  intro Δ vs hroot
  have there := h ν Δ vs hroot
  have back := h ν.inv (Δ.ren ν) _ (hroot.renN ν)
  have e : (vs.map (Term.ren Ren.id ν)).map (Term.ren Ren.id ν.inv) = vs := by
    rw [List.map_map]
    exact (List.map_congr_left (fun t _ => Term.ren_back (ρ := Ren.id) (ν := ν) t)).trans (List.map_id _)
  rw [e] at back
  refine ⟨?_, fun k => ?_⟩
  · rw [hP.negates, hP.negates]
    exact negOfTrav_congr (fun c h => ⟨_, there c h, List.map_eq_nil_iff, List.map_eq_nil_iff⟩)
      (fun c h => ⟨_, back c h, List.map_eq_nil_iff, List.map_eq_nil_iff⟩)
  · rw [hP.collects, hP.collects]
    cases hc : collOfTrav (Trav P q vs) k with
    | infinite =>
      cases hc' : collOfTrav (Trav P q (vs.map (Term.ren Ren.id ν))) k with
      | infinite => rfl
      | exhausted S' =>
        obtain ⟨Y', hY', _⟩ := collOfTrav_exhausted hc'
        exact (collOfTrav_infinite hc _ (back _ hY')).elim
    | exhausted S =>
      obtain ⟨Y, hY, rfl⟩ := collOfTrav_exhausted hc
      have hY' := there _ hY
      cases hc' : collOfTrav (Trav P q (vs.map (Term.ren Ren.id ν))) k with
      | infinite => exact (collOfTrav_infinite hc' _ hY').elim
      | exhausted S' =>
        obtain ⟨Y'', hY'', rfl⟩ := collOfTrav_exhausted hc'
        obtain ⟨τs, hwm⟩ := hroot.renN ν
        have eY : Y'' = Y.map (Subst.ren₂ Ren.id ν) :=
          (lemma6_c (cls := cls) (Δ := Δ.ren ν) ⟨hP.ok.ok, hP.preds, hP.interp, hwm⟩).1 hY'' hY'
        subst eY
        show AggOutcome.exhausted _ = AggOutcome.exhausted _
        congr 1
        rw [List.map_map, List.map_map]
        refine List.map_congr_left (fun η _ => ?_)
        show (List.range k).map _ = ((List.range k).map η.app).map _
        rw [List.map_map]
        exact List.map_congr_left (fun x _ => Subst.app_ren₂ (ρ := Ren.id) (ν := ν) η x)

/-- The search for a built-in meets no negated call and no aggregate. -/
theorem blind_builtin (hP : P.Outer cls ℓ) (b : Sym) (ν : Ren) : P.Blind ν (.builtin b) := by
  refine blind_of_trav hP (fun ν Δ vs hroot c h => ?_) ν
  refine Trav.renN (I := Stack.Basic) hP hroot (fun b' hb => by rw [List.mem_singleton.mp hb]; exact trivial) (fun {Ξ Ξ'} hs hI => ?_)
    (fun h b hb => h b (List.mem_cons_of_mem _ hb)) (fun {ts τs G Ξ} hI _ => ?_) h
  · rw [← Program.withOutcomes_self P] at hs
    exact (hs.basic (N₂ := P.negates) (C₂ := P.collects) hI).2
  · have := hI _ List.mem_cons_self
    cases G with
    | neg | agg => exact (show False from this).elim
    | _ => exact trivial

/-- **No search looks at names** (§3.4), whatever predicate it is for. -/
theorem outcomes_blind (hP : P.Outer cls ℓ) (q : PredSym) (ν : Ren) : P.Blind ν q := by
  have key : ∀ (L : Nat) (r : Ref), ℓ r.sym < L → ∀ ν : Ren, P.Blind ν (.user r) := by
    intro L
    induction L with
    | zero => intro r h; exact absurd h (Nat.not_lt_zero _)
    | succ L ih =>
      intro r hr ν
      have below : ∀ (ν : Ren) (q' : PredSym), q'.Below ℓ (ℓ r.sym) → P.Blind ν q' := by
        intro ν q' hq'
        cases q' with
        | builtin b => exact blind_builtin hP b ν
        | user r' => exact ih r' (Nat.lt_of_lt_of_le hq' (Nat.le_of_lt_succ hr)) ν
      refine blind_of_trav hP (fun ν Δ vs hroot c h => ?_) ν
      exact Trav.renN (I := Stack.Strat ℓ (ℓ r.sym)) hP hroot
        (fun b hb => by rw [List.mem_singleton.mp hb]; exact PredSym.root_strat ℓ vs (.user r))
        (fun hs hI => SStep.strat hP.ok.variants hP.strat hs hI) (fun h b hb => h b (List.mem_cons_of_mem _ hb))
        (fun {_ _ G _} hI hwm => hwm.blind hP (fun q hq => below ν q (by
          have hS := hI _ List.mem_cons_self
          cases G with
          | neg | agg => cases hq; exact hS.1
          | _ => cases hq))) h
  cases q with
  | builtin b => exact blind_builtin hP b ν
  | user r => exact key _ r (Nat.lt_succ_self _) ν

end Trav

/-- **The program of the specification is one of these**: its outcomes are those of the traversals, level by level. -/
theorem Program.Core13.outer {P : Program} {cls : Sym → List (List Var × Goal)} {ℓ : Sym → Nat} (h : P.Core13 cls ℓ) (hN : P.AggNames) :
    (P.spec cls ℓ).Outer cls ℓ where
  ok := h.wf.ok
  preds := h.preds
  interp := h.interp
  strat := h.strat
  negates := Program.leveled_negates h.okD.base.variants h.strat
  collects := Program.leveled_collects h.okD.base.variants h.strat
  aggNames := hN

/-- So no goal of a search looks at names: the step of a search with other names is the step with these names (`SStep.renN`). -/
theorem Program.Core13.blind {P : Program} {cls : Sym → List (List Var × Goal)} {ℓ : Sym → Nat} (h : P.Core13 cls ℓ) (hN : P.AggNames)
    {Δ : NCtx} {ts : List Term} {τs : List Ty} {G : Goal} (hG : WM P.D Δ ts τs G) (ν : Ren) : G.Blind (P.spec cls ℓ) ν :=
  WM.blind (P := P.spec cls ℓ) (h.outer hN) hG (fun q _ => outcomes_blind (h.outer hN) q ν)

end StreamLog
